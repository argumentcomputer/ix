# Claim binder inventory

847 theorems, 39384 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.advance` — 43–60
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.circuit` — 43, 55–57, 59–64
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result.resident` — 43–58, 65–66
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_slice` — 67–88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_draws_limbs` — 67–68, 70, 89, 72, 75, 90–98, 77–78, 99–100, 84–85, 101–103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots.publics` — 92–93, 89, 104–107, 107
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.draws` — 108–110
* `Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.exec_accumulate` — 67–70, 72, 92–93, 111–112, 77, 113, 84–85, 114–115, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer` — 116, 95, 117, 96, 70, 118–124
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.pending_pinned` — 109, 108, 125
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks` — 67, 126–128
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls` — 67, 129–130, 127, 131
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff` — 67, 132–133
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked` — 67, 134–136, 127–128, 127, 131
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header` — 67–70, 137, 45, 138–140, 43, 141–146, 84–85, 147–148, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_step` — 67–68, 70, 43–45, 49–50, 57, 149–150, 84–85, 147, 151, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.commitment` — 67–68, 70, 152–154, 84–85, 155–156, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_lookups` — 67–68, 70, 137, 157–164, 84–85, 165–166, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes` — 67–70, 137–139, 43, 54, 45, 140, 46, 141–142, 167–169, 84–85, 170–171, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes_checked` — 67–68, 70, 137–138, 46, 45, 44, 139, 43, 54, 49–50, 167, 172, 169, 84–85, 170, 173, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system` — 67–68, 70, 43–44, 49–50, 153, 84–85, 174–175, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system_with_one` — 67–68, 70, 43–44, 49–50, 153, 84–85, 174–175, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_widths` — 67–68, 70, 137, 45, 157, 176–178, 161, 179–182, 84–85, 183–184, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros_with_user` — 67–68, 70, 137–138, 45, 157, 185, 161, 186–187, 84–85, 188–189, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.finish_circuit` — 67–68, 70, 137–138, 45, 176–177, 190, 47, 191, 149, 192–193
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit` — 67–70, 140, 43, 141–143, 84–85, 174, 194, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_nodes` — 67–70, 43, 140–142, 167, 84–85, 174, 194, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned` — 67–68, 70, 95–96, 117, 72, 118, 195, 77–78, 196–200
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_scanned` — 67–68, 70, 43–44, 49–50, 178, 84–85, 174–175, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_tables` — 67–68, 70, 43–44, 49–50, 160, 84–85, 174–175, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.lookup_payload` — 67–68, 70, 89, 201–202, 72, 75, 94–98, 77–78, 203–208
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.message_payload_preserved` — 67–68, 70, 72, 202, 94, 75, 95–96, 89, 201, 97, 117, 209, 77, 113, 210–212, 207–208
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.node_span` — 67–68, 70, 137–138, 46, 45, 44, 139, 43, 54, 49–50, 201–202, 167, 213, 172, 169, 214–216
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail` — 67–68, 70, 72, 95–96, 118, 217–220, 84–85, 221–222, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows` — 67–70, 72, 223–224, 43, 225–228, 218–219, 229–231, 84–85, 232–233, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_pinned` — 67–68, 70, 72, 95–96, 118, 117, 234, 94, 235, 77–78, 236, 84–85, 237–238, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block` — 67–68, 70, 72, 118, 95–96, 239, 218, 240, 84–85, 237, 241, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first` — 67–68, 70, 72, 95–96, 118, 234, 92, 239, 77–78, 242, 84–85, 237, 243, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first` — 67–68, 70, 72, 95, 117, 141–142, 244, 218, 245, 84–85, 246–247, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush` — 67–68, 70, 72, 95, 117, 141–142, 244, 248, 218, 240, 84–85, 246–247, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init` — 67–68, 70, 72, 95, 117, 142, 134, 249–250, 84–85, 251–252, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed` — 67–68, 70, 72, 95, 117, 142, 134, 249, 253, 84–85, 251, 254, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables` — 67–68, 70, 72, 95, 117, 142, 141, 255, 218, 245, 84–85, 246, 256, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables` — 67–68, 70, 72, 95, 117, 142, 141, 257, 218, 245, 84–85, 246, 258, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled` — 70, 95–96, 118, 116, 234, 92, 259, 242
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt` — 67–70, 72–73, 260, 75, 234, 77, 113, 83, 261–262, 84–85, 263–264, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded` — 67–70, 72–73, 265, 46, 75, 234, 266–268, 77, 269, 83, 261, 270–271, 84–85, 272–273, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState` — 67–70, 72–73, 274, 118, 77, 113, 83, 275–276, 84–85, 277–278, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases` — 279–281
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First.checked` — 43–54, 282–287
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom` — 288–293, 141, 50, 294–304, 304, 304–305
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection` — 291, 306–307, 141, 50, 294, 308–310
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts` — 289
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom` — 288–290, 311–313, 291–293, 141, 50, 294–298, 314, 300, 315, 301–302
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec` — 316–320, 50, 321–324
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound` — 318–319, 325, 323
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom` — 288–290, 326–328, 291, 141, 50, 294, 308, 329–331, 300, 332, 303–304, 304, 304–305
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec` — 316–319, 333, 320, 50, 334, 323, 335
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom` — 288–290, 326–328, 291, 141, 50, 294, 308, 329–330, 336, 300, 332
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128` — 337, 5, 338–340, 23, 341, 25–27, 342–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 348–350, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 351, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 352, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 353, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 354, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 355, 349–350, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128` — 337, 5, 338–339, 356, 340, 23, 341, 25–27, 342–344, 357, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 358, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 359, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 360, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 361, 349–350, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128` — 337, 5, 338–339, 356, 340, 23, 341, 25–27, 342–344, 362, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 363, 349–350, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 364, 349–350, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128` — 337, 5, 338–340, 23, 341, 25–27, 342–344, 365, 346–347
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25` — 366–403, 304, 404
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J` — 366–376, 405, 378, 406–407, 381, 408–409, 384–392, 410–413, 397–403, 304, 414
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23` — 366–367, 415, 368–374, 416, 375, 417–418, 378, 419–422, 387, 389–390, 423, 392, 424–427, 397–398, 428, 399, 429–433
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23` — 366–367, 415, 368–374, 416, 375, 417–418, 378, 419–422, 387, 389–390, 423, 392, 434–437, 397–398, 428, 399, 429–433
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 438–461, 6, 462–486, 483–484, 487–488, 486, 483–484, 489
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 438–461, 6, 462–463, 490, 466–486, 483–484, 487–488, 486, 483–484, 489
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 438–443, 445–451, 453–461, 6, 462–463, 490–491, 467–472, 492, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 440–443, 445–449, 456–461, 493, 6, 462–465, 491, 467, 494, 469–472, 495, 474–479, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs` — 496
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 497–525, 26, 526–538
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone` — 539–544, 337, 5, 338–340, 23, 341, 25–27, 342–344, 545, 135, 546–557, 303–304, 304, 304–305, 135, 558–560, 135, 561–563, 135, 561, 564–566, 135, 567–569
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone` — 539–543, 570, 337, 5, 338–339, 356, 340, 23, 341, 25–27, 342–344, 571, 135, 546–552, 554–557, 135, 558, 572, 553, 559–560, 135, 561–563, 135, 561, 573–574, 135, 561–563, 135, 561, 573, 135, 575–579, 553, 580–585, 303–304, 304, 304–305, 135, 586, 559, 587, 135, 561–563, 135, 561, 588–629, 432–433, 602–617, 630, 620, 631–632, 621–629, 633–642, 605–606, 608, 643–647, 625, 648–662, 642, 605–606, 608, 663–665, 646, 666, 625, 648, 667–673, 654, 674, 656–662, 642, 605–606, 608, 675–677, 646, 678, 625, 648, 679–683, 672–673, 602–612, 684–686, 616, 687, 618–623, 688, 625, 689–693, 433, 602–612, 684–686, 616, 687, 694, 620, 631–632, 621–623, 688, 625, 689–692, 602–612, 684–685, 695, 616, 696, 618–623, 688, 625, 697–700, 693, 433, 602–612, 684–685, 695, 616, 696, 694, 620, 631–632, 621–623, 688, 625, 697–700, 602–612, 684, 614–625, 701–704, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 701–704, 602–612, 684, 614–625, 705–708, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 705–708
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` — 709–710, 499, 711–713, 503–520, 714–716, 524, 717, 26, 526–535, 718, 537–538
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone` — 719, 540–541, 720–724, 1–3, 725, 19, 726, 21, 727–730, 503–507, 731–737, 524, 738, 26–27, 343, 739–741
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone` — 719, 540–541, 742, 633–642, 605–606, 608, 643–647, 625, 648–662, 642, 605–606, 608, 663–665, 646, 666, 625, 648, 667–673, 654, 674, 656–662, 642, 605–606, 608, 675–677, 646, 678, 625, 648, 679–683, 672–673, 602–612, 684–686, 616, 687, 618–623, 688, 625, 689–693, 433, 602–612, 684–686, 616, 687, 694, 620, 631–632, 621–623, 688, 625, 689–692, 602–612, 684–685, 695, 616, 696, 618–623, 688, 625, 697–700, 693, 433, 602–612, 684–685, 695, 616, 696, 694, 620, 631–632, 621–623, 688, 625, 697–700, 602–612, 684, 614–625, 701–704, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 701–704, 602–612, 684, 614–625, 705–708, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 705–708
* `Ix.Cert.Aggr.V7Child.BindingDischarge.canonical` — 743–746
* `Ix.Cert.Aggr.V7Child.BindingDischarge.observed` — 743, 747–757, 757
* `Ix.Cert.Aggr.V7Child.BindingDischarge.verified` — 743, 748–753, 756
* `Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed` — 743, 758–759
* `Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields` — 747, 760–767
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields` — 747, 760–761, 768–770
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields` — 747, 760–761, 768, 762–763, 771, 765, 769, 772–773
* `Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields` — 747, 774–775, 760–761, 776–777
* `Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream` — 747, 760–761, 768, 774, 778
* `Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields` — 747, 760–765, 779–783
* `Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields` — 747, 760–761, 769, 775, 784
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog` — 747–748, 750, 749, 753, 785–805
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.cross` — 747–748, 750, 749, 753, 785–790, 806–822, 799, 804, 823
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge` — 747–748, 750, 749, 753, 787–790, 743, 824, 752, 754, 825, 755, 826–832, 799, 757, 757, 804–805
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires` — 747–748, 750, 749, 833, 753, 785–786, 834
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.selected` — 747–748, 750, 749, 753, 785–786, 835–836, 755, 837–841
* `Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields` — 747, 760–763, 771, 765, 779–782, 842
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields` — 747, 760–761, 768, 762–763, 843
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields` — 747, 760–761, 768, 762–763, 771, 765, 769, 772, 844
* `Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream` — 747, 760–761, 768, 774, 845
* `Ix.Cert.Aggr.V7Child.LinkChecks.dynamic` — 747–748, 846–848, 760–761, 849–853
* `Ix.Cert.Aggr.V7Child.LinkChecks.evaluation` — 747–748, 846–848, 760–761, 849, 854, 850, 785–786, 851–852, 855–860, 757, 757
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic` — 747–748, 861, 749–750, 862, 851–852, 863–865
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation` — 747–748, 861, 785–786, 749–750, 862, 851–852, 855, 863, 866–867, 856–857, 865, 757, 757
* `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap` — 747–748, 868–871
* `Ix.Cert.Aggr.V7Child.PairChild.accepted_frame` — 872, 748, 873
* `Ix.Cert.Aggr.V7Child.RangeChecks.join` — 747–748, 846–848, 760–761, 849, 854, 850, 785–786, 874, 855–859, 875, 757, 757
* `Ix.Cert.Aggr.V7Child.RangeChecks.leaf` — 747, 846–848, 760–761, 849–850, 874, 876–877
* `Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs` — 747, 848, 760–761, 849–850, 874, 878
* `Ix.Cert.Aggr.V7Child.RangeChecks.root` — 747–748, 846–848, 760–761, 849, 854, 850, 876, 879, 859, 880, 757
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_join` — 747–748, 861, 785–786, 749–750, 862, 874, 855, 863, 881, 867, 856–857, 865, 757, 757
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf` — 747–748, 861, 749–750, 862, 874, 876, 863, 882, 865
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_root` — 747–748, 861, 749–750, 862, 876, 863, 883–884, 865, 757
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link` — 885, 728, 886–892
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk` — 885, 728, 886–887, 747–748, 750, 893, 888–890, 894–899
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff` — 885, 728, 886–891
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed` — 885, 728, 886–887, 747–748, 750, 893, 888–890, 895, 900–903
* `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt` — 747–748, 750, 749, 904, 824, 905–910
* `Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff` — 747–748, 750, 893, 749, 911
* `Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction` — 912, 712, 747–748, 750, 893, 728, 886, 913–914, 889, 915–916, 895, 917–923
* `Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached` — 728, 886, 912, 924–925, 914, 889, 916, 895, 926–929
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff` — 728, 886, 912, 887, 930–934, 533
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff` — 728, 886, 912, 887, 930–934, 533, 896–897
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff` — 728, 886, 912, 887, 930–934, 533
* `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at` — 748, 750, 749, 824, 905, 909, 907, 910, 935–938
* `Ix.Cert.Aggr.V7Child.WrapTrace.binding` — 747–748, 46, 749, 939–940, 750, 870, 941–944
* `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation` — 747–748, 46, 939, 870, 942
* `Ix.Cert.Aggr.V7Child.boundSlot` — 747, 760–761, 848–849, 945–951, 854, 952–954, 757
* `Ix.Cert.Aggr.V7Child.catalogDispatch` — 747–748, 870, 760, 854, 955–957
* `Ix.Cert.Aggr.V7Child.catalogInputs` — 747–748, 846–848, 760–761, 849, 854, 833, 958–959, 850, 776, 960–962, 859, 963, 757, 757
* `Ix.Cert.Aggr.V7Child.decoded_header` — 964–966
* `Ix.Cert.Aggr.V7Child.decoderWords_sound` — 760, 967–969
* `Ix.Cert.Aggr.V7Child.dischargeDispatch` — 747–748, 870, 760, 854, 955–956, 970
* `Ix.Cert.Aggr.V7Child.dischargeInputs` — 747–748, 846–848, 760–761, 849, 854, 971, 958–959, 850, 972, 960–962, 859, 973, 757, 757
* `Ix.Cert.Aggr.V7Child.installed_header` — 964, 937, 308, 974
* `Ix.Cert.Aggr.V7Child.leafWrap` — 747, 760–761, 849, 848, 975–976, 749, 977–978, 750, 979, 940, 870, 980–981, 941, 982–985
* `Ix.Cert.Aggr.V7Child.linkOne_eq` — 986–987
* `Ix.Cert.Aggr.V7Child.pairChildrenBinding` — 748, 958–959, 988–989, 854, 960–962, 990–992
* `Ix.Cert.Aggr.V7Child.pairDispatch` — 747–748, 870, 760, 854, 955–956, 993
* `Ix.Cert.Aggr.V7Child.pairInputs` — 747–748, 846–848, 760–761, 849, 854, 935, 994–995, 958–959, 850, 996, 960–962, 859, 997, 757, 757
* `Ix.Cert.Aggr.V7Child.pairSlotRows` — 747, 975–976, 949–951, 998–999, 760, 1000, 761, 1001–1006, 854, 1007–1010, 757, 757
* `Ix.Cert.Aggr.V7Child.pairSlots` — 747, 975–976, 848, 949–951, 850, 760–761, 849, 854, 1011–1013, 1003–1004, 996, 1007, 859, 1014, 757, 757
* `Ix.Cert.Aggr.V7Child.quadChildrenBinding` — 748, 854, 1015, 786, 872, 1016–1030
* `Ix.Cert.Aggr.V7Child.quadDispatch` — 747–748, 870, 760, 854, 955–956, 1031
* `Ix.Cert.Aggr.V7Child.quadSlotRows` — 747–748, 846–847, 854, 1005–1006, 1032–1046, 1015, 786, 872, 1016, 1021–1025, 1047–1051, 757, 757, 757, 757
* `Ix.Cert.Aggr.V7Child.quadSlots` — 747, 975–976, 848, 949–951, 850, 760–761, 849, 854, 1011, 1052, 952–953, 1053, 757, 757, 757, 757
* `Ix.Cert.Aggr.V7Child.recursiveWrap` — 747, 760–761, 849, 848, 975–976, 749, 977–978, 750, 979, 940, 870, 980–981, 1054–1056, 983–984, 1057
* `Ix.Cert.Aggr.V7Child.remainingDispatch` — 747–748, 870, 760, 854, 955–956, 1058
* `Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected` — 747–748, 870, 760, 854, 1059, 955–956, 1060
* `Ix.Cert.Aggr.V7Child.terminalBinding` — 748–749, 940, 750, 870, 1061–1067
* `Ix.Cert.Aggr.V7Child.verifiedCatalogInputs` — 747–748, 753, 958–959, 749–750, 1068, 776, 755, 837, 1069, 960–961, 1070, 757, 757
* `Ix.Cert.Aggr.V7Child.verifiedPair` — 747–748, 958–959, 749–750, 870, 308, 760, 854, 1068, 996, 956, 993, 962, 960–961, 1071, 757, 757
* `Ix.Cert.Aggr.V7Child.verifiedQuad` — 747–749, 1011, 750, 870, 308, 760, 854, 1052, 956, 1072, 952, 1071, 757, 757, 757, 757
* `Ix.Cert.Aggr.V7Child.verifiedQuadChildren` — 747–748, 1015, 786, 872, 1016, 749–750, 870, 308, 760, 854, 1068, 1052, 956, 1031, 1025, 1021–1024, 1071, 757, 757, 757, 757
* `Ix.Cert.Aggr.V7Child.wrapDispatch` — 747–748, 868–870, 760, 854, 1068, 956, 1073–1074
* `Ix.Cert.Aggr.V7DirectKey.canonical_sizes` — 964, 1075–1076
* `Ix.Cert.Aggr.V7DirectKey.capacity` — 964, 1077–1080
* `Ix.Cert.Aggr.V7DirectKey.covered` — 964, 308, 449, 941, 1077–1078, 1081–1082, 135, 1083
* `Ix.Cert.Aggr.V7DirectKey.dispatch` — 964, 1075–1076, 1084
* `Ix.Cert.Aggr.V7DirectKey.first_message` — 964, 1075, 1085, 1076, 1086
* `Ix.Cert.Aggr.V7DirectKey.installed` — none
* `Ix.Cert.Aggr.V7DirectKey.shard_message` — 964, 1075, 1087, 1076, 1088–1090, 63, 1091
* `Ix.Cert.Aggr.V7DirectReceipt.accepted` — 964, 308, 449, 941, 1081
* `Ix.Cert.Aggr.V7DirectReceipt.canonical` — 1075, 1087, 1092–1097
* `Ix.Cert.Aggr.V7DirectReceipt.qrom_bound` — 728–730, 503–507, 1098–1102, 1–3, 725, 1103, 19, 1104, 21, 727, 731–735, 1105–1106, 524, 1107, 26–27, 343, 1108
* `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound` — 1109, 787–790, 1110–1113, 801–802, 1114, 804–805
* `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound` — 1109, 787–790, 1110, 1115, 826–827, 1116–1117, 804–805
* `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` — 1109, 787–789, 1118–1122
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 1123, 789–790, 1124–1125, 1111, 1126–1132
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 1123, 789–790, 1124–1125, 1115, 826–827, 1116, 1133, 804–805
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 1134–1136, 1123, 789, 1137–1145
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 1123, 789, 1146, 1124, 1147–1148, 826–827, 1149–1150, 1131–1132
* `Ix.Cert.Aggr.aggregated_root_sound` — 1151–1185, 1123, 789, 1186–1191
* `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok` — 1192–1193
* `Ix.Cert.Aggr.quadJoin_sound_19` — 1134–1135, 1194–1224, 1224, 1224, 1224, 1224, 1224–1228, 1225
* `Ix.Cert.Aggr.quadJoin_sound_20` — 1134–1135, 1194–1221, 1229, 1223–1224, 1224, 1224, 1224, 1224, 1224–1228
* `Ix.Cert.Frontend.verifyElabProof_e2e_sound` — 1230–1246, 1243–1246
* `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` — 1230–1232, 1247–1248, 1233–1237, 1240–1241, 1249, 1243–1246, 1243–1246
* `Ix.Cert.Frontend.verifyStandaloneElabV1_sound` — 1250, 1232–1237, 1251–1252
* `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts` — 749, 964, 937, 308, 1253
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding` — 749, 964, 308, 449, 1254–1257
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root` — 749, 964, 1258, 308, 1259–1261, 227, 1262–1264
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree` — 749, 977–978, 750, 939–940, 980–981, 941, 1265–1266
* `Ix.Cert.IxVMBridge.V7Envelope.root_binding` — 749, 964, 308, 1259, 1267, 1260, 1268, 449, 1269–1270
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root` — 964, 308, 1271, 870, 1272, 449, 542, 1273–1274
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root` — 964, 308, 1271, 870, 449, 542, 1275
* `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq` — 1260, 1268, 1272, 226, 1276–1280
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 1281, 8, 1282–1284, 19, 39–41, 21, 1285–1286, 24–27, 1287, 29, 1288–1289
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 1290, 7, 1281, 8, 1291–1293, 1284, 19, 39, 21, 1285–1286, 24–27, 1287, 29, 1288, 1294
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 719, 540, 1295–1300, 1297–1298, 127, 1301–1303, 127, 1304
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 1305, 936, 1306–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 1305, 936, 1306–1308, 1325–1326, 1311–1316, 483, 1327–1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 1305, 936, 1306–1307, 1329–1331, 1325, 1332–1336, 1311–1316, 483, 1327–1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 1337–1340, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 1337, 1341, 1339–1340, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 1337, 1342, 1339–1340, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 1337, 1343, 1339, 1344, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 1337, 1345–1353, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1339, 1354, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 1337, 1355–1356, 1347–1353, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1339, 1357, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 1337, 1358, 1339, 1344, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 1319, 462, 1320, 474, 1314, 476, 1321–1324
* `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds` — 633–642, 605–606, 608, 643–647, 625, 648–662, 642, 605–606, 608, 663–665, 646, 666, 625, 648, 667–673, 654, 674, 656–662, 642, 605–606, 608, 675–677, 646, 678, 625, 648, 679–683, 672–673, 602–612, 684–686, 616, 687, 618–623, 688, 625, 689–693, 433, 602–612, 684–686, 616, 687, 694, 620, 631–632, 621–623, 688, 625, 689–692, 602–612, 684–685, 695, 616, 696, 618–623, 688, 625, 697–700, 693, 433, 602–612, 684–685, 695, 616, 696, 694, 620, 631–632, 621–623, 688, 625, 697–700, 602–612, 684, 614–625, 701–704, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 701–704, 602–612, 684, 614–625, 705–708, 432–433, 602–612, 684, 614–617, 630, 620, 631–632, 621–625, 705–708
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 1359, 1330–1331, 1291, 1360–1363, 1284, 1364–1366, 6, 1367, 462–464, 1368, 474, 1314, 476, 1321–1322, 1369–1370
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — 719, 540, 1295, 1371, 721–723, 1372, 1–3, 725, 19, 726, 21, 727–730, 503–507, 731–737, 524, 1373, 26–27, 343, 739–741
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64` — 719, 540, 1295, 1374–1378, 368–369, 371, 1379–1383, 392, 1384–1389, 672–673
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 1305, 1390–1393, 719, 1359, 1330–1331, 1394–1399, 474, 1314, 476, 1321–1324
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 1305, 719, 1306–1308, 1359, 1330–1331, 1400–1402, 1395–1396, 1403, 474, 1314, 476, 1321–1324
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 1404–1428, 1422–1423, 1429–1432, 1419–1420, 1433–1435
* `Ix.Cert.Security.guardedArity_soundness_133` — 964, 1436, 1330–1331, 1437–1442, 1284, 6, 474, 1314, 476, 1322, 1370
* `Ix.Cert.Security.guardedField_soundness_133` — 964, 1436, 1330–1331, 1437–1441, 1284, 6, 474, 1314, 476, 1322, 1370
* `Ix.Cert.Security.guardedMemo_soundness_133` — 964, 1436, 1330–1331, 438–439, 449, 1443–1446, 1437–1441, 1284, 6, 474, 1314, 476, 1322, 1370
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 964, 1436, 1330–1331, 1437–1442, 1284, 6, 474, 1314, 476, 1322, 1370
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 964, 1436, 1330–1331, 1437–1442, 1284, 6, 474, 1314, 476, 1322, 1370
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 1290, 7, 1291–1292, 19, 39, 21, 1447, 23, 1448, 25–27, 1449–1452
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 1281, 8, 1282–1284, 19, 39–41, 21, 1285–1286, 24–27, 1287, 29, 1288, 1453
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch` — 964, 937, 308, 542, 1454
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe` — 1455–1457
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound` — 564–566, 135, 546–548, 565–566, 1458–1463, 559, 1464–1465, 135, 561–563, 135, 561, 565–566, 1459–1461, 1466, 1462–1463, 1467–1468, 135, 561–563, 135, 561
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` — 1469, 539, 1470–1471, 541–542, 1472–1474, 757, 1475–1476
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound` — 539–544, 337, 5, 338–340, 23, 341, 25–27, 342–344, 545, 135, 546–549, 552–557, 1477, 303–304, 304, 304–305, 135, 558–559, 1478, 135, 561–563, 135, 561
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` — 539–543, 570, 366–367, 415, 368–374, 416, 375, 417–418, 378, 419–422, 387, 389–390, 423, 392, 1479–1482, 432–433
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound` — 539–543, 570, 337, 5, 338–339, 356, 340, 23, 341, 25–27, 342–344, 571, 135, 546–549, 552, 554–557, 1483, 135, 558, 572, 553, 559, 1478, 135, 561–563, 135, 561, 573, 1484, 135, 561–563, 135, 561
* `Ix.Cert.Whir.FixedHopV7Claims.eq_word` — 1485, 760–761, 1486–1491
* `Ix.Cert.Whir.FixedHopV7Claims.root_aggregate` — 1485, 761, 1488, 964, 308, 1271, 870, 1272, 1492–1493, 449, 542, 1494–1495, 1490, 1273–1274, 1496–1501
* `Ix.Cert.Whir.FixedHopV7Claims.root_transfer` — 1485, 760, 1488, 1502–1503, 1489–1490, 1504–1506, 1500, 1507
* `Ix.Cert.Whir.FixedHopV7Claims.same_claims` — 1485, 760–761, 1486–1487, 1508, 1488, 967, 1509, 1489–1490, 1510–1512
* `Ix.Cert.Whir.FixedHopV7Claims.same_limbs` — 1485, 760–761, 1486–1487, 1508, 1488, 967, 1489–1490, 1513–1514
* `Ix.Cert.Whir.FixedHopV7Claims.source_checked` — 1485, 1492, 1515
* `Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64` — 1485, 760–761, 1508, 1488, 1516, 1489, 1517
* `Ix.Cert.Whir.FixedHopV7FullSound.root_checks` — 1485, 760–761, 1509, 1508, 1488–1489, 1518
* `Ix.Cert.Whir.FixedHopV7FullSound.root_wire` — 1485, 761, 1488, 964, 308, 1271, 870, 1272, 1492–1493, 449, 542, 1494–1495, 1273–1274, 1496–1498
* `Ix.Cert.Whir.SingleDigest.accepted` — 1519, 936–937, 541–542, 1520
* `Ix.Cert.Whir.SingleDigest.accepted_aggregate` — 1519, 1521–1522, 977–978, 870, 308, 980, 449, 542, 1523
* `Ix.Cert.Whir.SingleDigest.accepted_fixed` — 1519, 936–937, 308, 542, 1524
* `Ix.Cert.Whir.SingleDigest.address_concrete` — none
* `Ix.Cert.Whir.SingleDigest.aggregateWire_claim` — 1525–1526, 1099, 1527
* `Ix.Cert.Whir.SingleDigest.aggregateWire_concrete` — none
* `Ix.Cert.Whir.SingleDigest.aggregate_concrete` — 1528–1532, 1099, 1527, 1533
* `Ix.Cert.Whir.SingleDigest.allowed_concrete` — none
* `Ix.Cert.Whir.SingleDigest.b2m16_concrete` — none
* `Ix.Cert.Whir.SingleDigest.claim_concrete` — none
* `Ix.Cert.Whir.SingleDigest.fixed_concrete` — 1534–1536
* `Ix.Cert.Whir.SingleDigest.leafInput_eq_iff` — 1259, 1267, 1537–1540
* `Ix.Cert.Whir.SingleDigest.leafInput_ne_nodeInput` — 1541–1546
* `Ix.Cert.Whir.SingleDigest.leafInput_ne_query` — 1541–1542, 1547–1549
* `Ix.Cert.Whir.SingleDigest.narrow_concrete` — none
* `Ix.Cert.Whir.SingleDigest.nodeInput_eq_iff` — 1550–1553, 1539–1540
* `Ix.Cert.Whir.SingleDigest.nodeInput_ne_query` — 1543–1544, 1547–1549
* `Ix.Cert.Whir.SingleDigest.pair_concrete` — 1548, 1554–1555
* `Ix.Cert.Whir.SingleDigest.query_eq_iff` — 1556–1557, 1260, 1268
* `Ix.Cert.Whir.SingleDigest.verify_concrete` — none
* `Ix.Cert.Whir.SingleDigest.vmWire_claim` — 1525, 1099, 1558
* `Ix.Cert.Whir.SingleDigest.vmWire_concrete` — none
* `Ix.Cert.Whir.SingleDigest.whir_concrete` — none
* `Ix.Cert.Whir.V7BatchFraming.checked_batch` — 1559, 936, 1560, 937, 1561–1562
* `Ix.Cert.Whir.V7BatchFraming.checked_mismatch` — 1559, 936, 1560, 937, 1092, 1563, 1561–1562, 1564–1565
* `Ix.Cert.Whir.V7BatchFraming.decoded_mismatch` — 1559–1560, 1092, 1563, 1561, 1566, 1565
* `Ix.Cert.Whir.V7BatchFraming.direct_receipt` — 964, 308, 1271, 870, 750, 748, 824, 542, 95, 49, 1559, 1567–1570
* `Ix.Cert.Whir.V7BatchFraming.fixed_receipt` — 964, 308, 1271, 870, 750, 1272, 1571–1572, 1560, 748, 824, 542, 95, 49, 1559, 1573, 1274, 1568–1569, 1574, 1561, 1575
* `Ix.Cert.Whir.V7BatchFraming.reject_wrong_count` — 1559, 936, 1560, 937, 1092, 1561, 1576–1577
* `Ix.Cert.Whir.V7Circuit.accepted_draw` — 67, 964, 937, 308, 1578, 542, 1092, 291, 1579–1583, 303–304, 304, 304–305, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7Circuit.accepted_scan` — 67, 964, 937, 308, 1578, 542, 291, 1579–1580, 1582, 303–304, 304, 304–305
* `Ix.Cert.Whir.V7Circuit.checks_entry` — 67, 1579
* `Ix.Cert.Whir.V7Circuit.decoder` — 67, 49–50, 1579, 1586–1588, 84–85, 174, 1589–1590
* `Ix.Cert.Whir.V7Circuit.first_layout` — 67, 49–50, 1591
* `Ix.Cert.Whir.V7Circuit.scanned` — 67, 49–50, 1579, 1592
* `Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin` — 964, 937, 308, 542, 1454
* `Ix.Cert.Whir.V7ClaimLink.direct_batch` — 964, 308, 1271, 870, 449, 542, 95, 49, 1559, 1275, 1568
* `Ix.Cert.Whir.V7ClaimLink.fixed_batch` — 964, 308, 1271, 870, 1272, 1492, 449, 542, 95, 49, 1559, 1273–1274, 1568, 1593
* `Ix.Cert.Whir.V7ClaimLink.full_wire_binding` — 937, 1594–1597
* `Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire` — 964, 937, 308, 1578, 542, 1092, 1454, 1581, 291, 333, 1598–1603, 303–304, 304, 304–305
* `Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch` — 937, 1092, 1595, 1581, 1604
* `Ix.Cert.Whir.V7FirstDraw.accepted_draw` — 67, 964, 937, 308, 1578, 542, 1092, 291, 1605, 1580–1582, 1606, 303–304, 304, 304–305, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit` — 67, 964, 937, 308, 1578, 542, 291, 1605, 1580, 1582, 303–304, 304, 304–305
* `Ix.Cert.Whir.V7FirstDraw.decoder` — 67, 49–50, 1605, 1607, 1587–1588, 84–85, 174, 1589–1590
* `Ix.Cert.Whir.V7FirstDraw.draw` — 67, 49–50, 70, 95, 117, 96, 202, 201, 1605, 1608–1613
* `Ix.Cert.Whir.V7FirstDraw.first_circuit` — 67, 49–50, 1605, 1592
* `Ix.Cert.Whir.V7FirstDraw.reached` — 67, 49–50, 937, 1092, 1605, 1614, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7Pinned.accepted_pinned` — 67, 964, 937, 308, 1578, 542, 1092, 291, 1615, 1580–1582, 303–304, 304, 304–305
* `Ix.Cert.Whir.V7Pinned.reached` — 67, 49–50, 937, 1092, 1615–1616, 1581, 1617
* `Ix.Cert.Whir.V7Rom.accepted_first` — 67, 964, 937, 308, 1578, 542, 1092, 291, 1618, 1580–1582, 1619, 303–304, 304, 304–305, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7Rom.accepted_start` — 67, 964, 937, 308, 1578, 542, 291, 1618, 1580, 1582, 303–304, 304, 304–305
* `Ix.Cert.Whir.V7Rom.checked` — 67, 1618, 135–136, 135–136, 1620, 135–136, 1621, 127, 1622
* `Ix.Cert.Whir.V7Rom.observe` — 67, 49–50, 937, 1092, 1618, 1623–1624, 1581, 1617, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7Rom.observe_decoded` — 67, 49–50, 937, 1092, 1625, 46, 1626–1627, 95, 117, 1618, 1628–1637, 1581, 1617, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7Rom.start` — 67, 49–50, 70, 1618, 84–85, 1638–1640
* `Ix.Cert.Whir.V7System.accepted_draw` — 67, 964, 937, 308, 1578, 542, 1092, 291, 1641, 1580–1582, 303–304, 304, 304–305, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.Whir.V7System.checks_entry` — 67, 1641
* `Ix.Cert.Whir.V7System.decoder` — 67, 49–50, 1641, 1587–1588, 84–85, 174, 1589–1590
* `Ix.Cert.Whir.V7System.observed` — 67, 49–50, 937, 1092, 1641, 1592, 1581, 1617, 1584–1585, 1584–1585, 1584–1585
* `Ix.Cert.compileWritten_sound_live` — 1642–1668, 1419–1424, 1669, 1426–1428, 1422–1423, 1429, 1670, 1431–1432, 1419–1420, 1433, 1671–1672, 1419–1421, 1673–1674, 1673, 1675–1676, 1422–1424, 1677, 1426–1428, 1422–1423, 1429, 1678, 1431–1432, 1419–1420, 1433, 1679–1680, 1419–1420, 1433, 1679–1680, 1419–1421, 1673–1674, 1673, 1675–1676, 1422–1424, 1677, 1426–1428, 1422–1423, 1429, 1678, 1431–1432, 1419–1420, 1433, 1679–1680, 1419–1420, 1433, 1679–1687
* `Ix.HostAdmission.Checked.no_empty_type` — 1688, 1643, 1689, 1659, 1653, 1690–1692, 1431–1432, 1693–1694
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 1688, 1643, 1689, 1659, 1653, 1690
* `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound` — 1688, 1643, 1695–1700, 1690, 1701–1703, 1702, 1704–1706, 1705, 1707, 1691–1692, 1431–1432, 1693–1694
* `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` — 1688, 1643, 1708–1709, 1697, 1710–1713, 1702–1703, 1702, 1704–1705, 1707, 1691–1692, 1431–1432, 1693–1694
* `Ix.HostAdmission.certify_pinned_trustAnchors` — 1659, 1653, 1689, 1714–1715, 1705–1706
* `Ix.Kernel.Admission.checkBytesStrict_no_empty_type` — 1716, 1643, 1717–1719, 1653, 1720–1724, 1691, 1725, 1431–1432, 1693, 1726
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 1716, 1643, 1718–1719, 1727, 1653, 1720–1723, 1728, 1691, 1725, 1431–1432, 1693, 1726
* `Ix.Kernel.model_exists` — 1729, 1642–1643, 1730–1733
* `Ix.Kernel.model_exists_cfg` — 1729, 1642–1643, 1730–1731, 1734, 1732, 1735
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 1736–1751, 46, 1752–1753, 1653, 1754–1765
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1842
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1779, 1843–1844, 1782–1804, 1845, 1806–1842
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 1752, 1846–1861, 1746–1747, 1862, 1803, 1863, 1157, 1864–1867, 1152–1154, 1158, 1868–1889, 1774, 1890–1896, 1809–1826, 1172, 1897–1910, 1163, 1911–1927, 450, 1928–1943, 1831–1842, 1944–1949
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 1642–1643, 1950, 1148, 1951–1961
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 1962–1966, 1861, 1967–1969, 1747, 1970–1996, 1084, 1997–2006
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 1779, 202, 449, 1979–1981, 2007–2010, 1989–1991, 2011–2012, 1881, 2013–2019, 2017, 2020–2025, 2019, 2026–2033
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 1962–1964, 1966, 1861, 1967–1969, 1747, 1970–1981, 2034, 1983–1991, 2035–2036, 1994, 2037–2040, 1998–2002, 2041–2043
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 1779, 2044–2056, 2054–2055, 2057–2058, 2045–2056, 2054–2055, 2057–2058
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 1779, 202, 449, 1979–1981, 2007–2008, 2044, 2010, 1989–1991, 2011–2012, 1881, 2013–2016, 2035, 2059, 1994, 2060–2061, 2039–2040, 1998, 2062–2068
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 1962–1964, 1966, 1861, 1967, 2069, 1739, 1876, 46, 1979–1980, 2070–2081
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 1779, 2082, 2045–2056, 2054–2055, 2057–2058, 2045–2056, 2054–2055, 2057–2058
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 2083–2089, 1653, 2090–2100, 2097, 2101–2104, 1426–1427, 2093–2098, 2105–2110, 1426–1427, 2111, 1431–1432
* `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional` — 1688, 1643, 2112–2113, 2086, 2114–2115, 1653, 2116–2118, 1675, 2119–2120, 1427, 135, 2121–2123, 2093–2100, 2097, 2101–2102, 2093–2098, 2120, 1427, 2124, 1431–1432, 2105, 2120, 1427, 2124, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional` — 1688, 1643, 2086, 2114–2115, 1653, 2116–2117, 2125, 1675, 2119–2120, 1427, 135, 2121–2123, 2093–2100, 2097, 2101–2102, 2093–2098, 2120, 1427, 2124, 1431–1432, 2105, 2120, 1427, 2124, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` — 1688, 1643, 2086, 2114–2115, 1653, 2116, 2126–2127, 2120, 1427, 2120, 1427, 135, 2121–2123, 2093–2100, 2097, 2101–2102, 2093–2098, 2120, 1427, 2124, 1431–1432, 2105, 2120, 1427, 2124, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv` — 1688, 1643, 2086, 2114–2115, 1653, 2116, 2126–2127, 1675, 2119–2120, 1427, 2120, 1427, 135, 2121–2123, 2093–2100, 2097, 2101–2102, 2093–2098, 2120, 1427, 2124, 1431–1432, 2105, 2120, 1427, 2124, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional` — 1688, 1643, 2086, 2114–2115, 1653, 2116, 2128–2129, 1675, 2119–2120, 1427, 2093–2098, 2107–2110, 2120, 1427, 2130, 1431–1432, 2105, 2107–2110, 2120, 1427, 2130, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional` — 1688, 1643, 2086, 2114–2115, 1653, 2116, 2131–2132, 1675, 2119–2120, 1427, 2093–2098, 2107–2110, 2120, 1427, 2130, 1431–1432, 2105, 2107–2110, 2120, 1427, 2130, 1431–1432, 2093–2100, 2097, 2101–2104
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 2133, 449, 2134, 1926–1927, 2135–2136, 1157, 2137–2139, 1359, 1330, 2140, 719, 2141–2146, 1292, 1395, 1291, 1360–1361, 2147–2152, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 450, 2133, 449, 2134, 1926–1927, 2135–2136, 1157, 2137–2139, 1359, 1330, 2140, 719, 2141–2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 2157–2158, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 1752, 2159–2205, 448, 2206–2227, 6, 474, 2228, 476, 1321, 2229–2234
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 1752, 2235–2236, 2159–2188, 2237–2238, 2191–2205, 448, 2206–2222, 2239–2240, 2225–2227, 6, 474, 2228, 476, 1321, 2229–2234
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2154
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2009, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 1642–1643, 450, 2263, 2133, 449, 2264–2265, 1926–1927, 2135–2136, 2138, 2246, 1157, 2266, 2139, 1359, 1330, 2140, 719, 2141–2143, 2267, 2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2253, 2268–2269, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262
* `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied` — 438–439, 1157, 2270–2271, 1981, 449, 308, 2272–2275, 1945, 2276, 1947–1949, 2277–2280, 1948, 2281
* `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff` — 438–439, 1157, 2270–2271, 2282
* `IxCCAiur.IxVM.V7LeafMemo.replayed_iff` — 438–439, 1157, 2270–2271, 1981, 308, 748, 941, 2283–2284
* `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo` — 438–439, 1157, 1981, 2285–2286, 1162, 2287, 1170–1171, 1173, 1807, 2288–2296, 2275, 1945, 2276, 1947–1949, 2277–2280, 1948, 2281
* `IxCCAiur.IxVM.V7VectorRun.run_of_lowered` — 438–439, 1157, 1981, 2285–2286, 1170–1171, 1173, 2293, 2289–2291, 2295–2296, 1902–1903, 2297, 1905, 2298–2314, 2275, 1945, 2276, 1947–1949, 2277–2280, 1948, 2281
* `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain` — 1642–1643, 438–439, 1157, 2315, 1981, 2316, 1162, 2317–2318, 1807, 2288, 2319–2321, 941, 2322, 747–748, 46, 749–750, 939–940, 870, 942–944, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328–2334
* `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row` — 748, 941, 308, 2335, 135, 2336
* `IxCCAiur.IxVM.V7VerifiedLeaf.compiled` — 438–439, 1157, 1981, 2315, 748, 941, 308, 1688, 1643, 2316, 2335, 2337, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328
* `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique` — 748, 941, 2338–2340
* `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap` — 1642–1643, 438–439, 1157, 2315, 1981, 2316, 1162, 2317–2318, 1807, 2288, 2319–2321, 941, 2322, 977–978, 750, 979, 940, 870, 749, 980–983, 747, 2341–2342, 849, 848, 975–976, 984, 2343, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328
* `IxCCAiur.IxVM.V7VerifiedWrap.unpack` — 2344–2345
* `IxVM.Refinement.Endpoint.circuitComposed` — none
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 1157, 2346–2348, 1154, 2349–2350, 1158, 2351–2368, 1189, 2369, 1191
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — none
* `Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG` — 1485, 2370, 442–443, 2371–2399
* `Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG` — 1485, 2370, 2373–2388, 2390–2394, 2396–2397
* `Oracle.RelativizedAggr.FixedParentObservedG.covered` — 442–443, 2371, 2400–2401, 2372, 2402–2404, 2396–2397, 2405–2406, 2398, 2407, 2398, 2408–2411, 2409–2410, 2412
* `Oracle.RelativizedAggr.oracleGatedFixedGood_of_fixedParentObservedG` — 442–443, 2371, 2400–2401, 2372, 2402–2404, 2413–2414, 2409–2410, 2415
* `Oracle.RelativizedAggr.ordered_slot_count` — 1485, 2370, 2373, 2375–2380, 2416–2425
* `Refine.Aggr.ChildObserved.single` — 2373, 2377, 760, 202, 2426–2429
* `Refine.Aggr.FixedActive.result` — 1485, 2374, 2430–2435, 760, 2378–2379, 2436–2438
* `Refine.Aggr.FixedAllowed.entry_blob` — 2439–2454, 760, 2455–2479
* `Refine.Aggr.FixedBatch.body` — 1485, 2480–2482, 760–761, 2379, 2483–2488
* `Refine.Aggr.FixedBatch.calculations` — 1485, 2373, 2480, 760, 2378–2379, 2489–2490
* `Refine.Aggr.FixedBatch.canonical` — 2373, 2491, 2480, 2492–2495
* `Refine.Aggr.FixedBatch.canonical_size` — 2496, 2480, 2497
* `Refine.Aggr.FixedBatch.entry` — 1485, 2498, 2377, 2491, 760–761, 2379, 2483–2484, 2499–2501, 562, 2502–2503
* `Refine.Aggr.FixedBatch.extract` — 1485, 2373, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2509–2513, 2500–2501, 562, 2514–2521
* `Refine.Aggr.FixedBatch.pinned` — 2373, 2491, 2480, 2374, 2492–2495, 2522–2525
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 2373–2374, 2526
* `Refine.Aggr.FixedBinding.bridge` — 1485, 2498, 2506, 2439–2440, 2507, 2377, 760, 2378–2379, 2527–2531, 2513
* `Refine.Aggr.FixedBinding.catalog` — 1485, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2530, 2533, 2513
* `Refine.Aggr.FixedBinding.cross` — 1485, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2530, 2534, 2513
* `Refine.Aggr.FixedBinding.discharge` — 1485, 2535, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2530, 2536, 2513
* `Refine.Aggr.FixedBinding.dynamic` — 1485, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2530, 2537, 2513
* `Refine.Aggr.FixedBinding.eval` — 1485, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2530, 2538, 2513
* `Refine.Aggr.FixedBudget.extract` — 1485, 2373–2374, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2539–2540, 2522, 2524, 2510–2513, 2500–2501, 562, 2541, 2521
* `Refine.Aggr.FixedBudget.result` — 1485, 2373–2374, 2480, 760, 2378, 2542, 2379, 2543–2544, 2540, 2522, 2545, 2487, 2546–2548
* `Refine.Aggr.FixedChallenge.transcript` — 2373, 2491, 2374, 2480, 1485, 2549, 2540, 2522, 2493, 2550, 2494, 2546, 2551–2554, 760, 2378, 2542, 2555–2563, 2547, 2564–2566
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 442–443, 447–448, 445–446, 2567–2572, 440, 2573–2574, 2402, 2575, 456, 2576–2582
* `Refine.Aggr.FixedChildBridge.of_leaf` — 2373, 2583, 2375–2376, 442–443, 2584, 2195, 2585–2589, 2521, 2590
* `Refine.Aggr.FixedChildBridge.of_recursive` — 2373, 440, 2583, 2375–2376, 442–443, 2591, 2371, 2585, 456, 2592–2599
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 442–443, 447–448, 445–446, 2567–2572, 2371, 440, 2375–2376, 2402, 2575, 2600–2603
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 964, 2491, 2496, 2604–2607
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 964, 2491, 2496, 2604–2606, 2608
* `Refine.Aggr.FixedClaims.leaf` — 760, 1000, 2609, 761, 2379, 2610, 2377, 2611, 1485, 449, 2491, 2508, 2612–2617, 2511, 2618–2626
* `Refine.Aggr.FixedClaims.recursive` — 760, 1000, 2609, 761, 2379, 2610, 2377, 2611, 1485, 2583, 2375, 2498, 2506, 2627, 2505, 2628–2629, 2508, 2630–2631, 2612–2613, 2632–2635, 2614–2615, 2636–2637, 2616, 2484, 2617, 2638–2643, 2623, 2644–2651, 2520, 2652–2653
* `Refine.Aggr.FixedComp.result` — 1485, 2654–2655, 760–761, 2379, 2656–2677, 2377, 2678–2681
* `Refine.Aggr.FixedDispatch.leaf` — 1485, 2498, 2505, 760–761, 2379, 449, 2506, 2440, 2507–2508, 2682–2683, 2617, 2511–2512, 2684, 2500–2501, 562
* `Refine.Aggr.FixedDispatch.recursive` — 1485, 2583, 2375, 2498, 2506, 2505, 2508, 760–761, 2379, 2682, 2484, 2617, 2638–2640, 2685–2687, 2520, 2652–2653
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2376, 2379, 2688–2689
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1485, 2373, 440, 2583, 2375–2376, 2379, 442–443, 2591, 2584, 2371, 2195, 2585, 456, 2586, 2592, 2587, 2593–2594, 2588, 2595–2596, 2690–2691, 2521, 2590, 2598–2599
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1485, 2376, 2379, 2692–2696
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — none
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2376, 2417, 2688, 2697–2699
* `Refine.Aggr.FixedEntry.result` — 1485, 2507, 2532, 2377, 760, 2378–2379, 2700–2701
* `Refine.Aggr.FixedEval.result` — 1485, 71, 2702, 2661, 2703–2705, 63, 2706, 2377, 760–761, 2379, 2707–2710
* `Refine.Aggr.FixedExecution.calls` — 1485, 2373, 2491, 2374, 2480, 2379, 2711, 2540, 2522, 2712, 2546, 2513, 2713–2714
* `Refine.Aggr.FixedExecution.extract` — 1485, 2373–2374, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2711, 2540, 2522, 2524, 2510–2513, 2500–2501, 562, 2715–2716, 2521
* `Refine.Aggr.FixedFingerprint.result` — 1485, 2702, 2661, 2703, 44, 71, 202, 2717–2721, 2377, 760, 2378–2379, 2722–2725, 2709, 2726–2729
* `Refine.Aggr.FixedInputs.pull` — 1485, 2374, 71, 1261, 760, 2378, 2508, 2379, 2730–2734
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1485, 760–761, 2561, 2611, 2377, 2735–2739
* `Refine.Aggr.FixedLimbs.result` — 1485, 2740, 760, 2378, 2508, 2379, 2741–2742
* `Refine.Aggr.FixedLoader.authenticated_read` — 2743, 2498, 2506, 2377, 760–761, 2379, 2744–2748, 2684
* `Refine.Aggr.FixedLoader.load_sys_one` — 2498, 2506, 2377, 760–761, 2379, 2745, 2749–2750, 2684
* `Refine.Aggr.FixedLogup.result` — 1485, 71, 44, 202, 2751–2752, 2702, 2661, 2666, 2753–2754, 2718, 760, 2668–2677, 2755, 2705, 2756, 2678, 2757–2762, 227, 1626, 2763–2769, 2377, 761, 2379, 2770–2777
* `Refine.Aggr.FixedLookup.lookup` — 1485, 2374, 71, 1261, 760, 2378, 2508, 2379, 2778, 2732–2733, 2779
* `Refine.Aggr.FixedMaps.circuit` — 1485, 760, 2378, 2508, 2379, 1261, 2374, 2780–2782
* `Refine.Aggr.FixedMeta.read` — 1485, 2374, 2430, 1261, 2656, 760, 2378–2379, 2508, 2783–2795, 2782, 2796–2806
* `Refine.Aggr.FixedNode.circuit` — 1485, 2374, 2430, 1261, 2656, 760, 2378, 2508, 2379, 2807, 2795, 2782
* `Refine.Aggr.FixedNode.reads` — 1485, 2374, 71, 2702, 2808–2809, 1261, 760, 2378, 2508, 2379, 2810–2811
* `Refine.Aggr.FixedOodLoop.result` — 1485, 2374, 2812–2824, 2664, 2662–2663, 2666, 2825–2826, 2670, 2676, 2827–2836, 2377, 760–761, 2561, 2837–2853
* `Refine.Aggr.FixedPair.pair` — 1485, 2854–2855, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2856–2857, 2513
* `Refine.Aggr.FixedPair.structural` — 1485, 2854–2855, 2498, 2506, 2439–2440, 2507, 2532, 2377, 760, 2378–2379, 2856, 2858, 2513
* `Refine.Aggr.FixedPair.wrap` — 1485, 2535, 2498, 2506, 2439–2440, 2507, 2377, 760, 2378–2379, 2859, 2856, 2860, 2696, 2861–2863
* `Refine.Aggr.FixedParent.child` — 1485, 2373–2374, 2583, 2375, 2498, 2506, 2505, 2508, 760, 2378–2379, 2864, 2540, 2522, 2524, 2865, 2638, 2866–2870, 2513, 2713
* `Refine.Aggr.FixedParent.covered_miss_le` — 1134, 2871, 26, 2872
* `Refine.Aggr.FixedParent.extract` — 1485, 2373–2376, 760, 2378–2379, 2377, 2873, 2864, 2540, 2522, 2524, 2868, 2874–2875, 2513, 2713, 2876–2879
* `Refine.Aggr.FixedParent.of_replay` — 1485, 2373–2376, 760, 2378, 2377, 2379, 2880–2881, 2876–2879
* `Refine.Aggr.FixedPinLoop.result` — 1485, 2430–2431, 2882–2883, 2542, 2884, 2377, 760, 2378–2379, 2885–2890
* `Refine.Aggr.FixedPinRows.result` — 1485, 2374, 2430–2431, 2891, 2432, 2892, 2433, 2556, 760, 2378–2379, 2893–2896
* `Refine.Aggr.FixedPolicy.extract` — 1485, 2373–2374, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2897, 2540, 2522, 2524, 2510–2513, 2500–2501, 562, 2515, 2898, 2521
* `Refine.Aggr.FixedPolicy.tableFacts` — 1485, 2374, 2379, 2480, 760, 2378, 2373, 2899, 2484, 2492, 2522, 2900, 2489
* `Refine.Aggr.FixedPolicy.widths` — 1485, 2374, 2379, 2480, 760, 2378, 2901, 2487, 2489
* `Refine.Aggr.FixedPrep.merkle` — 1485, 760, 2378, 2611, 2379, 2902–2904
* `Refine.Aggr.FixedPrep.result` — 1485, 760, 2378, 2611, 2379, 2902–2904
* `Refine.Aggr.FixedRangeEntry.child` — 1485, 2583, 2375, 760, 2378, 2377, 2379, 2498, 2506, 2505, 2905, 2638–2640, 2906, 2686–2687, 2520, 2652–2653
* `Refine.Aggr.FixedRangeEntry.join` — 1485, 2583, 2375, 760, 2378, 2377, 2532, 2379, 2498, 2506, 2905, 2638–2640, 2907, 2686–2687, 2520, 2652–2653, 2520, 2652–2653
* `Refine.Aggr.FixedRangeEntry.leaf` — 1485, 760, 2378, 2377, 2532, 2379, 2908, 2736, 2498, 2506, 2905, 2909–2911, 2686
* `Refine.Aggr.FixedRangeEntry.output` — 1485, 760, 2378, 2377, 2532, 2379, 2905, 2912, 2513
* `Refine.Aggr.FixedRangeEntry.root` — 1485, 2583, 2375, 760, 2378, 2377, 2532, 2379, 2736, 2498, 2506, 2905, 2909, 2865, 2638–2640, 2913, 2686–2687, 2520, 2652–2653
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 1134, 2871, 26, 2872
* `Refine.Aggr.FixedRangeExecution.extract` — 1485, 2373–2376, 760, 2378, 2377, 2379, 2914, 2880, 2713, 2876–2879
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1485, 2373–2376, 760, 2378, 2377, 2379, 2914, 2880–2881, 2876–2879
* `Refine.Aggr.FixedRangeLeaf.verify` — 1485, 2373–2374, 2379, 2378, 2915–2917, 2613, 2918, 2542, 2555, 2884, 2557–2560, 2919–2920, 2540, 2522, 2921–2928, 2513, 2713, 2929–2931
* `Refine.Aggr.FixedRangeTree.join` — 2373–2374, 2583, 2375–2376, 2932–2940
* `Refine.Aggr.FixedRangeTree.leaf` — 2373–2374, 2583, 2375–2376, 2941
* `Refine.Aggr.FixedRangeTree.reconstruct` — 2373–2374, 2583, 2375, 2915, 2942–2951, 2929–2930
* `Refine.Aggr.FixedRangeTree.result` — 2373–2374, 2583, 2375–2376, 2540, 2522, 2493, 2524, 2952–2956
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1485, 2498, 2506, 2627, 2505, 2377, 2745, 760, 2630, 761, 2634–2635, 2957, 2484, 2749, 2641, 2958, 2649–2650, 2959–2960
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1485, 2498, 2506, 2627, 2505, 2377, 2745, 760, 2630, 761, 2634–2635, 2957, 2484, 2749, 2641, 2958, 2649–2651, 2959–2960, 2653, 2520, 2652
* `Refine.Aggr.FixedRecursive.result` — 1485, 2498, 2506, 2627, 2505, 2377, 760, 2630, 761, 2634–2635, 2957, 2583, 2375, 2484, 2638, 2641, 2958, 2649–2651, 2959–2963, 2520, 2652–2653
* `Refine.Aggr.FixedRomPull.result` — 1485, 2374, 71, 1261, 760, 2378, 2508, 2379, 2964–2969
* `Refine.Aggr.FixedRoots.facts` — 1485, 2374, 1261, 2430, 2656–2657, 2970, 2795, 2971
* `Refine.Aggr.FixedRoots.result` — 1485, 71, 44, 202, 2702, 2972, 2661, 2703, 2762, 2666, 2827, 2835, 2377, 760, 2378–2379, 2973–2974, 2756, 2975–2978, 2709, 2979
* `Refine.Aggr.FixedSamples.bound` — 2379, 2980–2983, 2377, 760–761, 2984–2987
* `Refine.Aggr.FixedSamples.covered_failure_le` — 1134, 2871, 26, 2872
* `Refine.Aggr.FixedSamples.failure` — 2379, 2988, 562, 2989, 562, 2990
* `Refine.Aggr.FixedSamples.twoRejected` — 2402, 2379, 2991, 2988
* `Refine.Aggr.FixedShard.result` — 202, 1485, 2374, 2812, 2992–2995, 2662–2663, 2996, 2892, 2542, 2997–3001, 2556, 2377, 760–761, 2379, 3002–3022
* `Refine.Aggr.FixedShardLoop.shards` — 1485, 2373, 2491, 2480, 2379, 3023, 2712, 2714, 760, 2378, 2542, 2884, 2556, 2560, 2557–2559, 3024, 2508, 2561, 3025–3034
* `Refine.Aggr.FixedSplit.result` — 1485, 2374, 2430, 3035, 2816, 2431, 2892, 760, 2378, 2434–2435, 2884, 3000, 2555, 2379, 3036–3042
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1485, 2373, 440, 2374, 2371, 2195, 2416, 3043
* `Refine.Aggr.FixedTraversal.extract_range` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2688, 3044, 895, 2403, 2376, 3045–3051
* `Refine.Aggr.FixedTraversal.extract_tree` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2688, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060–3062
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3063
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1485, 2373–2374, 2371, 3064–3068
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060, 3069–3079
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2688, 3044, 895, 2376, 3080–3081, 3046–3047, 2521, 3082, 3048–3051
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060, 3069–3071, 3083–3085
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 2373, 442–443, 2195, 2376, 2575, 2580
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2688, 3044, 895, 2403, 2915, 3086–3087
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060, 3069, 3088–3089
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060, 3069, 3090
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 440, 442–443, 2371, 2375–2376, 2575, 3091
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 440, 442–443, 2371, 2195, 3092, 2375–2376, 2575, 3093
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1485, 2373, 440, 2374, 2371, 2416, 3044, 895, 2403, 2376, 3060, 3069, 3094
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1485, 2373, 440, 2374, 442–443, 2591, 2584, 2371, 2195, 2416, 2688, 3044, 895, 3095–3097
* `Refine.Aggr.FixedVerifiedNode.extract` — 3098, 2373–2374, 449, 442–443, 447–448, 445–446, 2567–2572, 2402, 440, 2403, 3099–3102, 2914, 2864, 2540, 2522, 2524, 3103, 2275, 1945, 2276, 1947–1949, 3104–3106, 1191, 3107–3108, 2876–2879
* `Refine.Aggr.FixedVerifier.acceptance` — 1485, 2373, 2491, 2374, 2480, 2379, 760, 2378, 2711, 2540, 2522, 2524, 2712, 2546, 2513, 2489, 3109, 2713–2714, 2521
* `Refine.Aggr.FixedVerifier.extract` — 1485, 2373–2374, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2864, 2540, 2522, 2524, 2510–2513, 2500–2501, 562, 2715, 2521
* `Refine.Aggr.FixedVerifier.gates` — 1485, 2373–2374, 2504, 449, 2505, 2498, 2506, 2440, 2507–2508, 760–761, 2379, 2864, 2540, 2522, 2524, 2510–2513, 2687, 3110, 1331, 3111–3113, 2521, 3114
* `Refine.Aggr.FixedVerifier.ood` — 1485, 2374, 2812, 3115, 2816–2824, 2664, 2662–2663, 2666, 2825–2826, 2670, 2676, 2827–2836, 2377, 760–761, 2561, 2837–2853
* `Refine.Aggr.FixedVerifier.output` — 2373, 2491, 2480, 449, 2957, 2508, 2712, 3116–3119
* `Refine.Aggr.FixedVerifier.shards` — 1485, 2373, 2491, 2374, 2480, 2379, 760, 2378, 3120–3121, 2540, 2522, 2712, 2546, 2513, 2713, 2489, 3122, 2992, 1261, 2994, 2892, 2542, 2884, 2998, 3001, 2999–3000, 2556, 2377, 760, 2378, 2561, 3123, 3025, 3124–3134, 2895, 3135
* `Refine.Aggr.FixedWeights.weights` — 1485, 2374, 2379, 760–761, 2508, 3136–3140
* `Refine.Aggr.PinnedChild64.hostKeys` — 3141–3142, 949–950, 3143–3144
* `Refine.Aggr.allowedBlob_keys` — 3145–3148
* `Refine.Aggr.children_accepted` — 3149–3150, 2507, 2532, 2377, 760, 2379, 3151, 2684, 135, 3152
* `Refine.Aggr.children_weakAccepted` — 3149–3150, 3153, 2507, 2532, 2377, 760, 2379, 3151, 2684, 63, 3154, 1347, 3155–3160
* `Refine.Aggregation.StructuralMerge64.membership` — 3161–3170
* `Refine.Aggregation.address_order64_refines` — 3171–3172, 2377, 760–761, 2379, 2735, 3173–3176
* `Refine.Aggregation.aggrAddressOrder64_eq_one` — 3177–3178
* `Refine.Aggregation.assert_axioms_merge64_refines` — 3179–3181, 3171–3172, 2557, 2377, 760–761, 2379, 3182–3185, 2684
* `Refine.Aggregation.canonical_root64_refines` — 3163, 3171, 2377, 760–761, 2379, 3186–3188
* `Refine.Aggregation.load_canonical_tree64_refines` — 2504, 3171, 2377, 760–761, 2379, 3189–3190, 2684
* `Refine.Aggregation.load_preimage_addr64_refines` — 2735, 3191, 2377, 760–761, 2379, 3192–3193, 2684
* `Refine.Aggregation.parse_check_env64_refines` — 3194–3195, 2377, 760–761, 2379, 3196–3197
* `Refine.Aggregation.read_address64_calls` — 3195, 2377, 760–761, 2379, 3198
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 1766, 1642–1643, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3208–3209, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3206–3207, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 1766, 1642–1643, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1360–1361, 2147–2150, 3208–3209, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked` — 1766, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2201, 3211–3213
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 442–443, 2371, 2195, 2403, 2375, 3214, 895, 438–439, 2585, 3215–3223
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 442–443, 2371, 2195, 2403, 3224, 895, 438–439, 3225–3227, 3218–3223
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 442–443, 2371, 2195, 3228, 2403, 3224, 895, 438–439, 3229–3230, 3227, 3231
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 442–443, 2371, 2195, 2403, 2402, 895, 3232–3238, 2585, 3239, 3215, 3240–3244, 3241–3243, 3245, 3219–3223, 3219–3223
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 1766, 1752, 1123, 789, 3285, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3268, 3271, 3286, 3272–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3271, 3286, 3272–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3285, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3268, 3271, 3286, 3272–3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3271, 3286, 3272–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 3265–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 1766, 1752, 3295–3301, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 3265–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3265–3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 1766, 1752, 3295–3301, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 3265–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 1766, 1642–1643, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 1766, 1642–1643, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 3276, 469–472, 3277–3278, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 444, 440, 442, 445, 447, 456–458, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264, 466–472, 3302, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 1766, 1752, 1136, 1123, 789, 3309, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1136, 1123, 789, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3310, 1124, 3311, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3310, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1766, 1752, 3295–3301, 444, 440, 442, 445, 447, 456–458, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264, 466–472, 3302, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 462–465, 462–464, 3264, 466–472, 3308, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 440, 442, 445, 447, 456–458, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264, 491, 467–472, 3312, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 1766, 1752, 1136, 1123, 789, 3309, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1136, 1123, 789, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3310, 1124, 3311, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3310, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1766, 1752, 3295–3301, 440, 442, 445, 447, 456–458, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264, 491, 467–472, 3312, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 462–465, 462–464, 3264, 491, 467–472, 3313, 474–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 2403, 3314, 2375, 2604, 3315–3321
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 449, 2403, 3322
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 449, 2403, 442–443, 447–448, 445–446, 2567–2572, 2402, 440, 3099–3101, 3323
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 449, 2403, 438–439, 2375–2376, 3324–3326, 2413, 3327–3328
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 449, 2403, 442–443, 447–448, 445–446, 2567–2572, 2402, 440, 438–439, 3099–3101, 3329–3331, 3323, 3332, 2398, 3333, 3328
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 449, 442–443, 447–448, 445–446, 2567–2570, 440, 438–439, 3334–3335, 3099–3101, 3329–3331, 3336–3337, 3337–3339, 3332, 2398, 3333, 3328, 3340–3341, 482, 3342–3343, 3219–3223
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 2375–2376, 3324
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 442–443, 2371, 2195, 2375–2376, 438–439, 3344, 2402, 3345, 895, 3346–3349, 3219–3223
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 442, 2371, 438–439, 3350, 450, 2195, 443, 448, 446, 3351, 1846, 1198, 3352–3359, 885, 3360, 26, 3361–3365, 392, 483–485, 3279, 483–484, 487–488
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 438–439, 449, 2403, 2375–2376, 3324
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 438–439, 449, 2403, 3366, 442–443, 3367–3373, 2402, 3374–3376
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 438–439, 449, 2403, 3366, 442–443, 3367, 3374–3375
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 1123, 789, 3310, 1124, 3311, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 1136, 1123, 789, 3309, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3310, 1124, 3311, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1136, 1123, 789, 3309, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3310, 1124, 3311, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 466–472, 3411, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1136, 1123, 789, 3309, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 491, 467–472, 3419, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3420, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 6, 3421–3425
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3420, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 6, 3421–3425
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3420, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 3426–3427, 3421–3425, 3428–3429, 466–472, 3411, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3420, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3426–3427, 3421–3425, 3428–3429, 491, 467–472, 3419, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 1846, 885, 508, 3352, 3438–3440, 3360, 26, 3361, 3441
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 1134, 2871, 26, 2872
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 1134, 2871, 26, 2872
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 1134, 2871, 26, 2872
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 2402, 2943, 3442–3443
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1485, 2373, 440, 2374, 442–443, 448, 2591, 2584, 2371, 2195, 2416, 3350, 2688, 450, 446, 3351, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1485, 2373, 440, 2374, 442–443, 448, 2591, 2584, 2371, 2195, 2416, 3350, 2688, 450, 446, 3351, 3233, 3237, 3446, 2491, 3447–3449, 3044, 895, 2376, 3450, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 2373, 442–443, 448, 2195, 3350, 450, 446, 3351, 3451–3455
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1485, 2373, 440, 2374, 442–443, 447–448, 445–446, 2567–2570, 2591, 2584, 2371, 2195, 2416, 3334–3335, 2688, 457–458, 3456, 3336–3337, 3457, 3337, 3458–3462, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted` — 1485, 2373, 440, 2374, 442–443, 448, 2591, 2584, 2371, 2195, 2416, 3350, 2688, 450, 446, 3351, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted` — 1485, 2373, 440, 2374, 442–443, 448, 2591, 2584, 2371, 2195, 2416, 3350, 2688, 450, 446, 3351, 3233, 3237, 3446, 2491, 3447–3449, 3044, 895, 2376, 3450, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 2373, 2491, 2496, 449, 3110, 1331, 3111–3112, 2492, 3463, 3116, 3113–3114
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3502–3507, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 1123, 789, 3287, 1124, 3513–3544
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3502–3507, 3510, 1123, 789, 3287, 1124, 3513–3543, 3545
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3502–3507, 3510, 1136, 1123, 789, 3309, 3514–3543, 3546
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3502–3507, 3510, 1123, 789, 3310, 1124, 3547, 3514–3543, 3548
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3502–3507, 3510, 3514–3531, 3549, 3532, 3550, 3534–3540, 3551, 3542–3543, 3552–3553
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3554–3557, 3396–3397, 3558, 3399–3401, 3559–3562, 3514–3518, 3563, 3520–3522, 3564–3566, 3526–3527, 3529, 3567–3569, 3537, 3570–3573
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3504, 3503, 3507, 3506, 3554–3557, 3396–3397, 3558, 3399–3401, 3559–3562, 1123, 789, 3287, 1124, 3513–3518, 3574, 3520–3522, 3575–3577, 3526–3527, 3530, 3529, 3567, 3578–3580, 3538, 3537, 3570, 3581–3584
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3504, 3503, 3507, 3506, 3554–3557, 3396–3397, 3558, 3399–3401, 3559–3562, 1136, 1123, 789, 3309, 3514–3518, 3574, 3520–3522, 3575–3577, 3526–3527, 3530, 3529, 3567, 3578–3580, 3538, 3537, 3570, 3581–3583, 3585
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3504, 3503, 3507, 3506, 3554–3557, 3396–3397, 3558, 3399–3401, 3559–3562, 1123, 789, 3310, 1124, 3547, 3514–3518, 3574, 3520–3522, 3575–3577, 3526–3527, 3530, 3529, 3567, 3578–3580, 3538, 3537, 3570, 3581–3583, 3586
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3504, 3503, 3507, 3506, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 3514–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3549, 3590–3592, 3538, 3537, 3539, 3593–3597
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 2236, 3464–3481, 3598–3599, 3484–3490, 3600–3601, 2200, 2203, 3602, 2201, 3603, 2204–2205, 448, 2206–2210, 3604–3605, 2214–2216, 2218–2219, 3606–3610, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3504, 3503, 3507, 3506, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 3514–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3549, 3590–3592, 3538, 3537, 3539, 3593–3597
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3514–3518, 3611, 3520–3522, 3612–3614, 3526–3527, 3529, 3549, 3615, 3537, 3616–3618
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 3514–3518, 3619, 3520–3522, 3620–3622, 3526–3527, 3531, 3529, 3623–3624, 3539, 3537, 3625–3628
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 1766, 1642–1643, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2136, 2138, 2246, 1157, 2247, 2139, 1359, 1330, 2140, 719, 2141–2143, 3629, 2250, 1292, 1395, 1291, 3630, 2147, 2251–2253, 3631–3632, 6, 474, 1314, 476, 1322, 2154
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 3232–3233, 442–443, 2371, 2195, 3234–3237, 895, 2402, 3633–3635, 2491, 3448, 3636–3637, 3219–3223, 3219–3223
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 442–443, 2371, 2195, 2375–2376, 3324, 3638–3639
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 438–439, 442, 447, 445, 2371, 3640, 3330–3331, 2403, 3641–3643
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 3350, 1305, 1390–1391, 3382, 1393, 3383–3392, 438–439, 442, 2371, 450, 2195, 443, 448, 446, 3644–3647, 472, 3648, 474, 1314, 476, 3431, 1322, 3649, 1324, 3650, 482–483, 3651, 485, 3652, 483, 3651, 487–488, 3652, 483, 3651, 3653
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 3350, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 438–439, 442, 2371, 450, 2195, 443, 448, 446, 3644–3647, 472, 3648, 474, 1314, 476, 1322, 1324, 3650, 482–483, 3651, 485, 3652, 483, 3651, 487–488, 3652, 483, 3651, 3653
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1337, 3662, 1339–1340, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 3276, 469–472, 3663, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489, 1319, 462, 1320, 474, 1314, 476, 1321–1324, 3276, 469–472, 3663, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414, 3665–3666, 3417–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1337, 3667, 1339, 3668–3670, 1340, 3671–3674, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1337, 3662, 1339, 3668–3670, 1340, 3671–3673, 3675, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3676–3677, 3297–3299, 3678, 3301, 3679–3692, 789, 1305, 1390–1391, 3382, 1393, 3383–3392, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3265–3269, 3693, 3271–3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269, 3693, 3271–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 1390–1391, 3382, 1393, 3383–3392, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 1390–1391, 3382, 1393, 3383–3392, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 1390–1391, 3382, 1393, 3383–3392, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 1390–1391, 3382, 1393, 3383–3392, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 1390–1391, 3382, 1393, 3383–3392, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 491, 467–472, 3313, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 1390–1391, 3382, 1393, 3383–3392, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 491, 467–472, 3313, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 1390–1391, 3382, 1393, 3383–3392, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 491, 467–472, 3313, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 1390–1391, 3382, 1393, 3383–3392, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 491, 467–472, 3313, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 1766, 1752, 1123, 789, 1305, 1390–1391, 3382, 1393, 3383–3392, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3276, 469–472, 3277–3278, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 1390–1391, 3382, 1393, 3383–3392, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3265–3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 3282–3283, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 466–472, 3308, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1123, 789, 3287, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1766, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 3295–3301, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324, 491, 467–472, 3313, 474, 3412, 476, 3413–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 1766, 1752, 1123, 789, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3263, 6, 462–465, 462–464, 3264–3276, 469–472, 3277–3278, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 462–465, 462–464, 3264–3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 1390–1393, 3393, 3383–3385, 3395–3402, 3694, 3388, 3695–3697, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 1390–1393, 3393, 3383–3385, 3395, 3698, 3694, 3388, 3695–3697, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3111, 3699, 1305, 1390–1391, 3700, 1393, 3393, 3383–3385, 3509, 3396–3402, 3694, 3388, 3701, 3696–3697, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 3393, 1306–1308, 3383–3385, 3509, 3702–3704, 3694, 3388, 3705, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395, 3698, 3403–3405, 3388, 3406–3407, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 3393, 1306–1307, 3394, 3384–3385, 3509, 3396–3402, 3409, 3404–3405, 3388, 3406–3407, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 1305, 3393, 1306–1307, 3394, 3384–3385, 3509, 3702, 3409, 3404–3405, 3388, 3406–3407, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3276, 469–472, 3277, 3284, 474, 3412, 476, 3413–3418, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 1390–1391, 3382, 1393, 3383–3392, 1123, 789, 3287, 1124, 3288, 444, 452, 3706
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 1390–1391, 3382, 1393, 3383–3392, 3707–3713, 444, 452, 3706
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1766, 1752, 1305, 1390–1391, 3382, 1393, 3383–3392, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283, 444, 3714, 3706
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 1390–1391, 3382, 1393, 3383–3392, 1123, 789, 3287, 1124, 3288, 3715
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 1390–1391, 3382, 1393, 3383–3392, 3707–3713, 3715
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1766, 1752, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283, 444, 3714, 3706
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 1766, 1752, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 442, 3715, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1123, 789, 3287, 1124, 3288, 444, 452, 3706, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 3707–3713, 444, 452, 3706, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 1123, 789, 3287, 1124, 3288, 3715, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1305, 3393, 1306–1307, 3394, 3384–3385, 3408, 3387, 3409, 3404–3405, 3388, 3406–3407, 3707–3713, 3715, 1311–1316, 483, 3410, 1328, 1319, 462, 1320, 474, 1314, 476, 1322, 1324
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1123, 789, 3287, 1124, 3288, 444, 452, 3706, 3716–3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1123, 789, 3310, 1124, 3311, 444, 452, 3706, 3716–3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 3707–3713, 444, 452, 3706, 3716–3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 1123, 789, 3287, 1124, 3288, 3715–3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 3707–3713, 3715–3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283, 444, 3714, 3706, 3719–3720, 3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283, 1123, 789, 3310, 1124, 3311, 444, 3714, 3706, 3721–3723, 3718
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1766, 1752, 442, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 443, 448, 3256–3258, 461, 3260, 3282–3283, 3707–3713, 444, 3714, 3706, 3721–3723, 3718
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 1123, 789, 3287, 1124, 3513–3518, 3724, 3520–3522, 3725, 3588, 3726, 3526–3530, 3727–3729, 3536–3538, 3730–3733
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 1136, 1123, 789, 3309, 3514–3518, 3724, 3520–3522, 3725, 3588, 3726, 3526–3530, 3727–3729, 3536–3538, 3730–3732, 3734
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 1123, 789, 3310, 1124, 3735, 3514–3518, 3724, 3520–3522, 3725, 3588, 3726, 3526–3530, 3727–3729, 3536–3538, 3730–3732, 3736
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3502–3503, 3508, 3505–3506, 3383–3386, 3737–3738, 3511–3512, 3514–3518, 3739, 3520–3522, 3740, 3588, 3741, 3526–3529, 3531, 3742–3744, 3536–3537, 3539, 3745–3748
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3502–3503, 3508, 3505–3506, 3384–3385, 3509, 3396–3402, 3510–3512, 3514–3518, 3739, 3520–3522, 3740, 3588, 3741, 3526–3529, 3531, 3742–3744, 3536–3537, 3539, 3745–3747, 3749
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3504, 3503, 3507, 3506, 3510, 1123, 789, 3287, 1124, 3513–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3590, 3750, 3592, 3538, 3537, 3539, 3593, 3751, 3595, 3752
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 2236, 3464–3481, 3598–3599, 3484–3490, 3600–3601, 2200, 2203, 3602, 2201, 3603, 2204–2205, 448, 2206–2210, 3604–3605, 2214–2216, 2218–2219, 3606–3610, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3504, 3503, 3507, 3506, 3510, 1123, 789, 3287, 1124, 3513–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3590, 3750, 3592, 3538, 3537, 3539, 3593, 3751, 3595, 3752
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3504, 3503, 3507, 3506, 3510, 1136, 1123, 789, 3309, 3514–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3590, 3750, 3592, 3538, 3537, 3539, 3593, 3751, 3595, 3753
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3246–3247, 442, 447, 445, 2371, 3248–3250, 3498–3501, 3384–3385, 3508–3509, 3396–3402, 3511–3512, 3504, 3503, 3507, 3506, 3510, 1123, 789, 3310, 1124, 3735, 3514–3518, 3574, 3520–3522, 3587–3589, 3526–3527, 3530, 3529, 3531, 3590, 3750, 3592, 3538, 3537, 3539, 3593, 3751, 3595, 3754
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3384–3385, 3508, 3395–3402, 3755, 3511–3512, 3503, 3506, 3514–3518, 3619, 3520–3522, 3620–3622, 3526–3527, 3531, 3529, 3623, 3756, 3539, 3537, 3625, 3757–3758
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 3503, 3506, 3514–3518, 3619, 3520–3522, 3620–3622, 3526–3527, 3531, 3529, 3623, 3756, 3539, 3537, 3625, 3757, 3759
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3384–3385, 3508–3509, 3396–3402, 3510–3512, 3503, 3506, 3514–3518, 3619, 3520–3522, 3620–3622, 3526–3527, 3531, 3529, 3623–3624, 3539, 3537, 3625–3627, 3760
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 1766, 1752, 2159–2182, 2184–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3766–3767, 3536–3537, 3768–3771
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1766, 1752, 2159–2171, 3502, 2172–2182, 2184–2188, 3505, 2189–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 3503, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3506, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3772–3773, 3536–3537, 3768–3770, 3774
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 1766, 1752, 2159–2182, 2184–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3766–3767, 3536–3537, 3768–3770, 3775
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1766, 1752, 2159–2171, 3502, 2172–2182, 2184–2188, 3505, 2189–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 3503, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3506, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3772–3773, 3536–3537, 3768–3770, 3776
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 1766, 1752, 2159–2182, 2184–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3766, 3777, 3536–3537, 3768, 3778–3779
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 1766, 1752, 2159–2171, 3502, 2172–2182, 2184–2188, 3505, 2189–2190, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 3503, 2206–2210, 3494–3495, 2213–2216, 2218–2222, 3506, 3761–3762, 3514–3518, 3763, 3520–3522, 3764, 3621, 3765, 3526–3529, 3772, 3780, 3536–3537, 3768, 3778, 3781
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1361, 2147–2150, 3206–3207, 3514–3518, 3782, 3520–3522, 3783, 3613, 3784, 3526–3527, 3785–3789
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 1766, 1642–1643, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 3790, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1361, 2147–2150, 1282, 3206–3207, 3514–3518, 3782, 3520–3522, 3783, 3613, 3784, 3526–3527, 3785, 3791, 3787–3788, 3792
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 3790, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1361, 2147–2150, 1282, 3206–3207, 3514–3518, 3782, 3520–3522, 3783, 3613, 3784, 3526–3527, 3785, 3791, 3787, 3793–3795
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2136, 2138, 2246, 1157, 2247, 2139, 1359, 1330, 3790, 2140, 719, 2141–2143, 3629, 2250, 1292, 1395, 1291, 1361, 2147, 2251–2253, 1282, 3631–3632, 3514–3518, 3782, 3520–3522, 3783, 3613, 3784, 3526–3527, 3785, 3791, 3787, 3793–3794, 3796
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2136, 1157, 3204, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 3205, 2249, 2146, 1292, 1395, 1291, 1361, 2147–2150, 3206–3207, 3514–3518, 3782, 3520–3522, 3783, 3613, 3784, 3526–3527, 3785–3787, 3793–3794, 3797
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 3798–3803
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 3798–3799, 3802, 3800–3801, 3804
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 3798–3799, 3805, 3802, 3800–3801, 3806–3807
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 3798–3802, 3808, 3807, 3809
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 3798–3799, 3807, 3810–3812
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 3798–3799, 3807, 3810–3811
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 3798–3799, 3801, 46, 3813, 2752, 3814, 3802, 3815–3825
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 3798–3799, 3802, 3801, 46, 3813, 2752, 3814–3824, 3826
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 3798, 3810–3811
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 3827–3832
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 3833–3835, 3827–3829, 3836–3838
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 3827–3829, 3836–3838
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 3798–3801, 3807, 3839
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 3798–3799, 3721, 3807, 3810–3811, 3840–3841
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 46, 3802, 3842–3843
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 3798, 3810–3811
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 3798, 3810–3811, 3844–3845
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 3798, 26, 46, 3802, 3815, 3846, 1643, 438–439, 3847, 449–450, 3848–3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 3798, 26, 46, 3802, 3815, 3846, 1643, 438–439, 3847, 449–450, 3848–3859, 3867, 3861–3865, 3868, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 3798, 26, 46, 3802, 3815, 3846, 1643, 438–439, 3847, 449–450, 3848–3854, 3869–3872, 3856, 3858, 3873–3874, 3861–3863, 3875–3876, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 3798, 26, 46, 3802, 3815, 3846, 1643, 438–439, 3847, 449–450, 3848–3854, 3869–3872, 3856, 3858, 3873, 3877, 3861–3863, 3875–3876, 3878, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 3798, 26, 3846, 1643, 438–439, 1359, 449–450, 3813, 2752, 3815, 3848, 3879–3880, 3851–3852, 3881–3886, 3863, 3887–3888, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 3798, 26, 46, 3802, 3846, 1643, 438–439, 1359, 449–450, 3813, 3848, 3879–3880, 3851–3852, 3881–3885, 3860, 3889, 3863, 3887, 3890, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 3798, 26, 46, 3814, 3846, 1643, 438–439, 1359, 449–450, 3813, 3848, 3879–3880, 3851–3852, 3881–3885, 3842, 3889, 3891, 3863, 3887, 3892, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 3798, 26, 46, 3846, 1643, 438–439, 1359, 449–450, 3848, 3879–3880, 3851–3852, 3881–3885, 3860, 3893, 3863, 3887, 3894–3895, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 3798, 26, 46, 3814, 3846, 1643, 438–439, 1359, 449–450, 3813, 3848, 3879–3880, 3851–3852, 3881–3882, 1291, 3896–3898, 3884, 3874, 3889, 3863, 3887, 3899, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 3798, 26, 46, 3814, 3846, 1643, 438–439, 1359, 449–450, 3813, 3848, 3879–3880, 3851–3852, 3881–3882, 1291, 3896–3898, 3884, 3900, 3889, 3891, 3863, 3887, 3899, 3866
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 3798, 26, 46, 3802, 3815, 3846, 1643, 438–439, 3847, 449–450, 3848–3858, 3901, 3820, 3863, 3902, 3860–3862, 3903–3904, 3866
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3502, 3505, 3503, 3506, 3905–3906, 3384–3385, 3907–3911, 3512, 3912–3915, 3509, 3398, 3916–3919, 3514–3517, 3920–3921, 3520–3522, 3922–3924, 3526–3529, 3531, 3742, 3925, 3744, 3536–3537, 3926–3931
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 2235, 2159–2182, 2184–2187, 2237–2238, 2188, 3502, 3505, 3503, 3506, 3905, 3932, 3384–3385, 3907, 3933–3935, 3909–3910, 3936, 3406, 3937, 3913–3915, 3509, 3398, 3916–3919, 3514–3517, 3938, 3921, 3520–3522, 3939, 3923, 3940, 3526–3529, 3531, 3941–3943, 3536–3537, 3926, 3944–3948
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3949, 3514–3517, 3950–3951, 3520–3522, 3952–3954, 3526–3527, 3529, 3955–3957, 3537, 3958–3961
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3962, 3514–3517, 3963–3964, 3520–3522, 3965, 3953, 3966, 3526–3527, 3529, 3955, 3967–3968, 3537, 3958, 3969–3971
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1766, 1752, 2236, 3464–3481, 3598–3599, 3484–3490, 3600–3601, 2200, 2203, 3602, 2201, 3603, 2204–2205, 448, 2206–2210, 3604–3605, 2214–2216, 2218–2219, 3606–3610, 3503, 3506, 3962, 3514–3517, 3963–3964, 3520–3522, 3965, 3953, 3966, 3526–3527, 3529, 3955, 3967–3968, 3537, 3958, 3969–3971
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3972–3974, 3393, 3906, 3384–3385, 3975, 3910, 3976, 3913–3915, 3509, 3398, 3916–3919, 3514–3517, 3920, 3977, 3520–3522, 3978–3980, 3526–3527, 3529, 3531, 3981–3982, 3537, 3926, 3983–3985
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3972, 3986, 3393, 3932, 3384–3385, 3987, 3910, 3988, 3913–3915, 3509, 3398, 3916–3919, 3514–3517, 3938, 3977, 3520–3522, 3989, 3979, 3990, 3526–3527, 3529, 3531, 3991–3992, 3537, 3926, 3993–3995
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3905–3906, 3384–3385, 3907–3911, 3512, 3912–3915, 3509, 3398, 3916–3919, 3514–3517, 3920, 3977, 3520–3522, 3978–3980, 3526–3527, 3529, 3531, 3624, 3623, 3537, 3926, 3996–3997, 3984, 3998
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1766, 1752, 2236, 3464–3492, 2200–2201, 3493, 2203–2205, 448, 2206–2210, 3494–3495, 2213–2216, 2218–2221, 3496–3497, 2222, 3503, 3506, 3905, 3932, 3384–3385, 3907, 3933–3935, 3909–3910, 3936, 3406, 3937, 3913–3915, 3509, 3398, 3916–3919, 3514–3517, 3938, 3977, 3520–3522, 3989, 3979, 3990, 3526–3527, 3529, 3531, 3999–4000, 3537, 3926, 4001–4002, 3994, 4003
* `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf` — 438–439, 1157, 1981, 2270–2271, 747–750, 824, 941, 308, 907, 4004, 2284, 2274, 4005–4006, 2275, 1945, 2276, 1947–1949, 2277–2280, 1948, 2281, 2275, 4007, 2276, 4008, 1948–1949
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf` — 438–439, 1157, 1981, 2270–2271, 747–750, 824, 941, 308, 1752, 4009, 2284, 2274, 907, 4004, 4010, 135, 2336, 4011–4013, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4014, 2275, 4007, 2276, 4008, 1948–1949
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree` — 438–439, 1157, 1981, 2270–2271, 747–750, 824, 1752, 4015, 4009, 2284, 2274, 907, 4004, 4016–4018, 4016–4019, 2330, 4020–4024, 135, 2336, 4011–4012, 4025, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4026, 2275, 4007, 2276, 4008, 1948–1949, 4027–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4033–4039, 4111, 4041–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4112–4113, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 4107, 4114, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4112–4113, 4115–4116, 3290–3293, 4117, 4115–4116, 3290–3293, 4118–4119, 399, 4120, 4019, 2330–2333, 4121
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 1123, 789, 3310, 1124, 3311, 444, 452, 4123
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 444, 452, 4123
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 1123, 789, 3310, 1124, 3311, 4123
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 4123
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 444, 452, 4123–4124
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 1123, 789, 3310, 1124, 3311, 444, 452, 4125
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 444, 452, 4125
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 1123, 789, 3310, 1124, 3311, 4125
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 4125
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 3295–3301, 444, 452, 4125, 4124
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3295–3301, 444, 452, 4125, 3429, 466–472, 3411, 474, 3430, 476, 3431–3432, 4126, 3434–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 3721, 4127–4130, 3723, 4131–4142
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 2752, 4143–4158
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1123, 789, 3287, 1124, 3288, 444, 452, 3426–3429, 466–472, 3411, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1123, 789, 3310, 1124, 3311, 444, 452, 3426–3429, 466–472, 3411, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 1136, 1123, 789, 3309, 3426–3429, 491, 467–472, 3419, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3295–3301, 3426–3429, 491, 467–472, 3419, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4159, 3427, 4160–4161, 3276, 469–472, 3277, 3284, 474, 4162, 476, 3431, 4163–4167, 3417, 4168, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 3426–3429, 3276, 469–472, 3277, 3284, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4169–4170, 3428–3429, 3276, 469–472, 3277, 3284, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4171–4172, 3428–3429, 3276, 469–472, 3277, 3284, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4169, 4173, 3428–3429, 3276, 469–472, 3277, 3284, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4171, 4174, 3428–3429, 3276, 469–472, 3277, 3284, 474, 3430, 476, 3431–3436, 3417, 3437, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3721, 4175, 3427, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 4176, 4142, 3276, 469–472, 3277, 3284, 474, 4177, 476, 3431, 4178–4182, 3417, 4183, 482–486, 483–485, 3279, 3269–3275, 483–485, 489, 489, 3280–3281, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 444, 452, 1123, 789, 3287, 1124, 3288, 3426–3427, 6, 3428–3429, 466–472, 3411, 474, 4184, 476, 4185, 3431, 4186–4189, 3434, 4190–4191, 3417, 4192, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 444, 452, 1123, 789, 3310, 1124, 3311, 3426–3427, 6, 3428–3429, 466–472, 3411, 474, 4184, 476, 4185, 3431, 4186–4189, 3434, 4190–4191, 3417, 4192, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1136, 1123, 789, 3309, 3426–3427, 6, 3428–3429, 491, 467–472, 3419, 474, 4184, 476, 4185, 3431, 4186–4189, 3434, 4190–4191, 3417, 4192, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 3295–3301, 3426–3427, 6, 3428–3429, 491, 467–472, 3419, 474, 4184, 476, 4185, 3431, 4186–4189, 3434, 4190–4191, 3417, 4192, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 444, 452, 3295–3301, 3426–3427, 4124, 6, 3428–3429, 466–472, 3411, 474, 4184, 476, 4185, 3431, 4186–4189, 3434, 4190–4191, 3417, 4192, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 3276, 469–472, 3277, 4195, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1391, 3382, 1393, 3383–3392, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 3246–3247, 2371, 440, 442, 445, 447, 456–458, 3248–3250, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 3276, 469–472, 3277, 4195, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–485, 489, 489, 3280–3281, 3289–3294, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390, 3654–3656, 3394, 3384–3385, 3408, 3387–3389, 3657–3661, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1393, 3393, 3383–3385, 3395–3402, 3694, 3388, 3695–3697, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 1390–1393, 3393, 3383–3385, 3395–3402, 3694, 3388, 3695–3697, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 3111, 3699, 1305, 1390–1391, 3700, 1393, 3393, 3383–3385, 3509, 3396–3402, 3694, 3388, 3701, 3696–3697, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 3431, 4197–4199, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 1123, 789, 3287, 1124, 3288, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3395–3405, 3388, 3406–3407, 444, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3255, 452, 3256–3258, 461, 459, 3259–3261, 4193–4194, 6, 466–472, 4203, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1766, 1752, 3295–3301, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 2188, 2237–2238, 2191–2193, 1305, 3393, 1306–1307, 3394, 3384–3385, 3509, 3396–3402, 3409, 3404–3405, 3388, 3406–3407, 440, 442, 445, 447, 456–458, 2236, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 4193–4194, 6, 491, 467–472, 4204, 474, 4196, 476, 4185, 4197–4198, 4189, 3414, 4200–4201, 3417, 4202, 482–486, 483–484, 487–488, 486, 483–484, 489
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 444, 452, 1123, 789, 3287, 1124, 3288, 4205
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 444, 452, 1136, 1123, 789, 3309, 4205
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 444, 452, 1123, 789, 3310, 1124, 3311, 4205
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 2235, 2159–2171, 3377, 2173, 3378–3380, 2177–2186, 3381, 4122, 2237–2238, 2191–2193, 6, 444, 452, 3295–3301, 4205
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 444, 452, 1123, 789, 3287, 1124, 3288, 4205, 3429, 466–472, 3411, 474, 3430, 476, 3431–3432, 4126, 3434–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 444, 452, 1136, 1123, 789, 3309, 4205, 3429, 466–472, 3411, 474, 3430, 476, 3431–3432, 4126, 3434–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 444, 452, 1123, 789, 3310, 1124, 3311, 4205, 3429, 466–472, 3411, 474, 3430, 476, 3431–3432, 4126, 3434–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1766, 1752, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 3199–3200, 1785–1788, 1924–1925, 3201–3203, 2200–2201, 3251, 2203, 2195, 441, 443, 448, 3252–3258, 461, 459, 3259–3261, 3282–3283, 6, 444, 452, 3295–3301, 4205, 3429, 466–472, 3411, 474, 3430, 476, 3431–3432, 4126, 3434–3436, 3417, 3437, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 2235, 2169–2171, 4206, 3721, 4207, 444, 442, 445, 447, 443, 446, 448, 2195, 450, 4208–4210, 4142, 466–472, 4211, 474, 4212, 476, 4185, 3431, 4213–4215, 4189, 4180, 4216–4217, 3417, 4218–4222, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 3721, 4207, 444, 442, 445, 447, 443, 446, 448, 2195, 450, 4208, 4223–4224, 4142, 466–472, 4211, 474, 4177, 476, 3431, 4178, 4225, 4180–4182, 3417, 4183, 4219–4222, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 3721, 4207, 4226–4227, 3723, 4131–4132, 4228–4229, 4176, 4176, 4142
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 3630, 2147, 2251–2260, 6, 474, 1314, 476, 1322, 2154
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 1766, 1752, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2136, 2138, 2246, 1157, 2247, 2139, 1359, 1330, 2140, 719, 2141–2143, 3629, 2250, 1292, 1395, 1291, 3630, 2147, 2251–2253, 3631–3632, 6, 474, 1314, 476, 1322, 2154
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 1766, 1752, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2136, 2138, 2246, 1157, 2247, 2139, 1359, 1330, 2140, 719, 2141–2143, 3629, 2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2253, 3631–3632, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153–2156
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 1766, 1752, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2136, 2138, 2246, 1157, 2247, 2139, 1359, 1330, 2140, 719, 2141–2143, 3629, 2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2253, 3631–3632, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 1766, 1752, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2136, 2246, 1157, 2247, 2138–2139, 1359, 1330, 2140, 719, 2141–2143, 2248–2250, 1292, 1395, 1291, 1360–1361, 2147, 2251–2260, 1364–1366, 6, 474, 1314, 476, 1321–1322, 2153, 2261–2262, 2233–2234
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1766, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 1337, 3662, 1339–1340, 1311–1316, 483, 1317–1319, 462, 1320, 474, 1314, 476, 1321–1324, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489, 1319, 462, 1320, 474, 1314, 476, 1321–1324, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414, 3665–3666, 3417–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1766, 1305, 1390–1393, 3393, 3383–3385, 3395–3402, 3694, 3388, 3695–3697, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1766, 3111, 3699, 1305, 1390–1391, 3700, 1393, 3393, 3383–3385, 3509, 3396–3402, 3694, 3388, 3701, 3696–3697, 1752, 444, 440, 442, 445, 447, 456–458, 450, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2200, 2203, 2246, 2201, 3303, 2195, 441, 443, 448, 3252–3255, 452, 3304–3305, 461, 459, 3259, 3306–3307, 3212–3213, 6, 466–472, 3308, 474, 3412, 476, 3431, 3413, 3664, 3414–3418, 482–486, 483–484, 487–488, 486, 483–484, 489
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 447–448, 445–446, 2567–2570, 3334–3335, 2591, 2584, 2371, 2195, 2416, 2688, 457–458, 3456, 450, 3351, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2201, 3211–3213, 3218, 3337, 3457, 3337, 4230, 3459–3462, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 450, 3351, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2201, 3211–3213, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 4231, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2201, 3211, 4232–4233, 2256–2259, 4234, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444, 4235
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 1766, 3350, 2373, 442–443, 448, 446, 2195, 450, 3351, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2201, 3211–3213, 3451–3455
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 450, 3351, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 1924–1925, 3201, 2245, 3210, 2201, 3211–3213, 3233, 3237, 3446, 2491, 3447–3449, 3044, 895, 2376, 3450, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444–3445
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 4231, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2201, 3211, 4232–4233, 2256–2259, 4234, 3233, 3237, 3446, 2491, 3447–3449, 3044, 895, 2376, 3450, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444, 4235
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned` — 1766, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2201, 3211, 4232–4233, 2256–2259, 4234
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 4231, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2201, 3211, 4232–4233, 2256–2259, 4234, 3044, 895, 2403, 2376, 3052, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444, 4235
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted` — 1766, 3350, 1485, 2373, 440, 2374, 442–443, 448, 446, 2591, 2584, 2371, 2195, 2416, 2688, 4231, 1660, 1767–1769, 1653, 1770–1774, 1746, 1775–1776, 2241, 1777, 2242, 1778–1779, 2243–2244, 1785–1788, 2245, 2201, 3211, 4232–4233, 2256–2259, 4234, 3233, 3237, 3446, 2491, 3447–3449, 3044, 895, 2376, 3450, 3046, 3053–3055, 2521, 3056, 3048, 3057, 3050–3051, 3058–3059, 3054–3055, 3444, 4235
* `Refine.EndToEnd.V7BindingDischarge.compiled` — 438–439, 1157, 1981, 2270–2271, 747–750, 743, 824, 752–753, 1752, 4009, 2284, 2274, 4236–4238, 4004, 4239, 757, 757, 135, 2336, 4011–4012, 4240, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4241, 2275, 4007, 2276, 4008, 1948–1949, 4016, 4242–4243, 4022–4024, 135, 2336, 4011–4012, 4025, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4026, 2275, 4007, 2276, 4008, 1948–1949, 4033–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4033–4039, 4111, 4041–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4112–4113, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 4107, 4114, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4112–4113, 4115–4116, 3290–3293, 4244, 4115–4116, 3290–3293, 4245
* `Refine.EndToEnd.V7BindingDischarge.single_digest` — 747–748, 824, 941, 308, 4246–4247
* `Refine.EndToEnd.V7BindingDischarge.single_two_run` — 438–439, 1157, 1981, 2270–2271, 747–750, 743, 824, 752–753, 1752, 4009, 2284, 2274, 4236–4238, 4004, 4239, 941, 308, 4246, 4033–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4033–4039, 4111, 4041–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4112–4113, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 4107, 4114, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4112–4113, 4115–4116, 3290–3293, 4248, 4115–4116, 3290–3293, 4249
* `Refine.EndToEnd.V7CheckedCoverage.checked_aggregate` — 438–439, 1157, 1981, 2270–2271, 747–750, 728, 886, 885, 887, 4250, 503–507, 1752, 4015, 4009, 2284, 2274, 4251–4252, 499, 510–524, 4253, 26, 526–527, 4254–4256, 533, 4257–4258
* `Refine.EndToEnd.V7CheckedCoverage.missing_occurrence` — 438–439, 1157, 1981, 2270–2271, 747–750, 728, 886, 885, 887, 1752, 4015, 4009, 2284, 2274, 888, 4259–4261, 889, 895–897, 4262–4263
* `Refine.EndToEnd.V7CheckedDirect.checked_direct` — 438–439, 1157, 1981, 2270–2271, 4264, 1752, 4009, 4265, 2274, 728–730, 503–507, 1100, 4266, 727, 4267–4269, 734–735, 1105–1106, 524, 1107, 26–27, 343, 4270
* `Refine.EndToEnd.V7CheckedDirect.key_bounds` — 964, 4271, 1079, 1076
* `Refine.EndToEnd.V7DirectCompiled.compiled_direct` — 438–439, 1157, 1981, 2270–2271, 4264, 1752, 4009, 4265, 2274, 728–730, 503–507, 1100, 1–3, 725, 4272, 19, 4273, 21, 727, 731–735, 1105–1106, 524, 1107, 26–27, 343, 4274
* `Refine.EndToEnd.V7DirectCompiled.of_opening` — 438–439, 1157, 1981, 2270–2271, 4264, 1752, 4009, 4265, 2274, 941, 308, 4275–4276, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4014
* `Refine.EndToEnd.V7ExtractedTree.compiled_aggregate` — 438–439, 1157, 1981, 2270–2271, 747–750, 728–730, 503–507, 912, 924, 1752, 4015, 4009, 2284, 2274, 4251–4252, 499, 510–524, 4253, 26, 526–527, 4277, 930–931, 4278, 918, 4279, 4256, 4280, 533, 4281–4285
* `Refine.EndToEnd.V7ExtractedTree.covered_accepted` — 438–439, 1157, 1981, 2270–2271, 747–750, 4286, 4260, 4287
* `Refine.EndToEnd.V7ExtractedTree.of_receipts` — 438–439, 1157, 1981, 2270–2271, 747–750, 1752, 4015, 4009, 2284, 2274, 4260, 824, 4288, 907, 4004, 4016–4018, 4016–4019, 2330, 4020–4024, 135, 2336, 4011–4012, 4025, 2323–2324, 2323, 2325, 2323, 2326, 2323, 2327, 2323, 2328, 3289–3293, 4026, 2275, 4007, 2276, 4008, 1948–1949, 4027–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4033–4039, 4111, 4041–4043, 1705, 1705, 4044–4051, 4048, 4052–4066, 135, 4067–4068, 4048, 4069–4072, 4046–4048, 4052–4055, 4073–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091–4098, 4095, 4099–4101, 1691, 1725, 4102–4106, 4078–4079, 4069, 4080, 4072, 4081, 4048–4050, 4082, 1431, 4083–4084, 1691, 4085–4088, 4046–4047, 4089, 4046–4047, 4090, 1691, 1725, 4091, 4112–4113, 4099–4101, 1691, 1725, 4102–4103, 1705, 4044, 4095–4098, 4107–4108, 4095–4098, 4107, 4114, 4095–4098, 1691, 4109, 4091, 1691, 4110, 4091, 4112–4113, 4115–4116, 3290–3293, 4117, 4115–4116, 3290–3293, 4118
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 936, 4289–4291
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 1534, 4289
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 4292–4293, 1330–1331, 4294–4308, 3244
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 4309–4312, 1330, 4313, 1394, 4314–4315, 4300, 4316–4325, 3244
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 4326–4328, 3641–3642, 4329, 2318, 4330–4332, 3244
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 4309–4310, 4333–4335, 3641–3642, 4329, 2318, 4330, 4336–4337, 3244
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 4309–4310, 4333–4335, 3641–3642, 4329, 2318, 4330, 4336–4341
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 4342–4344, 4322–4323, 4329, 2318, 4330, 4345, 4332, 4308, 3244
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 4342–4344, 4322–4323, 4329, 2318, 4330, 4345, 4332, 4338, 4346–4347, 4339–4340, 4348, 4308
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 4309–4310, 4333–4334, 4349, 4322–4323, 4329, 2318, 4330, 4350, 4337, 3244
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 4309–4310, 4333–4334, 4349, 4322–4323, 4329, 2318, 4330, 4350, 4337–4340, 4351
* `Refine.StarkVerifier.FixedSource.count` — 1485, 2377, 760–761, 2379, 4352–4354
* `Refine.StarkVerifier.FixedSource.pairs` — 1485, 2377, 760–761, 2379, 4355, 2555, 4353, 4356–4357
* `Refine.StarkVerifier.FixedSource.rows` — 1485, 2377, 760–761, 2379, 2373–2374, 2604, 4358, 2882, 4359, 2542, 4300, 4353, 4360–4365
* `Refine.StarkVerifier.FixedSource.transfer` — 1485, 2377, 760–761, 2379, 4366–4367, 4353, 4368–4369
* `RefineG.Combine.ix_aggr_children_acceptedG_closed` — 2370, 2507, 2532, 2377, 760, 2379–2380, 4370, 2684, 4371, 135, 3152, 4372–4376, 4372, 4377, 4374–4376, 4372, 4377, 3245, 4372–4373, 4378, 4375–4376, 4372, 4379, 4378, 4375–4376, 4372, 4379
* `RefineG.Combine.ix_aggr_children_weakAcceptedG_closed` — 2370, 4380–4381, 2507, 2532, 2377, 760, 2379–2380, 4370, 2684, 4371, 63, 3154, 4382, 4378, 4375–4376, 4372, 4383, 4378, 4375–4376, 4372, 4383, 4378, 4375–4376, 2409–2410, 4384, 1347, 4385, 3156–3158, 4386, 3160
* `RefineG.FixedDispatch.fixed_entry_observedGF` — 1485, 2370, 2507, 2532, 2377, 760, 2378–2380, 2700, 4387
* `RefineG.FixedShard.fixed_parent_observedGF_closed` — 1485, 2370, 202, 2373–2374, 2583, 2375, 2498, 2506, 2505, 2508, 760, 2378–2380, 2864, 4388–4390, 2540, 2522, 2524, 2865, 2638, 2866–2868, 4391, 2869, 4392, 2513, 4393
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 2373, 2491, 2496, 2492, 3463
* `WireBridge.FixedChild.pinned_of_domain` — 2373, 2491, 2496, 2604, 2492, 3463, 4394–4395
* `WireBridge.FixedChild.pinned_of_log23` — 2373, 2491, 2496, 2492, 3463, 4396
* `WireBridge.FixedChild.reject_claim_change` — 2374, 2373, 2491, 2496, 4397–4401
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 4402–4417, 2373, 2491, 2496, 2604, 4418–4420, 4394, 4421–4426
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 4427–4428, 2373, 2491, 2496, 2604, 177, 4429–4437, 4394, 4421, 4438–4439, 4422, 4440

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
[43] open  {fri} : Cryptix.CertiFRI.FriParams
[44] open  {start} : ℕ
[45] open  {count} : ℕ
[46] open  {n} : ℕ
[47] open  {user} : ℕ
[48] open  {last} : ℕ
[49] open  {key} : Cryptix.CertiFRI.P3.Digest64
[50] open  {claim} : Cryptix.CertiFRI.P3.Digest64
[51] open  {xs} : Array (Cryptix.CertiFRI.Stark.Node Cryptix.CertiFRI.P3.Goldilocks)
[52] open  {zs} : Array ℕ
[53] open  {ls} : Array Cryptix.CertiFRI.Stark.Lookup
[54] open  {h} : Cryptix.CertiWHIR.Exec.Hop3Rom.P1CircHeaderRes
[55] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.Mem
[56] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.Mem
[57] open  {p} : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Pos
[58] open  step : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result m u start key claim fri count p h xs n zs user ls last
[59] open  {items} : Array Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Item
[60] open  prefixOk : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix m fri p items
[61] open  same : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.prior p) m u
[62] open  commit : Option Cryptix.CertiFRI.P3.Digest64
[63] open  i : ℕ
[64] open  hi : i < (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.system items fri commit).circuits.size
[65] open  v : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[66] open  a : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.prior (p.next h xs n zs ls last)) u v
[67] open  {prog} : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[68] open  {pubIo} : Cryptix.CertiWHIR.Hop4Air.PubIoMap
[69] open  {memSize} : ℕ
[70] open  {tape} : Cryptix.CertiWHIR.Hop4Air.VmTape
[71] open  {base} : ℕ
[72] open  {sp} : ℕ
[73] open  {ret} : ℕ
[74] open  {xs} : List Cryptix.CertiFRI.P3.GoldilocksExt5
[75] open  {c} : Cryptix.CertiFRI.P3.V7.V7Challenger
[76] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Checked prog
[77] open  lo : 10 ≤ sp
[78] open  hi : sp + 9 < 42
[79] open  low : Cryptix.CertiWHIR.Exec.Hop3Rom.StdRam.APP_BASE ≤ base
[80] open  span : base + xs.length < Cryptix.CertiFRI.P3.Goldilocks.order
[81] open  pos : 0 < xs.length
[82] open  bound : xs.length ≤ 2048
[83] open  retOrd : ret < Cryptix.CertiFRI.P3.Goldilocks.order
[84] open  fuel : ℕ
[85] open  st : Cryptix.CertiWHIR.Hop4Air.VmState
[86] open  a : st.pc = 19040
[87] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell sp ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0 = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell base ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell xs.length ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Cells s.mem base xs ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.handle s.mem + 46488) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.AfterDraw tape s.mem c) st
[88] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo memSize tape fuel st = some true
[89] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.Mem
[90] open  {afterBeta} : Cryptix.CertiFRI.P3.V7.V7Challenger
[91] open  {afterGamma} : Cryptix.CertiFRI.P3.V7.V7Challenger
[92] open  {x} : Cryptix.CertiFRI.P3.GoldilocksExt5
[93] open  {y} : Cryptix.CertiFRI.P3.GoldilocksExt5
[94] open  {z0} : Cryptix.CertiFRI.P3.GoldilocksExt5
[95] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[96] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[97] open  {pins} : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Batch
[98] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkLookupLimbs prog = true
[99] open  drawBeta : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (c.observeBytes { data := (List.flatMap Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.bytes (Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.flat pins).toList).toArray }) = (afterBeta, some x)
[100] open  drawGamma : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (afterBeta.observeBytes { data := (Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.bytes x).toArray }) = (afterGamma, some y)
[101] open  a : st.pc = 7482
[102] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Observed tape m s.mem sys pre c z0 sp pins ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle s.mem + 36192) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[103] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[104] open  slots : Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots m x y
[105] open  acc : Cryptix.CertiFRI.P3.GoldilocksExt5
[106] open  nextAcc : Cryptix.CertiFRI.P3.GoldilocksExt5
[107] open (local)  j : Fin 5
[108] open  c : Cryptix.CertiFRI.P3.V7.V7Challenger
[109] open  pins : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Batch
[110] open  pos : 0 < (Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.flat pins).size
[111] open  {msgs} : Array (Cryptix.CertiFRI.Stark.BatchMessage Cryptix.CertiFRI.P3.Goldilocks)
[112] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.Checked prog
[113] open  hi : sp + 1 < 42
[114] open  a : st.pc = 7609
[115] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.Inputs s.mem msgs x y) st
[116] open  {m} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[117] open  {vkMeta} : Cryptix.CertiWHIR.Hop3Air.V7VkDigestMeta
[118] open  {d} : Cryptix.CertiFRI.P3.Digest64
[119] open  {out} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[120] open  p1 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv m sys vkMeta
[121] open  p2 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv m sys pre
[122] open  rows : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2ClaimsAt m pre.headers
[123] open  msgs : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt m pre.messages
[124] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape out sys.fri (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll (Cryptix.CertiWHIR.Hop3Air.v7BatchInit (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) d) (Cryptix.CertiFRI.Stark.batchFirstMessage sys pre)).inner.pending.data.toList
[125] open  empty : c.pending = ByteArray.empty
[126] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkBlocks prog = true
[127] open (local)  k : ℕ
[128] open (local)  hk : k < Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.mainCode.length
[129] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkCalls prog = true
[130] open  trap : Cryptix.CertiWHIR.Exec.Hop3Rom.FailTrap prog Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.addresses.failPc
[131] open (local)  hk : k < (Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubChInitFromBytes Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.initPc Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.b2).length
[132] open  {pc} : ℕ
[133] open  {code} : List Cryptix.CertiWHIR.Hop4Air.VmInstr
[134] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.check prog = true
[135] open (local)  i : ℕ
[136] open (local)  hi : i < prog.size
[137] open  {ci} : ℕ
[138] open  {nodeCur} : ℕ
[139] open  {ranked} : ℕ
[140] open  {romB2Start} : ℕ
[141] open  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[142] open  {claimDig} : Cryptix.CertiFRI.P3.Digest64
[143] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkEntry prog = true
[144] open  index : ci < count
[145] open  bound : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[146] open  rank : ranked ≤ ci
[147] open  a : st.pc = 1227
[148] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.Live s.mem romB2Start innerVk claimDig fri count ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 6) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ranked) st
[149] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkChunks prog = true
[150] open  index : p.ci < count
[151] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Ready s.mem start key claim fri count p) st
[152] open  {rank} : ℕ
[153] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkDecoder prog = true
[154] open  bound : rank ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[155] open  a : st.pc = 3588
[156] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 6) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat rank) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)) st
[157] open  {cursor} : ℕ
[158] open  {pref} : ℕ
[159] open  {argStart} : ℕ
[160] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkLookups prog = true
[161] open  small : ci < Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[162] open  limit : pref ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[163] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[164] open  room : argStart ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLkpArgs
[165] open  a : st.pc = 2562
[166] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_PREF) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ pref ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 4) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 5) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ argStart) st
[167] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkNodes prog = true
[168] open  span : nodeCur + h.nodeLenRaw.toNat ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[169] open  cap : n ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxConsts
[170] open  a : st.pc = 1791
[171] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.t✝ 2) = Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.cell✝ n) st
[172] open  base : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[173] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)) st
[174] open  a : st.pc = 1160
[175] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem start key claim fri) st
[176] open  {group} : ℕ
[177] open  {len} : ℕ
[178] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkWidths prog = true
[179] open  span : cursor + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[180] open  pos : 1 ≤ group
[181] open  lim : group ≤ 8
[182] open  bounded : len ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[183] open  a : st.pc = 2847
[184] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 10) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ len ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_GSIZE) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ group ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ count) st
[185] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkZeros prog = true
[186] open  span : nodeCur + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[187] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxZeros
[188] open  a : st.pc = 2359
[189] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 3) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ count ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.Degrees s.mem nodeCur count) st
[190] open  {off} : ℕ
[191] open  {maxDeg} : ℕ
[192] open  hu : user < 1024
[193] open  hd : maxDeg < 1024
[194] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri) st
[195] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinned prog = true
[196] open (local)  fuel : ℕ
[197] open (local)  st : Cryptix.CertiWHIR.Hop4Air.VmState
[198] open (local)  a : st.pc = 7263
[199] open (local)  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri c.inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[200] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[201] open  {s} : Cryptix.CertiWHIR.Hop4Air.VmState
[202] open  {fuel} : ℕ
[203] open  pc : s.pc = 7482
[204] open  obs : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Observed tape m s.mem sys pre c z0 sp pins
[205] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 99320) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[206] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[207] open (local)  a : ℕ
[208] open (local)  a : (fun a => Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.frame sp a ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.frame a) a
[209] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessageAccumulator prog = true
[210] open  start : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables m sys vkMeta pre
[211] open  one : m Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CONST_ONE = Cryptix.CertiFRI.P3.GoldilocksExt5.one
[212] open  draws : Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.Outcome prog pubIo tape fuel s m sys pre c z0 sp pins
[213] open  ready : Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h
[214] open  num : s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)
[215] open  pc : s.pc = 1791
[216] open  run : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[217] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessages prog = true
[218] open  lo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[219] open  hi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[220] open  len : 72 + (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages < 2 ^ 32
[221] open  a : st.pc = 7138
[222] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.nMsgs = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat pre.messages.size) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt s.mem pre.messages ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[223] open  {c} : ℕ
[224] open  {v} : ℕ
[225] open  {seen} : List UInt8
[226] open  {xs} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[227] open  {j} : ℕ
[228] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkClaimRows prog = true
[229] open  cb : c + xs.size ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaims
[230] open  vb : v + (List.flatMap Array.toList xs.toList).length ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaimVals
[231] open  len : 72 + seen.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs < 2 ^ 32
[232] open  a : st.pc = 7017
[233] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 0) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat j) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat xs.size) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 3) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat c) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 4) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat 0) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt s.mem c v xs ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem fri seen ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[234] open  {next} : Cryptix.CertiFRI.P3.V7.V7Challenger
[235] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinnedMessage prog = true
[236] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some z0)
[237] open  a : st.pc = 7263
[238] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 63128) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[239] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[240] open  hi : sp + 9 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[241] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[242] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some x)
[243] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[244] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkFirst prog = true
[245] open  hi : sp + 8 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[246] open  a : st.pc = 3624
[247] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[248] open  sample : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[249] open  spLo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[250] open  spHi : sp + 6 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[251] open  a : st.pc = Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.start
[252] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[253] open  spHi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[254] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 140000) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[255] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkShape prog = true
[256] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[257] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkVkAuth prog = true
[258] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[259] open  h : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord tape sys pre d m next
[260] open  {w} : UInt64
[261] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 24633 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.sampleBase
[262] open  draw : c.sampleU64 = (next, w)
[263] open  a : st.pc = 24648
[264] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat (sp + 1)) ∧ s.mem sp = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat ret) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.RET0 = Cryptix.CertiWHIR.Exec.Hop3Rom.u64AsWordCell w) st
[265] open  {Inv} : (ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5) → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop
[266] open  {value} : Option Cryptix.CertiFRI.P3.Goldilocks
[267] open  stable : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStable Inv
[268] open  word : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStep prog pubIo memSize tape Inv
[269] open  hi : sp + 8 < 42
[270] open  cap : c.squeezeCtr.toNat + n < Cryptix.CertiFRI.P3.Goldilocks.order
[271] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c = (next, value)
[272] open  a : st.pc = 24633
[273] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.stack✝ s.mem sp ∧ Inv s.mem c ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.handle✝ s.mem + 52 * n) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[274] open  {dst} : ℕ
[275] open  dest : dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.BLK_W + 1 ∨ dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CH_WORDS
[276] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 21561 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.readState
[277] open  a : st.pc = 21561
[278] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ tape.b2Table (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0).c0.toNat = d ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat dst)) st
[279] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[280] open  pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[281] open  d : Cryptix.CertiFRI.P3.Digest64
[282] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[283] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[284] open  p : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First m start key claim fri count h xs n zs user ls last
[285] open  keep : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.frame m u
[286] open  fit : Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5 ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxWidth
[287] open  checks : Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.CheckedColumns u 0 xs.size (Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5)
[288] open  tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[289] open  preset : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[290] open  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[291] open  {D} : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[292] open  {dag4b} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[293] open  {dag4a} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[294] open  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[295] open  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[296] open  {env4b} : ByteArray
[297] open  hStatic4b : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag4b = true
[298] open  hStatic4a : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag4a = true
[299] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4ProdParams preset Cryptix.CertiWHIR.WhirMode.zk) innerVk claim hop3Vk env4b (some hop4aVk) = true
[300] open  hcfgValid : hop3Cfg.isValid = true
[301] open  hSem4b : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag4b (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs
[302] open  hSem4a : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag4a hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[303] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 2 (Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatchInitialClaimM (Cryptix.CertiWHIR.Exec.TraceExtract.macroRowToModel wit.wCur) (Cryptix.CertiWHIR.Exec.TraceExtract.shiftInToModel wit.wShift) wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel wit.gammaSh.toModel) t_i
[304] open (local)  c : Fin 20
[305] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 5 (wit.lamNum.toModel * wit.vNum.toModel + wit.lamDen.toModel * wit.vDen.toModel) t_i
[306] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig
[307] open  {p} : Cryptix.CertiWHIR.WhirParams
[308] open  {env} : ByteArray
[309] open  concrete : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle cfg p innerVk claim hop3Vk env = true
[310] open  rejected : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg p innerVk claim hop3Vk env = false
[311] open  {ctx4b} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[312] open  hctx4b : ctx4b.OK
[313] open  hmLe : ctx4b.p.logNumRows ≤ 27
[314] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx4b.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true
[315] open  hExtract4a : ∀ (hop4aEnv : ByteArray), Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true → Nonempty (Cryptix.CertiWHIR.Exec.TraceExtract.ChronWhirVerAirTrace (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) dag4a)
[316] open  {tier} : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[317] open  {preset} : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[318] open  {dag} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[319] open  {regs} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[320] open  {vk} : Cryptix.CertiFRI.P3.Digest64
[321] open  {h3} : Cryptix.CertiFRI.P3.Digest64
[322] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag = true
[323] open  hs : Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag regs
[324] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) vk claim h3 regs
[325] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift dag = true
[326] open  {ctx} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[327] open  hctx : ctx.OK
[328] open  hmLe : ctx.p.logNumRows ≤ 27
[329] open  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[330] open  hStatic : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[331] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[332] open  hSem : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[333] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[334] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[335] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) vk claim regs
[336] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[337] open  {W_aux} : Type u_1
[338] open  evalPointArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[339] open  targetsArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[340] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[341] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[342] open  hNv : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv
[343] open  hN : Q + Nv ≤ 2 ^ 128
[344] open  proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux → ByteArray
[345] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[346] open (local)  s : Cryptix.CertiFRI.Qrom.COState (Cryptix.CertiFRI.Qrom.VerState Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY W_aux Nv) Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY
[347] open (local)  a : Forge s
[348] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShB8Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[349] open (local)  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[350] open (local)  a : d.isWhir = true
[351] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[352] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[353] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[354] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[355] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[356] open  em : Cryptix.CertiWHIR.ExtraMaskOpening
[357] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[358] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25M24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[359] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[360] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25ZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[361] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[362] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[363] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JM24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[364] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JTransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[365] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4V7JZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[366] open  {RestView} : Type u_1
[367] open  [inst] : Fintype RestView
[368] open  {N_RO} : ℕ
[369] open  {Row} : Type
[370] open  {Digest} : Type
[371] open  [inst] : DecidableEq Row
[372] open  [inst] : DecidableEq Digest
[373] open  [inst] : Fintype Digest
[374] open  [inst] : Nonempty Digest
[375] open  hN : N_RO ≤ 2 ^ 128
[376] open  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[377] open  {xs} : Fin 513 → Cryptix.CertiFRI.P3.GoldilocksField
[378] open  hxs : Function.Injective xs
[379] open  hnz : ∀ (i : Fin 513), xs i ≠ 0
[380] open  {xsHalf} : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[381] open  hxsH : Function.Injective xsHalf
[382] open  hnzH : ∀ (i : Fin 256), xsHalf i ≠ 0
[383] open  hanti : ∀ (i j : Fin 256), xsHalf i ≠ -xsHalf j
[384] open  wTarget : Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[385] open  hwLo : ∀ (j : Fin (2 * 2 ^ 22)), 2 ^ 22 ≤ ↑j → wTarget j = 0
[386] open  tW : Cryptix.CertiFRI.P3.Fp5Model
[387] open  γ : Cryptix.CertiFRI.P3.Fp5Model
[388] open  htW : tW = ∑ c, γ ^ ↑c * ∑ a, wTarget ⟨↑a, ⋯⟩ * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[389] open  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[390] open  hρ : ρ ≠ 0
[391] open  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[392] open  depth : ℕ
[393] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[394] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[395] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[396] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[397] open (local)  evalPoint : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[398] open (local)  targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[399] open (local)  proof : ByteArray
[400] open (local)  a : Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true
[401] open (local)  f : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[402] open (local)  r : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[403] open (local)  z : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[404] open (local)  y : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[405] open  {xs} : Fin 505 → Cryptix.CertiFRI.P3.GoldilocksField
[406] open  hnz : ∀ (i : Fin 505), xs i ≠ 0
[407] open  {xsHalf} : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[408] open  hnzH : ∀ (i : Fin 252), xsHalf i ≠ 0
[409] open  hanti : ∀ (i j : Fin 252), xsHalf i ≠ -xsHalf j
[410] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[411] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[412] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[413] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[414] open (local)  y : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[415] open  {S} : ℕ
[416] open  hSb : S ≤ 2 ^ 11
[417] open  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[418] open  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[419] open  hnz : ∀ (i : Fin 520), xs i ≠ 0
[420] open  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[421] open  hmsb : msbCoord ≠ 0
[422] open  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[423] open  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[424] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[425] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[426] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[427] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[428] open (local)  em : Cryptix.CertiWHIR.ExtraMaskOpening
[429] open (local)  root0 : Cryptix.CertiFRI.P3.Digest64
[430] open (local)  maskTarget : Cryptix.CertiFRI.P3.GoldilocksExt5
[431] open (local)  a : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith Cryptix.CertiWHIR.blake2bWhirOracle p evalPoint targets (some em) proof = some (root0, maskTarget)
[432] open (local)  evalPoint : Fin 23 → Cryptix.CertiFRI.P3.Fp5Model
[433] open (local)  a : Cryptix.CertiWHIR.WhirZkWithWeight.SuffixKerSurj Cryptix.CertiFRI.P3.Fp5Model.embedHom hSN xs (Cryptix.CertiWHIR.WhirZkWithWeight.eqWeights evalPoint)
[434] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[435] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[436] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[437] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[438] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[439] open  {entry} : String
[440] open  {vkA} : ByteArray
[441] open  {vkV} : ByteArray
[442] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[443] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[444] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[445] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[446] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[447] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[448] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[449] open  {idx} : ℕ
[450] open  {rowCap} : ℕ
[451] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[452] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[453] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[454] open  {Qsem} : Ix.Cert.IxVMBridge.Digest16 → Ix.Cert.IxVMBridge.Digest16 → Prop
[455] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest16), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[456] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[457] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[458] open  hsA : kA.toPinnedSystem = some sysA
[459] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[460] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[461] open  hsV : kV.toPinnedSystem = some sysV
[462] open (local)  claimsBytes : ByteArray
[463] open (local)  proofBytes : ByteArray
[464] open (local)  maxLogDeg? : Option ℕ
[465] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[466] open (local)  preparedA : Aiur.Modules.Prepared progA
[467] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[468] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[469] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[470] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[471] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[472] open (local)  κ : ℕ → ℕ → ℝ
[473] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[474] open (local)  A : Type
[475] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[476] open (local)  Q : ℕ
[477] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[478] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[479] open (local)  a : Class A adv root
[480] open (local)  W : Bool → ℕ
[481] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[482] open (local)  d : ℕ
[483] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[484] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[485] open (local)  a : Valid l n
[486] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[487] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[488] open (local)  a : R.Good l n
[489] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[490] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[491] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[492] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[493] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[494] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[495] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[496] open  h : Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true
[497] open  {Msg} : Type u_1
[498] open  {Chal} : ℕ → Type u_2
[499] open  [inst] : (i : ℕ) → Fintype (Chal i)
[500] open  {X} : Type u_3
[501] open  {W} : Type u_4
[502] open  {Y} : Type u_5
[503] open  [inst] : Fintype X
[504] open  [inst] : DecidableEq X
[505] open  [inst] : Fintype W
[506] open  [inst] : Fintype Y
[507] open  [inst] : Nonempty Y
[508] open  {Node} : Type
[509] open  {Witness} : Type
[510] open  {r} : ℕ
[511] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[512] open  {ε} : ℕ → ℝ
[513] open  {ε_rbr} : ℝ
[514] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[515] open  hε : ∀ i < r, ε i ≤ ε_rbr
[516] open  hε0 : 0 ≤ ε_rbr
[517] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[518] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[519] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[520] open  extractChal : (i : ℕ) → Y → Chal i
[521] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[522] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[523] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[524] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[525] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[526] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[527] open  hN : Q + bq.total ≤ 2 ^ 128
[528] open  extractNode : (X → Option Y) → Node → Option Witness
[529] open  childrenOf : (X → Option Y) → Node → List Node
[530] open  queriesOf : Node → List (X × Y)
[531] open  ValidW : Witness → Prop
[532] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[533] open  d : ℕ
[534] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[535] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[536] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[537] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ¬ValidW w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬doomed i t
[538] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[539] open  {expectedInnerVkDigest64} : ByteArray
[540] open  {claimsBytes} : ByteArray
[541] open  {envelope} : ByteArray
[542] open  {hdr} : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[543] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = Except.ok hdr
[544] open  hzkF : hdr.zk = false
[545] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[546] open (local)  hi : i < cfg.phaseTable.size
[547] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[548] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[549] open (local)  D : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[550] open (local)  res : Ix.Cert.Whir.BoundVerifier.VerifiedWhirV2Envelope
[551] open (local)  a : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With (Ix.Cert.Whir.BoundVerifierSound.qromWhirVerHop4Backend D) expectedInnerVkDigest64 claimsBytes envelope = Except.ok res
[552] open (local)  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[553] open (local)  hop3Cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[554] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag
[555] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag 16 349
[556] open (local)  a : cfg.dagLen = dag.size
[557] open (local)  a : cfg.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag
[558] open (local)  hi : i < dag.size
[559] open (local)  a : hop3Cfg.isValid = true
[560] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs
[561] open (local)  a : i < 8
[562] open (local)  j : ℕ
[563] open (local)  a : j < 7
[564] open (local)  viaBridge : Bool
[565] open (local)  t : Ix.Cert.Whir.Hop3Tier
[566] open (local)  p : Ix.Cert.Whir.Hop4Preset
[567] open (local)  hi : i < c.phaseTable.size
[568] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[569] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[570] open  hzkT : hdr.zk = true
[571] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[572] open (local)  a : hdr.viaM24Bridge = false
[573] open (local)  a : hdr.viaM24Bridge = true
[574] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs
[575] open (local)  hi : i < cfg4a.phaseTable.size
[576] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[577] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[578] open (local)  D4a : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[579] open (local)  dag4a : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[580] open (local)  hop4aEnv : ByteArray
[581] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag4a
[582] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag4a 16 349
[583] open (local)  a : cfg4a.dagLen = dag4a.size
[584] open (local)  a : cfg4a.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag4a
[585] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D4a) cfg4a p4a vkC clC h3C hop4aEnv = true
[586] open (local)  hi : i < dag4a.size
[587] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs
[588] open (local)  {W_aux4a} : Type
[589] open (local)  [inst] : Fintype W_aux4a
[590] open (local)  eval4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[591] open (local)  targets4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[592] open (local)  {advU4a} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[593] open (local)  _hAdvU4a : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU4a k)
[594] open (local)  {ψ04a} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[595] open (local)  _hψ04a : Cryptix.CertiFRI.Qrom.IsUnitState ψ04a
[596] open (local)  {Q4a} : ℕ
[597] open (local)  {Nv4a} : ℕ
[598] open (local)  _hNv4a : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv4a
[599] open (local)  _hN4a : Q4a + Nv4a ≤ 2 ^ 128
[600] open (local)  proofOf4a : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a → ByteArray
[601] open (local)  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Aggr.RelativizedQrom.hop4aM24QromCtxForPreset hdr.preset eval4a targets4a) fun s => proofOf4a (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[602] open (local)  {RestView} : Type
[603] open (local)  [inst] : Fintype RestView
[604] open (local)  {S} : ℕ
[605] open (local)  {N_RO} : ℕ
[606] open (local)  {Row} : Type
[607] open (local)  {Digest} : Type
[608] open (local)  [inst] : DecidableEq Row
[609] open (local)  [inst] : DecidableEq Digest
[610] open (local)  [inst] : Fintype Digest
[611] open (local)  [inst] : Nonempty Digest
[612] open (local)  hSb : S ≤ 2 ^ 11
[613] open (local)  _hN_RO : N_RO ≤ 2 ^ 128
[614] open (local)  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[615] open (local)  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[616] open (local)  _hxs : Function.Injective xs
[617] open (local)  _hnz : ∀ (i : Fin 520), xs i ≠ 0
[618] open (local)  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[619] open (local)  _hmsb : msbCoord ≠ 0
[620] open (local)  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[621] open (local)  γ : Cryptix.CertiFRI.P3.Fp5Model
[622] open (local)  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[623] open (local)  _hρ : ρ ≠ 0
[624] open (local)  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[625] open (local)  depth : ℕ
[626] open (local)  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[627] open (local)  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[628] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[629] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[630] open (local)  wEval : Fin (2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model
[631] open (local)  targets : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model
[632] open (local)  _htargets : ∀ (c : Fin 20), targets c = ∑ a, wEval a * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[633] open (local)  d1 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[634] open (local)  d2 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[635] open (local)  a : d1.isV7 = true
[636] open (local)  a : d2.isV7Zk = true
[637] open (local)  {nRo} : ℕ
[638] open (local)  {unopened} : ℕ
[639] open (local)  a : nRo ≤ 2 ^ 128
[640] open (local)  a : unopened ≤ 2 ^ 64
[641] open (local)  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[642] open (local)  {L_total} : ℕ
[643] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[644] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[645] open (local)  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[646] open (local)  _hch : ch.Ok
[647] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[648] open (local)  opened : Finset (Fin L_total)
[649] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[650] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[651] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[652] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[653] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[654] open (local)  logTraceHeight : ℕ
[655] open (local)  _hlogN : 13 ≤ logTraceHeight
[656] open (local)  arities : List ℕ
[657] open (local)  numMainCols : ℕ
[658] open (local)  numLogupCols : ℕ
[659] open (local)  numCircuits : ℕ
[660] open (local)  halfQuotientSlices : ℕ
[661] open (local)  randomizerWidth : ℕ
[662] open (local)  hq1 : 1 ≤ halfQuotientSlices
[663] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[664] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[665] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[666] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[667] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[668] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[669] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[670] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[671] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[672] open (local)  a : N_RO ≤ 2 ^ 128
[673] open (local)  a : L_total ≤ 2 ^ 29
[674] open (local)  _hlogN : 12 ≤ logTraceHeight
[675] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[676] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[677] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[678] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[679] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[680] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[681] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[682] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[683] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[684] open (local)  _hN : N_RO ≤ 2 ^ 128
[685] open (local)  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[686] open (local)  {xs} : Fin 504 → Cryptix.CertiFRI.P3.GoldilocksField
[687] open (local)  _hnz : ∀ (i : Fin 504), xs i ≠ 0
[688] open (local)  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[689] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[690] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[691] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[692] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[693] open (local)  evalPoint : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[694] open (local)  wEval : Fin (2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[695] open (local)  {xs} : Fin 512 → Cryptix.CertiFRI.P3.GoldilocksField
[696] open (local)  _hnz : ∀ (i : Fin 512), xs i ≠ 0
[697] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[698] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[699] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[700] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[701] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[702] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[703] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[704] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[705] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[706] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[707] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[708] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[709] open  {Msg} : Type
[710] open  {Chal} : ℕ → Type
[711] open  {X} : Type
[712] open  {W} : Type
[713] open  {Y} : Type
[714] open  hExtract : ∀ (i : ℕ) (P : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE P e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => P (extractChal i y)) e
[715] open  {VU} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[716] open  hVU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)
[717] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU
[718] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true
[719] open  {vkBytes} : ByteArray
[720] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = Except.ok ()
[721] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7Key
[722] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes = some k
[723] open  {pb} : Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof
[724] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb
[725] open  V : Cryptix.CertiFRI.Exec.Stark.Variant Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64
[726] open  hslots : k.sys.fri.numQueries + 1 ≤ slots
[727] open  r : ℕ
[728] open  {X} : Type u_1
[729] open  {W} : Type u_2
[730] open  {Y} : Type u_3
[731] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[732] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width
[733] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[734] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[735] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[736] open  {V_u} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[737] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V_u x u)
[738] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[739] open  Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[740] open  [inst] : DecidablePred Forge
[741] open  hForge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Forge s → Cryptix.CertiFRI.Qrom.DbHasFlip r (Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨ Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2
[742] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = Except.ok ()
[743] open  {a} : Ix.Cert.Aggr.V7Child.BindingDischarge.Subject
[744] open  {before} : ByteArray
[745] open  {after} : ByteArray
[746] open  matchOk : Ix.Cert.Aggr.V7Child.BindingDischarge.matchesStatements a before after = true
[747] open  {s} : Ix.Cert.Aggr.V7Child.Checked
[748] open  {k} : Ix.Cert.Aggr.V7Child.WrapKeys
[749] open  {zk} : Bool
[750] open  {zkKey} : ByteArray
[751] open  {left} : Ix.Cert.Aggr.V7Child.ReceiptTree
[752] open  {rhs} : ByteArray
[753] open  {r} : Ix.Cert.Aggr.V7Child.EntryReceipt
[754] open  source : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[755] open  entry : r.observed s k
[756] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a left rhs r = true
[757] open (local)  i : Fin 16
[758] open  ok : a.wellFormed = true
[759] open (local)  assumed : Bool
[760] open  {h} : Aiur.Heap MultiStark.F
[761] open  {h'} : Aiur.Heap MultiStark.F
[762] open  {spec} : Ix.Cert.Aggr.V7Child.Val
[763] open  {binding} : Ix.Cert.Aggr.V7Child.Val
[764] open  {ax} : Ix.Cert.Aggr.V7Child.Val
[765] open  {validator} : Ix.Cert.Aggr.V7Child.Val
[766] open  {cls} : Ix.Cert.Aggr.V7Child.Val
[767] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.classOf s (Aiur.Value.tuple [spec, binding, ax, validator]) cls h h'
[768] open  {bytes} : Ix.Cert.Aggr.V7Child.Val
[769] open  {root} : Ix.Cert.Aggr.V7Child.Val
[770] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog s bytes root h h'
[771] open  {axioms} : Ix.Cert.Aggr.V7Child.Val
[772] open  {asm} : Ix.Cert.Aggr.V7Child.Val
[773] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[774] open  {digest} : Ix.Cert.Aggr.V7Child.Val
[775] open  {leaves} : Ix.Cert.Aggr.V7Child.Val
[776] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[777] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.part s digest leaves h h'
[778] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.preimage s digest bytes h h'
[779] open  {os} : Ix.Cert.Aggr.V7Child.Val
[780] open  {ob} : Ix.Cert.Aggr.V7Child.Val
[781] open  {ox} : Ix.Cert.Aggr.V7Child.Val
[782] open  {ov} : Ix.Cert.Aggr.V7Child.Val
[783] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase s (Aiur.Value.tuple [spec, binding, ax, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[784] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.tree s root leaves h h'
[785] open  {l} : Ix.Cert.Aggr.V7Child.PairChild
[786] open  {b} : Ix.Cert.Aggr.V7Child.PairChild
[787] open  {bind} : Ix.Cert.Aggr.ClaimsBindingV7
[788] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[789] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[790] open  {Valid} : Address → (Address → Prop) → Address → Prop
[791] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b true
[792] open  a : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[793] open  d : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[794] open  ha : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) a.statement
[795] open  hd : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) d.statement
[796] open  ta : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim a.statement
[797] open  td : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim d.statement
[798] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.catalogStmt fun m => a.members m ∨ d.members m)
[799] open  rule : Ix.Cert.Aggr.V7Child.CatalogDerivation.LeafStep sem Valid
[800] open (local)  role : Address
[801] open (local)  S : Address → Prop
[802] open (local)  Ax : Address → Prop
[803] open (local)  a : a.members (role, S, Ax) ∨ d.members (role, S, Ax)
[804] open (local)  x : Address
[805] open (local)  a : S x
[806] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b false
[807] open  {modeL} : Aggr.ValidatorMode Address
[808] open  {modeR} : Aggr.ValidatorMode Address
[809] open  {klass} : Address
[810] open  {SL} : Address → Prop
[811] open  {SR} : Address → Prop
[812] open  {AxL} : Address → Prop
[813] open  {AxR} : Address → Prop
[814] open  dl : modeL.isBindingDischarged = true
[815] open  dr : modeR.isBindingDischarged = true
[816] open  cl : modeL = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeL.bindingOf klass
[817] open  cr : modeR = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeR.bindingOf klass
[818] open  hl : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[819] open  hr : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[820] open  tl : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[821] open  tr : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[822] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.literalClass klass) (fun x => SL x ∨ SR x) (fun x => False) (fun x => AxL x ∨ AxR x) (fun x => False) fun x => False)
[823] open (local)  a : SL x ∨ SR x
[824] open  {t} : Ix.Cert.Aggr.V7Child.ReceiptTree
[825] open  checked : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[826] open  {S} : Address → Prop
[827] open  {Ax} : Address → Prop
[828] open  left : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[829] open  right : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k (Ix.Cert.Aggr.V7Child.PairChild.leaf a.role rhs)) (Aggr.AggrNodeStmt.bindingStmt a.binding)
[830] open  child : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[831] open  valid : sem.BindingValid a.binding
[832] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.validated a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[833] open  {catalog} : Bool
[834] open  h : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b catalog
[835] open  dispatch : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[836] open  body : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[837] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k r.calls = true
[838] open  rows : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls l.envelope b.envelope = true
[839] open  left : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k l
[840] open  right : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k b
[841] open  terminal : Ix.Cert.Aggr.V7Child.CatalogReceipt.rootOk k zkKey zk r
[842] open  ok : Ix.Cert.Aggr.V7Child.DischargeChecks.context s (Aiur.Value.tuple [spec, binding, axioms, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[843] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding s bytes spec binding h h'
[844] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[845] open  loaded : Ix.Cert.Aggr.V7Child.DischargeChecks.preimage s digest bytes h h'
[846] open  {vm} : Ix.Cert.Aggr.V7Child.Val
[847] open  {self} : Ix.Cert.Aggr.V7Child.Val
[848] open  {r} : Ix.Cert.Aggr.V7Child.Val
[849] open  {cs} : Ix.Cert.Aggr.V7Child.Calls
[850] open  {out} : Ix.Cert.IxVMBridge.Digest16
[851] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Links.program = true
[852] open  one : Ix.Cert.Aggr.V7Child.linkOne s.src = true
[853] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_dynamic_link" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[854] open  {calls} : Ix.Cert.Aggr.V7Child.Calls
[855] open  helpers : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[856] open  left : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k l) (Ix.Cert.Aggr.V7Child.PairChild.wire k l) l.envelope = Except.ok ()
[857] open  right : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[858] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls l.envelope b.envelope = true
[859] open  sub : List.Sublist cs calls
[860] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_eval" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[861] open  {p} : Ix.Cert.Aggr.V7Child.EntryReceipt
[862] open  dispatchOk : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[863] open  entry : p.observed s k
[864] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dynamicLink
[865] open  terminal : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) p.statement) p.envelope = Except.ok ()
[866] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dischargeEval
[867] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies p.calls l.envelope b.envelope = true
[868] open  {kind} : MultiStark.F
[869] open  {child} : ByteArray
[870] open  {statement} : ByteArray
[871] open  run : Ix.Cert.Aggr.V7Child.ObservedEntry s k kind child statement
[872] open  {c} : Ix.Cert.Aggr.V7Child.PairChild
[873] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[874] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Ranges.program = true
[875] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_join" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[876] open  variant : Ix.Cert.Aggr.V7Child.RangeChecks.Variant s
[877] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_leaf" [vm, self, IxVM.Refinement.digestValue out] h r h' cs
[878] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_output_range_v7" [IxVM.Refinement.digestValue out] h r h' cs
[879] open  checked : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[880] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_root" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[881] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeJoin
[882] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeLeaf
[883] open  valid : Ix.Cert.Aggr.V7Child.canonicalDecoders p.calls = true
[884] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeRoot
[885] open  {A} : Type
[886] open  {Y} : Type u_2
[887] open  [inst] : DecidableEq Y
[888] open  {p} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[889] open  {db} : X → Option Y
[890] open  {n} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A
[891] open  {w} : Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[892] open  read : p.read db n = some w
[893] open  {vm} : ByteArray → Prop
[894] open  {budget} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[895] open  {d} : ℕ
[896] open  {qs} : List (X × Y)
[897] open  {credit} : ℕ
[898] open  passed : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries budget db n d = some (qs, credit)
[899] open  valid : ∀ (m : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children n m → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm m.mode (p.layer m)
[900] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree (Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer)
[901] open  full : Ix.Cert.Aggr.V7Child.ReceiptTree.Full p.children n d
[902] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen p.read p.next db n d = some rose
[903] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Valid s k zkKey vm) rose
[904] open  {run} : ByteArray → Prop
[905] open  {x} : Ix.Cert.Aggr.V7Child.ReceiptTree
[906] open  source : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[907] open  ok : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey zk t = true
[908] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k run t
[909] open  {p} : List ℕ
[910] open  found : t.atPath p = some x
[911] open  t : Ix.Cert.Aggr.V7Child.ReceiptTree
[912] open  {N} : Type
[913] open  {read} : (X → Option Y) → N → Option W
[914] open  {next} : (X → Option Y) → N → List N
[915] open  {valid} : W → Prop
[916] open  {n} : N
[917] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree W
[918] open  key : N → Bool × Ix.Cert.Aggr.V7Child.PairChild
[919] open  project : W → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[920] open  localOk : ∀ (i : N) (w : W), read db i = some w → valid w → (project w).output = (key i).2 ∧ List.map key (next db i) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm (key i).1 (project w)
[921] open  depth : Ix.Cert.Aggr.V7Child.ReceiptTree.Full (next db) n d
[922] open  extracted : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[923] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid valid rose
[924] open  {T} : Type
[925] open  {read} : (X → Option Y) → N → Option T
[926] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree T
[927] open  {valid} : T → Prop
[928] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[929] open  localOk : ∀ (m : N), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached (next db) n m → ∀ (w : T), read db m = some w → valid w
[930] open  next : (X → Option Y) → N → List N
[931] open  queries : N → List (X × Y)
[932] open  budget : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[933] open  db : X → Option Y
[934] open  n : N
[935] open  {mode} : Bool
[936] open  {key} : ByteArray
[937] open  {wire} : ByteArray
[938] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[939] open  {leafEnv} : ByteArray
[940] open  {rootEnv} : ByteArray
[941] open  {claim} : Ix.Claim
[942] open  path : Ix.Cert.Aggr.V7Child.WrapTrace s k leafEnv n statement
[943] open  leafOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false k.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim) leafEnv = Except.ok ()
[944] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[945] open  {k} : Ix.Cert.Aggr.V7Child.Val
[946] open  {vmVk} : Ix.Cert.Aggr.V7Child.Val
[947] open  {selfVk} : Ix.Cert.Aggr.V7Child.Val
[948] open  {slot} : MultiStark.F
[949] open  {vi} : ℕ
[950] open  {ai} : ℕ
[951] open  {allowed} : Ix.Cert.IxVMBridge.Digest16
[952] open  canon : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[953] open  sub : ∀ c ∈ cs, c ∈ calls
[954] open  child : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k, Aiur.Value.field slot, vmVk, selfVk, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h r h' cs
[955] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[956] open  entry : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) MultiStark.aggregateV7Entry [IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 statement))] [] (Aiur.Value.tuple []) h calls
[957] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k calls = true
[958] open  {left} : Ix.Cert.Aggr.V7Child.PairChild
[959] open  {right} : Ix.Cert.Aggr.V7Child.PairChild
[960] open  leftOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left) (Ix.Cert.Aggr.V7Child.PairChild.wire k left) left.envelope = Except.ok ()
[961] open  rightOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right) (Ix.Cert.Aggr.V7Child.PairChild.wire k right) right.envelope = Except.ok ()
[962] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left.envelope right.envelope = true
[963] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.catalogName catalog) [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[964] open  {vk} : ByteArray
[965] open  {key} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[966] open  ok : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some key
[967] open  {xs} : List MultiStark.F
[968] open  {v} : Ix.Cert.Aggr.V7Child.Val
[969] open  ok : Ix.Cert.Aggr.V7Child.decoderWords h v = some xs
[970] open  identity : Ix.Cert.Aggr.V7Child.dischargeIdentity k calls = true
[971] open  {kind} : Aggr.ChildKind
[972] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Discharge.program = true
[973] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_binding" [Ix.Cert.Aggr.V7Child.natV kind.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[974] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk wire env = Except.ok ()
[975] open  {vmAddr} : Ix.Cert.Aggr.V7Child.Val
[976] open  {selfAddr} : Ix.Cert.Aggr.V7Child.Val
[977] open  {vmKey} : ByteArray
[978] open  {selfKey} : ByteArray
[979] open  {childEnv} : ByteArray
[980] open  {vmIdx} : ℕ
[981] open  {aggrIdx} : ℕ
[982] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = Except.ok ()
[983] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = Except.ok ()
[984] open  wire : Ix.Cert.Aggr.V7Child.carriesBody cs childEnv = true
[985] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[986] open  {ctx} : Ix.Cert.Aggr.V7Child.Checked
[987] open  ok : Ix.Cert.Aggr.V7Child.linkOne ctx.src = true
[988] open  {left'} : Ix.Cert.Aggr.V7Child.PairChild
[989] open  {right'} : Ix.Cert.Aggr.V7Child.PairChild
[990] open  leftOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left') (Ix.Cert.Aggr.V7Child.PairChild.wire k left') left'.envelope = Except.ok ()
[991] open  rightOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right') (Ix.Cert.Aggr.V7Child.PairChild.wire k right') right'.envelope = Except.ok ()
[992] open  wire' : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left'.envelope right'.envelope = true
[993] open  identity : Ix.Cert.Aggr.V7Child.pairIdentity k calls = true
[994] open  {lk} : Aggr.ChildKind
[995] open  {rk} : Aggr.ChildKind
[996] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Pair.program = true
[997] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName mode) [Ix.Cert.Aggr.V7Child.natV lk.code, Ix.Cert.Aggr.V7Child.natV rk.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[998] open  {leftKind} : MultiStark.F
[999] open  {rightKind} : MultiStark.F
[1000] open  {m} : Aiur.Heap MultiStark.F
[1001] open  {d} : Ix.Cert.Aggr.V7Child.Val
[1002] open  {e} : Ix.Cert.Aggr.V7Child.Val
[1003] open  {left} : List MultiStark.F
[1004] open  {right} : List MultiStark.F
[1005] open  {cs₀} : Ix.Cert.Aggr.V7Child.Calls
[1006] open  {cs₁} : Ix.Cert.Aggr.V7Child.Calls
[1007] open  rows : Ix.Cert.Aggr.V7Child.pairRows calls = some (left, right)
[1008] open  sub : List.Sublist (cs₀ ++ cs₁) calls
[1009] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field leftKind, Aiur.Value.field 0, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h d m cs₀
[1010] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field rightKind, Aiur.Value.field 1, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] m e h' cs₁
[1011] open  {structural} : Bool
[1012] open  {lk} : MultiStark.F
[1013] open  {rk} : MultiStark.F
[1014] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName structural) [Aiur.Value.field lk, Aiur.Value.field rk, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1015] open  {a} : Ix.Cert.Aggr.V7Child.PairChild
[1016] open  {d} : Ix.Cert.Aggr.V7Child.PairChild
[1017] open  {a'} : Ix.Cert.Aggr.V7Child.PairChild
[1018] open  {b'} : Ix.Cert.Aggr.V7Child.PairChild
[1019] open  {c'} : Ix.Cert.Aggr.V7Child.PairChild
[1020] open  {d'} : Ix.Cert.Aggr.V7Child.PairChild
[1021] open  okA : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a) (Ix.Cert.Aggr.V7Child.PairChild.wire k a) a.envelope = Except.ok ()
[1022] open  okB : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[1023] open  okC : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[1024] open  okD : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d) (Ix.Cert.Aggr.V7Child.PairChild.wire k d) d.envelope = Except.ok ()
[1025] open  wire : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true
[1026] open  okA' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a') (Ix.Cert.Aggr.V7Child.PairChild.wire k a') a'.envelope = Except.ok ()
[1027] open  okB' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b') (Ix.Cert.Aggr.V7Child.PairChild.wire k b') b'.envelope = Except.ok ()
[1028] open  okC' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c') (Ix.Cert.Aggr.V7Child.PairChild.wire k c') c'.envelope = Except.ok ()
[1029] open  okD' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d') (Ix.Cert.Aggr.V7Child.PairChild.wire k d') d'.envelope = Except.ok ()
[1030] open  wire' : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a'.envelope b'.envelope c'.envelope d'.envelope = true
[1031] open  identity : Ix.Cert.Aggr.V7Child.quadIdentity k calls = true
[1032] open  {cs₂} : Ix.Cert.Aggr.V7Child.Calls
[1033] open  {cs₃} : Ix.Cert.Aggr.V7Child.Calls
[1034] open  {h₀} : Aiur.Heap MultiStark.F
[1035] open  {h₁} : Aiur.Heap MultiStark.F
[1036] open  {h₂} : Aiur.Heap MultiStark.F
[1037] open  {h₃} : Aiur.Heap MultiStark.F
[1038] open  {h₄} : Aiur.Heap MultiStark.F
[1039] open  {k₀} : Ix.Cert.Aggr.V7Child.Val
[1040] open  {k₁} : Ix.Cert.Aggr.V7Child.Val
[1041] open  {k₂} : Ix.Cert.Aggr.V7Child.Val
[1042] open  {k₃} : Ix.Cert.Aggr.V7Child.Val
[1043] open  {d₀} : Ix.Cert.Aggr.V7Child.Val
[1044] open  {d₁} : Ix.Cert.Aggr.V7Child.Val
[1045] open  {d₂} : Ix.Cert.Aggr.V7Child.Val
[1046] open  {d₃} : Ix.Cert.Aggr.V7Child.Val
[1047] open  sub : List.Sublist (cs₀ ++ (cs₁ ++ (cs₂ ++ cs₃))) calls
[1048] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₀, Aiur.Value.field 0, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₀ d₀ h₁ cs₀
[1049] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₁, Aiur.Value.field 1, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₁ d₁ h₂ cs₁
[1050] open  child₂ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₂, Aiur.Value.field 2, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₂ d₂ h₃ cs₂
[1051] open  child₃ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₃, Aiur.Value.field 3, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₃ d₃ h₄ cs₃
[1052] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Quad.program = true
[1053] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.quadName structural) [vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1054] open  {childAllowed} : ByteArray
[1055] open  {childStatement} : ByteArray
[1056] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false selfKey (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement) childEnv = Except.ok ()
[1057] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[1058] open  identity : Ix.Cert.Aggr.V7Child.remainingIdentity k statement calls = true
[1059] open  {tag} : Ix.Cert.Aggr.V7Child.RemainingShape
[1060] open  selected : Ix.Cert.Aggr.V7Child.remainingSelection k statement calls = some tag
[1061] open  {zk'} : Bool
[1062] open  {key'} : ByteArray
[1063] open  {allowed'} : ByteArray
[1064] open  {statement'} : ByteArray
[1065] open  {idx'} : Ix.Cert.Aggr.V7Child.EntryIndex
[1066] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[1067] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk' key' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed' (↑idx') statement') rootEnv = Except.ok ()
[1068] open  dispatchChecked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[1069] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls left.envelope right.envelope = true
[1070] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) r.envelope = Except.ok ()
[1071] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) env = Except.ok ()
[1072] open  controller : List.any calls (Ix.Cert.Aggr.V7Child.matchesQuad k structural statement) = true
[1073] open  identity : Ix.Cert.Aggr.V7Child.wrapIdentity k kind statement calls = true
[1074] open  wire : Ix.Cert.Aggr.V7Child.carriesBody calls child = true
[1075] open  {k} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1076] open  key : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1077] open  check : Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheckAuto Ix.Cli.BatchVerifier.ixvmClaimLength vk = true
[1078] open  agree : Ix.Cert.Aggr.V7DirectKey.checkAgreement vk = true
[1079] open  k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1080] open  a : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1081] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) env = Except.ok ()
[1082] open (local)  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1083] open (local)  hi : i < pb.batch.proofs.size
[1084] open  n : ℕ
[1085] open  {p} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[1086] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) p
[1087] open  {pb} : Ix.Cert.Aggr.V7DirectReceipt.Batch
[1088] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble
[1089] open  count : pb.batch.proofs.size = pb.batch.preamble.headers.size
[1090] open  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1091] open  hi : i < pb.batch.proofs.size
[1092] open  {row} : Array Cryptix.CertiFRI.P3.Goldilocks
[1093] open  capacity : 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1094] open  fold : Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row]
[1095] open  size : row.size = 18
[1096] open  pre : Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true
[1097] open  bounds : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble
[1098] open  vk : ByteArray
[1099] open  idx : ℕ
[1100] open  out : X × W → Ix.Claim × ByteArray
[1101] open  Run : Ix.Claim → ByteArray → Prop
[1102] open  [inst] : DecidablePred (Ix.Cert.Aggr.V7DirectReceipt.Forged vk idx out Run)
[1103] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1104] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → k.sys.fri.numQueries + 1 ≤ slots
[1105] open  {U} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[1106] open  hU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (U x u)
[1107] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle U
[1108] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = Except.ok () → ¬Run (out s.1).1 (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp idx (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[1109] open  {ChildVerify} : ByteArray → ByteArray → Prop
[1110] open  hLeafStep : ∀ (b : Address) (Ax : Address → Prop) (leaf : Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf Address), (∀ (x : Address), leaf.S x → sem.Checked b Ax (fun x => False) (fun x => False) x) → (∀ (x y : Address), leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) → (∀ (a : Address), leaf.A a → Valid b Ax a) → ∀ (s : Address), leaf.S s → Valid b Ax s
[1111] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[1112] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1113] open (local)  b : Address
[1114] open (local)  a : members (b, S, Ax)
[1115] open  {mode} : Aggr.ValidatorMode Address
[1116] open  hDis : mode.isBindingDischarged = true
[1117] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1118] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1119] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt
[1120] open (local)  a : Ix.Cert.Aggr.stmtIsUnlinkedV7 rootStmt
[1121] open (local)  vp : Ix.Cert.Aggr.VerifiedChildProofV7 ChildVerify
[1122] open (local)  a : vp ∈ t.childProofs
[1123] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1124] open  hWf : WellFounded fun y x => sem.Dep x y
[1125] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[1126] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1127] open  b : Address
[1128] open  S : Address → Prop
[1129] open  Ax : Address → Prop
[1130] open  a : members (b, S, Ax)
[1131] open  x : Address
[1132] open  a : S x
[1133] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1134] open  {α} : Type
[1135] open  {β} : Type
[1136] open  {accepts} : Ix.DynamicLink.TraceRelation
[1137] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[1138] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1139] open  {encode} : α → β → Array UInt64
[1140] open  {R} : α → β → Prop
[1141] open  {x} : α
[1142] open  {y} : β
[1143] open  hEnc : encode x y = s.expectedMultiStarkClaim
[1144] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[1145] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[1146] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1147] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[1148] open  {b} : Address
[1149] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[1150] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[1151] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[1152] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[1153] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[1154] open  {cfg} : Aiur.Optimized.Depth.Config
[1155] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[1156] open  bits : cfg.bits ≤ 24
[1157] open  {id} : String → Except String ℕ
[1158] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[1159] open  activated : plan.WellFormedActivation
[1160] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[1161] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[1162] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1163] open  ivlsOf : ℕ → List (ℕ × ℕ)
[1164] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[1165] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[1166] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[1167] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1168] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1169] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[1170] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[1171] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[1172] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1173] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[1174] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1175] open  outside : root.channel ∉ cfg.names
[1176] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[1177] open  hrows_len : rows.length ≤ 2 ^ 39
[1178] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[1179] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[1180] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[1181] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[1182] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[1183] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[1184] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[1185] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[1186] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1187] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[1188] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1189] open (local)  a : c ∈ calls
[1190] open (local)  v : Aiur.SourceValue MultiStark.F
[1191] open (local)  a : v ∈ c.args
[1192] open (local)  n : ℕ
[1193] open (local)  a : 21 ≤ n
[1194] open  {γ} : Type
[1195] open  {δ} : Type
[1196] open  {ε} : Type
[1197] open  {κ} : Type
[1198] open  {ι} : Type
[1199] open  {sem} : Aggr.AggrSemantics α β γ δ ε κ ι
[1200] open  {batchClaim} : ℕ → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop
[1201] open  {mode} : Aggr.ValidatorMode δ
[1202] open  {S0} : α → Prop
[1203] open  {A0} : α → Prop
[1204] open  {Ax0} : β → Prop
[1205] open  {S1} : α → Prop
[1206] open  {A1} : α → Prop
[1207] open  {Ax1} : β → Prop
[1208] open  {S2} : α → Prop
[1209] open  {A2} : α → Prop
[1210] open  {Ax2} : β → Prop
[1211] open  {S3} : α → Prop
[1212] open  {A3} : α → Prop
[1213] open  {Ax3} : β → Prop
[1214] open  {Sout} : α → Prop
[1215] open  {Aout} : α → Prop
[1216] open  {AxOut} : β → Prop
[1217] open  hUnl : mode.isLinked = false
[1218] open  d0 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S0 A0 Ax0 (fun x => False) fun x => False)
[1219] open  d1 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S1 A1 Ax1 (fun x => False) fun x => False)
[1220] open  d2 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S2 A2 Ax2 (fun x => False) fun x => False)
[1221] open  d3 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S3 A3 Ax3 (fun x => False) fun x => False)
[1222] open  hFlat : Ix.Cert.Aggr.QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1223] open  hAx4 : Ix.Cert.Aggr.AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut
[1224] open (local)  a : β
[1225] open (local)  x : α
[1226] open (local)  a : A0 x ∨ A1 x ∨ A2 x ∨ A3 x
[1227] open (local)  a : ¬Aout x
[1228] open (local)  a : Aggr.ValidatorMode.bindingCond sem.BindingValid mode
[1229] open  hStruct : Ix.Cert.Aggr.QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1230] open  {elabClaimBytes} : ByteArray
[1231] open  {targetClaimBytes} : ByteArray
[1232] open  {srcBytes} : ByteArray
[1233] open  {importBundle?} : Option Ix.Frontend.VerifyElabV1.ImportBundleV1
[1234] open  {targetConstName?} : Option Ix.Name
[1235] open  {surfaceMatches} : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)
[1236] open  {adviceMap} : List (Ixon.Univ × Ixon.Univ)
[1237] open  {maxMinor?} : Option UInt8
[1238] open  {expectedBinding?} : Option AddressV1
[1239] open  {expectedSpec?} : Option AddressV1
[1240] open  {allowedAxiomSets} : Array AddressV1
[1241] open  {link} : Ix.Frontend.VerifyElabV1.PairedElabLinkV1
[1242] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? expectedBinding? expectedSpec? allowedAxiomSets = Except.ok link
[1243] open (local)  ax : AddressV1
[1244] open (local)  a : ctx.axioms = some ax
[1245] open (local)  rtDig : AddressV1
[1246] open (local)  a : link.elabResult.roleTableDigest? = some rtDig
[1247] open  {expectedSpec} : AddressV1
[1248] open  {expectedBinding} : AddressV1
[1249] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned elabClaimBytes targetClaimBytes srcBytes expectedSpec expectedBinding importBundle? targetConstName? surfaceMatches adviceMap maxMinor? allowedAxiomSets = Except.ok link
[1250] open  {claimBytes} : ByteArray
[1251] open  {res} : Ix.Frontend.VerifyElabV1.VerifiedElabV1
[1252] open  h : Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1 claimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? = Except.ok res
[1253] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk wire env = Except.ok ()
[1254] open  {a} : Ix.Claim
[1255] open  {b} : Ix.Claim
[1256] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx a) env = Except.ok ()
[1257] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx b) env = Except.ok ()
[1258] open  {vk'} : ByteArray
[1259] open  {a} : ByteArray
[1260] open  {x} : ByteArray
[1261] open  {i} : ℕ
[1262] open  {c} : Ix.Claim
[1263] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes i c) env = Except.ok ()
[1264] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a j x) env = Except.ok ()
[1265] open  hLeaf : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) leafEnv = Except.ok ()
[1266] open  hRoot : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx claim.ser) rootEnv = Except.ok ()
[1267] open  {b} : ByteArray
[1268] open  {y} : ByteArray
[1269] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a idx x) env = Except.ok ()
[1270] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes b idx y) env = Except.ok ()
[1271] open  {allowed} : ByteArray
[1272] open  {narrow} : ByteArray
[1273] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) = Except.ok narrow
[1274] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk narrow env = Except.ok hdr
[1275] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) env = Except.ok hdr
[1276] open  {ys} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1277] open  hx : Cryptix.CertiFRI.P3.Wire.decodeClaims x = some xs
[1278] open  hy : Cryptix.CertiFRI.P3.Wire.decodeClaims y = some ys
[1279] open  h1 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 x = Except.ok narrow
[1280] open  h2 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 y = Except.ok narrow
[1281] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1282] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[1283] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[1284] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[1285] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1286] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[1287] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[1288] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1289] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1290] open  key : Cryptix.CertiFRI.P3.Wire.Key
[1291] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[1292] open  hsys : key.toPinnedSystem = some sys
[1293] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[1294] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[1295] open  {proofBytes} : ByteArray
[1296] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[1297] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1298] open (local)  a : hdr ∈ pb.batch.preamble.headers
[1299] open (local)  pos : ℕ
[1300] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[1301] open (local)  a : k ∈ hdr.logDegrees
[1302] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[1303] open (local)  a : p ∈ pb.batch.proofs
[1304] open (local)  a : k ∈ p.logDegrees
[1305] open  {profile} : String
[1306] open  {claims} : ByteArray
[1307] open  {proof} : ByteArray
[1308] open  {fixed} : ByteArray
[1309] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[1310] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[1311] open (local)  {A} : Type
[1312] open (local)  {Att} : Type
[1313] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1314] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1315] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[1316] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[1317] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[1318] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[1319] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[1320] open (local)  compactBytes : ByteArray
[1321] open (local)  W : ℕ
[1322] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[1323] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[1324] open (local)  output : A → ByteArray × ByteArray
[1325] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[1326] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[1327] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[1328] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[1329] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[1330] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1331] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1332] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[1333] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[1334] open  hsys : k.toSystem = some sys
[1335] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[1336] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[1337] open  bs : ByteArray
[1338] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[1339] open (local)  fixed : ByteArray
[1340] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[1341] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[1342] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[1343] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[1344] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[1345] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[1346] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[1347] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[1348] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1349] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1350] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[1351] open (local)  a : k.toSystem = some sys
[1352] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1353] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1354] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[1355] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[1356] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[1357] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[1358] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[1359] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[1360] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[1361] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[1362] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1363] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[1364] open  hbl : key.params.logBlowup = 2
[1365] open  hqn : 128 ≤ key.params.numQueries
[1366] open  hqpow : key.params.queryPowBits = 20
[1367] open (local)  d : Cryptix.CertiFRI.P3.Digest
[1368] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[1369] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[1370] open (local)  output : A → ByteArray × ByteArray × ByteArray
[1371] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true
[1372] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes proofBytes = some pb
[1373] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[1374] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true
[1375] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[1376] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey vkBytes = some k
[1377] open  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[1378] open  {L_total} : ℕ
[1379] open  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[1380] open  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[1381] open  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[1382] open  hch : ch.Ok
[1383] open  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[1384] open  opened : Finset (Fin L_total)
[1385] open  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[1386] open  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[1387] open  hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[1388] open  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[1389] open  hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[1390] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[1391] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[1392] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[1393] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[1394] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[1395] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[1396] open  hsys : key.toSystem = some sys
[1397] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[1398] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1399] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1400] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[1401] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[1402] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[1403] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[1404] open  env : Ix.Environment
[1405] open  roots : List Ix.Name
[1406] open  sub : Ix.Environment
[1407] open  ixe : Ixon.Env
[1408] open  failures : Ix.Cert.Failures
[1409] open  t : Ix.Kernel.RoleTable
[1410] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[1411] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[1412] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[1413] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[1414] open  a : Ix.Cert.NoFailure failures sub
[1415] open  a : Ix.Cert.PublishedRolesBound t ixe
[1416] open  a : Ix.Cert.PublishedAgree ixe
[1417] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[1418] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[1419] open (local)  n : Ix.Name
[1420] open (local)  ci : Ix.ConstantInfo
[1421] open (local)  a : sub.consts.get? n = some ci
[1422] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[1423] open (local)  a : c ∈ envQ.consts
[1424] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1425] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[1426] open (local)  V : Type w
[1427] open (local)  [inst] : Ix.Kernel.SetTheory V
[1428] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[1429] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1430] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[1431] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[1432] open (local)  ρ : Ix.Kernel.BVarIdx → V
[1433] open (local)  a : (n, ci) ∈ sub.consts.toList
[1434] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[1435] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[1436] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[1437] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[1438] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[1439] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[1440] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[1441] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[1442] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[1443] open  {Pub} : Type
[1444] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[1445] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[1446] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[1447] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1448] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1449] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[1450] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[1451] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1452] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[1453] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1454] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1455] open  viaBridge : Bool
[1456] open  t : Ix.Cert.Whir.Hop3Tier
[1457] open  p : Ix.Cert.Whir.Hop4Preset
[1458] open (local)  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[1459] open (local)  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[1460] open (local)  {claim} : Cryptix.CertiFRI.P3.Digest64
[1461] open (local)  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[1462] open (local)  {tape} : Cryptix.CertiWHIR.Hop4Air.FsmTape
[1463] open (local)  {maxSteps} : ℕ
[1464] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t)) innerVk claim tape.dagRegs
[1465] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1466] open (local)  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[1467] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs
[1468] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1469] open  {busCode} : UInt64
[1470] open  {innerClaimsBytes} : ByteArray
[1471] open  {narrowClaimsBytes} : ByteArray
[1472] open  hHop25 : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode innerClaimsBytes = Except.ok narrowClaimsBytes
[1473] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = Except.ok hdr
[1474] open (local)  a : prog.isHop25 = true
[1475] open (local)  c2 : ByteArray
[1476] open (local)  a : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode c2 = Except.ok narrowClaimsBytes
[1477] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody = true
[1478] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs
[1479] open  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[1480] open  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[1481] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[1482] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[1483] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody h4aC? = true
[1484] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs
[1485] open  {s} : Aiur.Generic.Source MultiStark.F
[1486] open  {a} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1487] open  {b} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1488] open  {calls} : Ix.Cert.Whir.FixedHopV7FullSound.Calls
[1489] open  checked : Ix.Cert.Aggr.V7Child.checkFns s Ix.Cert.Whir.FixedHopV7FullSound.Decls.program = true
[1490] open  body : Ix.Cert.Whir.FixedHopV7Claims.checkEq s = true
[1491] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "UInt64::eq" [a, b] h (Aiur.Value.field 1) h' calls
[1492] open  {innerVk} : ByteArray
[1493] open  {d} : ByteArray
[1494] open  {outer} : Array Cryptix.CertiFRI.P3.Goldilocks
[1495] open  prepared : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1496] open  row : Cryptix.CertiFRI.P3.Wire.decodeClaims narrow = some #[outer]
[1497] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [Ix.Cert.Whir.FixedHopV7FullSound.payload outer] [] (Aiur.Value.tuple []) h' calls
[1498] open  observed : Ix.Cert.Whir.FixedHopV7FullSound.recorded calls d = true
[1499] open (local)  v : Ix.Cert.Aggr.V7Child.Val
[1500] open (local)  a : Ix.Cert.Aggr.V7Child.SoleRow h₂ claims v
[1501] open (local)  a : Ix.Cert.Aggr.V7Child.checkRow h₂ (List.map Ix.Cert.MultiStark.baseToFp claim.toList) v = true
[1502] open  {input} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1503] open  {hash} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1504] open  path : Ix.Cert.Whir.FixedHopV7FullSound.RootChecks s input h calls hash
[1505] open (local)  v : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1506] open (local)  xs : List MultiStark.F
[1507] open (local)  a : Ix.Cert.Aggr.V7Child.Row h₂ xs v
[1508] open  {r} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1509] open  {v} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1510] open  single : Ix.Cert.Aggr.V7Child.SoleRow h b v
[1511] open  expected : Ix.Cert.Aggr.V7Child.Row h xs v
[1512] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_claims" [a, b] h r h' calls
[1513] open  expected : Ix.Cert.Aggr.V7Child.Row h xs b
[1514] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_limbs" [a, b] h r h' calls
[1515] open  ok : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1516] open  d : ByteArray
[1517] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "FixedHopV7Full::pack_digest64" [Ix.Cert.Whir.FixedHopV7FullSound.digest64 d] h r h' calls
[1518] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [v] h r h' calls
[1519] open  {H} : Ix.Cert.Whir.SingleDigest.Oracle
[1520] open  ok : Ix.Cert.Whir.SingleDigest.verify H key wire envelope = Except.ok hdr
[1521] open  {fixed} : Bool
[1522] open  {pin} : ByteArray
[1523] open  ok : Ix.Cert.Whir.SingleDigest.verifyAggregate H fixed pin vmKey vmIdx selfKey idx statement env = Except.ok hdr
[1524] open  ok : Ix.Cert.Whir.SingleDigest.verifyFixed H key wire env = Except.ok hdr
[1525] open  H : Ix.Cert.Whir.SingleDigest.Oracle
[1526] open  ids : ByteArray
[1527] open  statement : ByteArray
[1528] open  fixed : Bool
[1529] open  pin : ByteArray
[1530] open  vmKey : ByteArray
[1531] open  vmIdx : ℕ
[1532] open  selfKey : ByteArray
[1533] open  env : ByteArray
[1534] open  key : ByteArray
[1535] open  wire : ByteArray
[1536] open  envelope : ByteArray
[1537] open  {i} : UInt64
[1538] open  {j} : UInt64
[1539] open  {r} : Bool
[1540] open  {s} : Bool
[1541] open  chunk : ByteArray
[1542] open  idx : UInt64
[1543] open  left : Cryptix.CertiBlake2b.Digest64
[1544] open  right : Cryptix.CertiBlake2b.Digest64
[1545] open  r : Bool
[1546] open  s : Bool
[1547] open  isRoot : Bool
[1548] open  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1549] open  msg : ByteArray
[1550] open  {a} : Cryptix.CertiBlake2b.Digest64
[1551] open  {b} : Cryptix.CertiBlake2b.Digest64
[1552] open  {c} : Cryptix.CertiBlake2b.Digest64
[1553] open  {d} : Cryptix.CertiBlake2b.Digest64
[1554] open  l : Cryptix.CertiFRI.P3.Digest64
[1555] open  r : Cryptix.CertiFRI.P3.Digest64
[1556] open  {a} : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1557] open  {b} : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1558] open  c : Ix.Claim
[1559] open  {pb} : Ix.Cert.Whir.V7ClaimLink.Batch
[1560] open  {body} : ByteArray
[1561] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes body = some pb
[1562] open  accepted : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes key wire body = true
[1563] open  {actual} : Array Cryptix.CertiFRI.P3.Goldilocks
[1564] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[actual]
[1565] open  bad : Ix.Cert.Whir.V7ClaimLink.ClaimMismatch (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb) row
[1566] open  single : Ix.Cert.MultiStark.V7PureVerifier.bodyClaims false body = some #[actual]
[1567] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) env = Except.ok hdr
[1568] open  core : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys key (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1569] open  tree : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey false t = true
[1570] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes (t.output.envelope.extract 141 t.output.envelope.size) = some pb
[1571] open  {observed} : ByteArray
[1572] open  {narrowKey} : ByteArray
[1573] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) = Except.ok narrow
[1574] open  ho : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) = Except.ok observed
[1575] open  raw : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes narrowKey observed body = true
[1576] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1577] open  wrong : (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb).size ≠ 1
[1578] open  {hop3Env} : ByteArray
[1579] open  ok : Ix.Cert.Whir.V7Circuit.check prog = true
[1580] open  installed : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1581] open  hrow : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1582] open  accept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1583] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1584] open (local)  w : ℕ
[1585] open (local)  a : w < 8
[1586] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog key claim
[1587] open  t : Cryptix.CertiWHIR.Hop4Air.VmTape
[1588] open  fri : Cryptix.CertiFRI.FriParams
[1589] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem Ix.Cert.Whir.V7Rom.startHandle key claim fri) st
[1590] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t fuel st = some true
[1591] open  accepted : Ix.Cert.Whir.V7Circuit.Scanned prog key claim
[1592] open  input : Ix.Cert.Whir.V7Rom.Started prog key claim
[1593] open  fixed : ∀ (outer : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = #[outer] → ∃ wire body digest, Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes innerVk wire body = true ∧ Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes wire = Except.ok digest ∧ List.map Ix.Cert.MultiStark.baseToFp (List.take 16 (List.drop 1 outer.toList)) = List.ofFn (IxVM.Refinement.packDigest { hash := digest })
[1594] open  {expected} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1595] open  {rows} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1596] open  read : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some expected
[1597] open  eq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 expected
[1598] open  prog : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[1599] open  hprog : Cryptix.CertiWHIR.Exec.TraceExtract.coreProgOk prog
[1600] open  hlen : cfg.romLen = prog.size
[1601] open  hdig : cfg.progRomDigest64 = Cryptix.CertiWHIR.Hop4Air.progRomDigest64 prog
[1602] open  haccept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1603] open  hrom : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.VmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)) cfg.memSize maxSteps tape = some true → ∃ sys vkMeta pb, Cryptix.CertiWHIR.Hop3Air.v7VkAuthDigest64 sys vkMeta = Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64 ∧ Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1604] open  heq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1605] open  ok : Ix.Cert.Whir.V7FirstDraw.check prog = true
[1606] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1607] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog key claim
[1608] open  pc : s.pc = 7263
[1609] open  stack : s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1610] open  tables : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables s.mem sys vkMeta pre
[1611] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta)).inner.pending.data.toList
[1612] open  bound : (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat ≤ Ix.Cert.Whir.V7Rom.startHandle + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size
[1613] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[1614] open  input : Ix.Cert.Whir.V7Rom.Observed prog key claim wire row
[1615] open  ok : Ix.Cert.Whir.V7Pinned.check prog = true
[1616] open  start : Ix.Cert.Whir.V7Rom.Started prog key claim
[1617] open  claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1618] open  ok : Ix.Cert.Whir.V7Rom.check prog = true
[1619] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1620] open (local)  a : prog[i].op = 6
[1621] open (local)  a : prog[i].op = 25
[1622] open (local)  hk : k < Ix.Cert.Whir.V7Rom.startup.length
[1623] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog key claim
[1624] open  startOk : Ix.Cert.Whir.V7Rom.Started prog key claim
[1625] open  {t} : Cryptix.CertiWHIR.Hop4Air.VmTape
[1626] open  {g} : ℕ
[1627] open  {u} : Cryptix.CertiWHIR.Hop4Air.VmState
[1628] open  run : Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize (n + 1) t = some true
[1629] open  hg : g < n + 1
[1630] open  hu : Cryptix.CertiWHIR.Hop4Air.VmState.init.step < u.step
[1631] open  pu : u.pc = 3624
[1632] open  input : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv u.mem sys vkMeta
[1633] open  sp : u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1634] open  counter : u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Ix.Cert.Whir.V7Rom.startHandle)
[1635] open  iv : Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk key
[1636] open  cv : Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claim
[1637] open  ru : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t g u = some true
[1638] open  a : st.pc = 0
[1639] open  a : (fun x => True) st
[1640] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[1641] open  ok : Ix.Cert.Whir.V7System.check prog = true
[1642] open  V : Type w
[1643] open  [inst] : Ix.Kernel.SetTheory V
[1644] open  {source} : Environment
[1645] open  {constants} : List (Name × ConstantInfo)
[1646] open  {workers} : ℕ
[1647] open  {log} : String → IO Unit
[1648] open  {certSource} : IO Environment
[1649] open  {strip} : Ixon.Env → Ixon.Env
[1650] open  {prefetch} : Bool
[1651] open  {onBinders} : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit
[1652] open  {modeCheck} : Ix.CompileM.ModeChecker
[1653] open  {limits} : Ix.Kernel.Admission.Limits
[1654] open  {circuitMeta} : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)
[1655] open  {allowedAliases} : Option (List (Ix.Name × Ix.Name))
[1656] open  {rw} : ST.Internal.Void IO.RealWorld
[1657] open  {rw'} : ST.Internal.Void IO.RealWorld
[1658] open  {out} : Ix.CompileM.CertifiedOut
[1659] open  {artifact} : Ixon.Env
[1660] open  {bytes} : ByteArray
[1661] open  hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource strip true prefetch Ix.CompileM.BinderDataMode.inline onBinders modeCheck limits circuitMeta allowedAliases rw = EST.Out.ok (Except.ok (out, Ix.CompileM.Finalization.done artifact bytes)) rw'
[1662] open (local)  allowed : List (Ix.Name × Ix.Name)
[1663] open (local)  a : allowedAliases = some allowed
[1664] open (local)  n₁ : Ix.Name
[1665] open (local)  n₂ : Ix.Name
[1666] open (local)  a : Ix.Cert.AliasFiberCollapsed preStrip sub n₁ n₂
[1667] open (local)  p : Ix.Name × Ix.Name
[1668] open (local)  a : p ∈ allowed
[1669] open (local)  a : Ix.Cert.readingAt preStrip t cx c = some e
[1670] open (local)  a : Ix.Cert.readingAt preStrip t✝ cx c = some t
[1671] open (local)  a : Ix.Cert.quotientKey preStrip t n ≠ Ix.Kernel.sorryAxName
[1672] open (local)  a : (Ix.Cert.quotientKey preStrip t n).isCompilerTrust = false
[1673] open (local)  a : Address
[1674] open (local)  a : a ∈ order
[1675] open (local)  b : ByteArray
[1676] open (local)  a : (a, b) ∈ Ix.Cert.blobsOf out.env order
[1677] open (local)  a : Ix.Cert.readingAt out.env t cx c = some e
[1678] open (local)  a : Ix.Cert.readingAt out.env t✝ cx c = some t
[1679] open (local)  a : Ix.Cert.quotientKey out.env t n ≠ Ix.Kernel.sorryAxName
[1680] open (local)  a : (Ix.Cert.quotientKey out.env t n).isCompilerTrust = false
[1681] open (local)  members : List (Ix.Name × Ix.ConstantInfo)
[1682] open (local)  p : Ix.Name × Ix.ConstantInfo
[1683] open (local)  a : p ∈ members
[1684] open (local)  a : p ∈ sub.consts.toList
[1685] open (local)  a : Ix.Cert.quotientKey preStrip t p.1 ≠ Ix.Kernel.sorryAxName
[1686] open (local)  a : (Ix.Cert.quotientKey preStrip t p.1).isCompilerTrust = false
[1687] open (local)  a : out.annotated = true
[1688] open  V : Type u
[1689] open  {statement} : Ix.HostAdmission.Statement
[1690] open  checked : Ix.HostAdmission.Checked statement artifact limits
[1691] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1692] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[1693] open (local)  T : V
[1694] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[1695] open  checker : Address
[1696] open  expected : Address
[1697] open  raw : ByteArray
[1698] open  artifact : Ixon.Env
[1699] open  limits : Ix.Kernel.Admission.Limits
[1700] open  statement : Ix.HostAdmission.Statement
[1701] open  h : Ix.HostAdmission.V2.verifyAddressed checker expected raw artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1702] open (local)  entry : Address × ByteArray
[1703] open (local)  a : entry ∈ checked.run.prepared.records
[1704] open (local)  a : entry ∈ checked.run.prepared.blobs
[1705] open (local)  r : Ix.Kernel.Role
[1706] open (local)  a : r ∈ Ix.Kernel.Role.trustAnchorsPinned
[1707] open (local)  a : r ∈ Ix.Kernel.preludeShape.flatten
[1708] open  address : Address
[1709] open  bytes : ByteArray
[1710] open  settings : Ix.Kernel.Host.Resolved
[1711] open  allowCustom : Bool
[1712] open  checker? : Option Address
[1713] open  h : (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0
[1714] open  {checked} : Ix.HostAdmission.Checked statement artifact limits
[1715] open  h : Ix.HostAdmission.certify artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1716] open  V : Type v
[1717] open  {pins} : Ix.Kernel.Admission.RolePins
[1718] open  {hash} : ByteArray → Address
[1719] open  {binding} : Ix.Kernel.Admission.Binding
[1720] open  {records} : Ix.Kernel.Admission.Records
[1721] open  {blobs} : Ix.Kernel.Ingress.Blobs
[1722] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[1723] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[1724] open  h : Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env
[1725] open (local)  a : ci ∈ env.consts
[1726] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[1727] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[1728] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[1729] open  {md} : Ix.Kernel.Mode
[1730] open  ev : Ix.Kernel.Evidences md
[1731] open  ds : Array (Ix.Kernel.Declaration md)
[1732] open  env : Ix.Kernel.Env md
[1733] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[1734] open  cfg : Ix.Kernel.Cached.FoldConfig
[1735] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[1736] open  {cfg} : IxCC.Recheck.Config
[1737] open  {c} : IxCC.Recheck.Cert
[1738] open  {f} : IxCC.Recheck.FrontFir
[1739] open  {g} : IxCC.Fir.FunId
[1740] open  {view} : IxCC.Correct.View
[1741] open  {target} : IxCC.Ixon.Address
[1742] open  {rootC} : IxCC.Src.CId
[1743] open  {abi} : IxCC.Correct.Abi
[1744] open  {shapes} : IxCC.SrcShape.Cert
[1745] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[1746] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[1747] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[1748] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[1749] open  {prepared} : Aiur.Modules.Prepared modProg
[1750] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[1751] open  {ns} : List ℕ
[1752] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[1753] open  {env} : IxCC.Ixon.V3.Env
[1754] open  {inp} : IxCC.Recheck.Input
[1755] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[1756] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[1757] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[1758] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[1759] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[1760] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[1761] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[1762] open  hlen : ns.length = abi.arity
[1763] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[1764] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[1765] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[1766] open  {profileRows} : Std.HashMap String ℕ
[1767] open  {equations} : Json
[1768] open  {roots} : List String
[1769] open  {noInlineAddrs} : List IxCC.Ixon.Address
[1770] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[1771] open  {fr} : IxCC.AiurBackend.Driver.Front
[1772] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[1773] open  {env?} : Option IxCC.Ixon.V3.Env
[1774] open  {rootIdx} : ℕ
[1775] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[1776] open  {fuelErase} : Bool
[1777] open  {deadFieldErase} : Bool
[1778] open  {partialEvalTargeted} : Bool
[1779] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[1780] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1781] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1782] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[1783] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[1784] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[1785] open  {manifestRoot} : IxCC.Src.CId
[1786] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[1787] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[1788] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[1789] open  {compCfg} : Aiur.Optimized.Config
[1790] open  {perChipDegreeBudget} : Bool
[1791] open  {logBlowup} : ℕ
[1792] open  {extDegree} : ℕ
[1793] open  {isZk} : Bool
[1794] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[1795] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1706
[1796] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[1797] open  {finalGroups} : List (String × List String)
[1798] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[1799] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[1800] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[1801] open  {trace} : ByteArray
[1802] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[1803] open  {bindings} : List (IxCC.Fir.FunId × String)
[1804] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[1805] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[1806] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[1807] open  valid : rom.Valid
[1808] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29279994647674880
[1809] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[1810] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[1811] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[1812] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[1813] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[1814] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[1815] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[1816] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[1817] open  {d8} : IxCC.AiurBackend.BoundHookBelow.GF
[1818] open  {d9} : IxCC.AiurBackend.BoundHookBelow.GF
[1819] open  {d10} : IxCC.AiurBackend.BoundHookBelow.GF
[1820] open  {d11} : IxCC.AiurBackend.BoundHookBelow.GF
[1821] open  {d12} : IxCC.AiurBackend.BoundHookBelow.GF
[1822] open  {d13} : IxCC.AiurBackend.BoundHookBelow.GF
[1823] open  {d14} : IxCC.AiurBackend.BoundHookBelow.GF
[1824] open  {d15} : IxCC.AiurBackend.BoundHookBelow.GF
[1825] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[1826] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[1827] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[1828] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[1829] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1830] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1831] open  {refClaim} : ByteArray
[1832] open  {refRoleBytes} : ByteArray
[1833] open  {refConstBytes} : ByteArray
[1834] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[1835] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[1836] open  hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
[1837] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1838] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[1839] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[1840] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[1841] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[1842] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[1843] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1844] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1845] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[1846] open  {K} : Type
[1847] open  [inst] : Field K
[1848] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[1849] open  β : K
[1850] open  γ : K
[1851] open  {P0} : IxCC.Fir.Program
[1852] open  {P1} : IxCC.Fir.Program
[1853] open  {P2} : IxCC.Fir.Program
[1854] open  {P3} : IxCC.Fir.Program
[1855] open  {P4} : IxCC.Fir.Program
[1856] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[1857] open  {minFuel} : ℕ
[1858] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[1859] open  {origOf} : Array IxCC.Fir.FunId
[1860] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[1861] open  {cert} : IxCC.Fir.Shape.ShapeCert
[1862] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1863] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[1864] open  prepared : Aiur.Modules.Prepared moduleProg
[1865] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[1866] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[1867] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[1868] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[1869] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[1870] open  {external} : String
[1871] open  {entryNm} : String
[1872] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[1873] open  selected : prepared.find? external = some entry
[1874] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[1875] open  {root} : IxCC.Fir.FunId
[1876] open  {fd} : IxCC.Fir.Fun
[1877] open  hfun : P4.fun? root = some fd
[1878] open  hsz : root < P4.size
[1879] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[1880] open  hexp0 : root ∈ P0.exports
[1881] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1882] open  hdesc : desc.matches P4 cert root = true
[1883] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[1884] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[1885] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[1886] open  {recheckCfg} : IxCC.Recheck.Config
[1887] open  {Psrc} : IxCC.Src.Program
[1888] open  {recheckCert} : IxCC.Recheck.Cert
[1889] open  {front} : IxCC.Recheck.FrontFir
[1890] open  {rootAddr} : IxCC.Ixon.Address
[1891] open  {srcRoot} : IxCC.Src.CId
[1892] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[1893] open  hP0 : front.fir = P0
[1894] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[1895] open  hexpFront : front.fir.exports[rootIdx]? = some root
[1896] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[1897] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[1898] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1899] open  outside : rootMsg.channel ∉ cfg.names
[1900] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1901] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1902] open  callableId : String → ℕ
[1903] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[1904] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[1905] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[1906] open  romWidths : List ℕ
[1907] open  hndRom : romWidths.Nodup
[1908] open  logBlowup : ℕ
[1909] open  extDegree : ℕ
[1910] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[1911] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[1912] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[1913] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[1914] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[1915] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[1916] open  acc : ℕ → ℕ → ℕ → K
[1917] open  accInitial : ℕ → K
[1918] open  accFinal : ℕ → K
[1919] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[1920] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[1921] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[1922] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[1923] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[1924] open  {bindSlope} : ℕ
[1925] open  {bindSlack} : ℕ
[1926] open  {ptrSlope} : ℕ
[1927] open  {ptrSlack} : ℕ
[1928] open  {romDepth} : ℕ
[1929] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[1930] open  hRowCap : rowCap ≤ 2 ^ 39
[1931] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[1932] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[1933] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[1934] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[1935] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[1936] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[1937] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[1938] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[1939] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[1940] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[1941] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[1942] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[1943] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[1944] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1945] open (local)  a : a ∈ rom.entries
[1946] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1947] open (local)  a : b ∈ rom.entries
[1948] open (local)  a : a.1 = b.1
[1949] open (local)  a : a.2.length = b.2.length
[1950] open  {pB} : IxCCAiur.IxVM.VerifyParams
[1951] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[1952] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[1953] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[1954] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[1955] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[1956] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[1957] open  preB : Bool
[1958] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[1959] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[1960] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[1961] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[1962] open  {F} : Type
[1963] open  [inst] : Field F
[1964] open  [inst] : DecidableEq F
[1965] open  {encoder} : IxCC.Fir.FunId
[1966] open  {P} : IxCC.Fir.Program
[1967] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1968] open  {s} : Aiur.Generic.Source F
[1969] open  {skip} : List String
[1970] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[1971] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[1972] open  {ids} : List IxCC.Fir.FunId
[1973] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[1974] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1975] open  {closed} : List String
[1976] open  {extSet} : List String
[1977] open  {sub} : List String
[1978] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[1979] open  {slope} : ℕ
[1980] open  {slack} : ℕ
[1981] open  {cap} : ℕ
[1982] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[1983] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[1984] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[1985] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[1986] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[1987] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[1988] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[1989] open  hs : 63 ≤ slope
[1990] open  ht : 139 ≤ slack
[1991] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[1992] open  g : IxCC.Fir.FunId
[1993] open  a : g ∈ ids
[1994] open  fd : IxCC.Fir.Fun
[1995] open  a : P.fun? g = some fd
[1996] open  a : g < P.size
[1997] open  a : n < cap
[1998] open  vs : List IxCC.Fir.Val
[1999] open  ws : List (Aiur.SourceValue F)
[2000] open  h : Aiur.Heap F
[2001] open  r : Aiur.SourceValue F
[2002] open  h' : Aiur.Heap F
[2003] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[2004] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[2005] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[2006] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[2007] open  {front} : Option IxCC.AiurBackend.Driver.Front
[2008] open  {fold} : Bool
[2009] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[2010] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[2011] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[2012] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[2013] open  a : l.loweredRaw? = some lp
[2014] open  a : l.loweredPreFuse? = some run
[2015] open  a : l.paramsDesc? = some desc
[2016] open  a : l.bigNatPlan.isEmpty = false
[2017] open (local)  f : IxCC.Fir.FunId
[2018] open (local)  a : f ∉ l.boundFunIds
[2019] open (local)  vs : List IxCC.Fir.Val
[2020] open (local)  a : f ∈ l.boundFunIds
[2021] open (local)  fd : IxCC.Fir.Fun
[2022] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[2023] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[2024] open (local)  d' : ℕ
[2025] open (local)  a : d' < cap
[2026] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[2027] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[2028] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[2029] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[2030] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[2031] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[2032] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2033] open (local)  a : guard.allowed f vs
[2034] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[2035] open  f : IxCC.Fir.FunId
[2036] open  a : f ∈ ids
[2037] open  a : P.fun? f = some fd
[2038] open  a : f < P.size
[2039] open  d' : ℕ
[2040] open  a : d' < cap
[2041] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[2042] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[2043] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2044] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[2045] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[2046] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[2047] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[2048] open (local)  a : l.loweredRaw? = some lp
[2049] open (local)  a : l.loweredPreFuse? = some run
[2050] open (local)  a : l.paramsDesc? = some desc
[2051] open (local)  a : l.bigNatPlan.isEmpty = false
[2052] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[2053] open (local)  a : sp ∈ w.2.2.2.2.2
[2054] open (local)  g : IxCC.Fir.FunId
[2055] open (local)  a : g ∈ l.boundFunIds
[2056] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[2057] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[2058] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[2059] open  a : f ∈ l.boundFunIds
[2060] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[2061] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[2062] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[2063] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[2064] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[2065] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[2066] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[2067] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[2068] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2069] open  {w} : Aiur.Generic.SourceSemantics.World F
[2070] open  {vs} : List IxCC.Fir.Val
[2071] open  {ws} : List (Aiur.SourceValue F)
[2072] open  {h} : Aiur.Heap F
[2073] open  {h'} : Aiur.Heap F
[2074] open  {r} : Aiur.SourceValue F
[2075] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[2076] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[2077] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[2078] open  hf : P.fun? g = some fd
[2079] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[2080] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[2081] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[2082] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2083] open  V₀ : Type w
[2084] open  [inst] : Ix.Kernel.SetTheory V₀
[2085] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[2086] open  {exe} : ByteArray
[2087] open  {bin} : ByteArray
[2088] open  {thm} : ByteArray
[2089] open  {eqs} : Option ByteArray
[2090] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[2091] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[2092] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[2093] open (local)  args : List (List ℕ)
[2094] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[2095] open (local)  s₀ : IxCC.X86.ByteEval.State
[2096] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[2097] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[2098] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[2099] open (local)  e : IxCC.X86.Exe.Process.Sys
[2100] open (local)  a : e ∈ σ
[2101] open (local)  s : IxCC.X86.ByteEval.State
[2102] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[2103] open (local)  a : IxCC.X86.Word
[2104] open (local)  a : ¬IxCC.Correct.Writable exe a
[2105] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[2106] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[2107] open (local)  fd : IxCC.X86.Word
[2108] open (local)  b : List UInt8
[2109] open (local)  r : IxCC.X86.Word
[2110] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[2111] open (local)  N : Ix.Kernel.Model V out.t.kenv
[2112] open  {externTable} : IxCC.X86.ExternTable
[2113] open  {extractAddrNames} : IxCC.Ixon.V3.Env → Std.HashMap IxCC.Ixon.Address (List String)
[2114] open  {extEnv?} : Option ByteArray
[2115] open  {extEq?} : Option ByteArray
[2116] open  {ll} : IxCC.Rt.Rc.Array.ListLayout
[2117] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedV4
[2118] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames exe extEnv? extEq? limits ll = Except.ok vg
[2119] open (local)  a : extEnv? = some b
[2120] open (local)  V : Type u
[2121] open (local)  a : 64 ≤ i
[2122] open (local)  a : i < ce.checked.bytes.size
[2123] open (local)  a : IxCC.Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore
[2124] open (local)  M : Ix.Kernel.Model V (IxCC.Correct.EnvReading.ofAccepted acc).kenv
[2125] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = Except.ok vg
[2126] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGrounded
[2127] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = Except.ok vg
[2128] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
[2129] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = Except.ok vg
[2130] open (local)  M : Ix.Kernel.Model V r.kenv
[2131] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
[2132] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = Except.ok vg
[2133] open  {front} : IxCC.AiurBackend.Driver.Front
[2134] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[2135] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[2136] open  {groups} : List (String × List String)
[2137] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[2138] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2139] open  {entryIdx} : ℕ
[2140] open  {packageBytes} : ByteArray
[2141] open  {sourceBytes} : ByteArray
[2142] open  {pinnedPkgDigest} : ByteArray
[2143] open  {pinnedVkDigest} : ByteArray
[2144] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[2145] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[2146] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[2147] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[2148] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[2149] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2150] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[2151] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2152] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[2153] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[2154] open (local)  out : A → ByteArray × ByteArray × ByteArray
[2155] open (local)  a : work ≤ 2 ^ 60
[2156] open (local)  a : work ≤ 2 ^ 80
[2157] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2158] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[2159] open  {frontF} : IxCC.AiurBackend.Driver.Front
[2160] open  {idxF} : ℕ
[2161] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[2162] open  {ptrSlopeF} : ℕ
[2163] open  {ptrSlackF} : ℕ
[2164] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[2165] open  {groupsF} : List (String × List String)
[2166] open  {idF} : String → Except String ℕ
[2167] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[2168] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2169] open  {entryIdxF} : ℕ
[2170] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[2171] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2172] open  {packageBytesF} : ByteArray
[2173] open  {vkBytesF} : ByteArray
[2174] open  {sourceBytesF} : ByteArray
[2175] open  {pinnedPkgDigestF} : ByteArray
[2176] open  {pinnedVkDigestF} : ByteArray
[2177] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[2178] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[2179] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[2180] open  hsysF : keyF.toPinnedSystem = some sysF
[2181] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[2182] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[2183] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[2184] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[2185] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[2186] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[2187] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[2188] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2189] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2190] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[2191] open  hblF : keyF.params.logBlowup = 2
[2192] open  hqnF : 128 ≤ keyF.params.numQueries
[2193] open  hqpowF : keyF.params.queryPowBits = 20
[2194] open  {frontV} : IxCC.AiurBackend.Driver.Front
[2195] open  {idxV} : ℕ
[2196] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[2197] open  {ptrSlopeV} : ℕ
[2198] open  {ptrSlackV} : ℕ
[2199] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[2200] open  {groupsV} : List (String × List String)
[2201] open  {idV} : String → Except String ℕ
[2202] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[2203] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2204] open  {entryIdxV} : ℕ
[2205] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[2206] open  {packageBytesV} : ByteArray
[2207] open  {vkBytesV} : ByteArray
[2208] open  {sourceBytesV} : ByteArray
[2209] open  {pinnedPkgDigestV} : ByteArray
[2210] open  {pinnedVkDigestV} : ByteArray
[2211] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[2212] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[2213] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[2214] open  hsysV : keyV.toPinnedSystem = some sysV
[2215] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[2216] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[2217] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[2218] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[2219] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[2220] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[2221] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2222] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[2223] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2224] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[2225] open  hblV : keyV.params.logBlowup = 2
[2226] open  hqnV : 128 ≤ keyV.params.numQueries
[2227] open  hqpowV : keyV.params.queryPowBits = 20
[2228] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2229] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[2230] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[2231] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[2232] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[2233] open (local)  a : work2 ≤ 2 ^ 60
[2234] open (local)  a : work2 ≤ 2 ^ 80
[2235] open  {rowCapF} : ℕ
[2236] open  {rowCapV} : ℕ
[2237] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2238] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[2239] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2240] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[2241] open  {fuelEraseMin} : ℕ
[2242] open  {constFold} : Bool
[2243] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[2244] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[2245] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2246] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[2247] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[2248] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[2249] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[2250] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[2251] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[2252] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2253] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[2254] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1706
[2255] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[2256] open  hFuel : fuelEraseMin = 4611686018427387903
[2257] open  hFold : constFold = true
[2258] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[2259] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[2260] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[2261] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[2262] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[2263] open  {u32D} : ℕ
[2264] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[2265] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[2266] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[2267] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[2268] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[2269] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[2270] open  {vcert} : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2271] open  {callableId} : String → ℕ
[2272] open  h : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[2273] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId idx = true
[2274] open  limit : cap ≤ 2 ^ 39
[2275] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2276] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2277] open (local)  a : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2278] open (local)  a : a ∈ (vcert.base.compiled.traceROM rom).entries
[2279] open (local)  b : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2280] open (local)  a : b ∈ (vcert.base.compiled.traceROM rom).entries
[2281] open (local)  a : a.2.type = b.2.type
[2282] open  {row} : List Ix.Cert.MultiStark.Fp
[2283] open  verified : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2284] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑k.vmIdx = true
[2285] open  vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2286] open  {args} : List Ix.Cert.MultiStark.Fp
[2287] open  {vrows} : List (Aiur.Optimized.Vectorize.VecPlanRow Ix.Cert.MultiStark.Fp)
[2288] open  romBound : rom.entries.length ≤ cap
[2289] open  signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2290] open  rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root = Aiur.Circuit.Erasure.message vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2291] open  outside : root.channel ∉ vcert.base.cfg.names
[2292] open  rowBound : vcert.vplan.weightedRowCount vrows ≤ cap
[2293] open  capBound : cap ≤ 2 ^ 39
[2294] open  checked : vcert.vplan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root vrows = Except.ok ()
[2295] open  arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field args))
[2296] open  decoded : Aiur.WireValue.decode vcert.base.specialized.program.enums output = some (Aiur.Value.tuple Ix.Cert.MultiStark.Fp [])
[2297] open  names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup
[2298] open  widths : List ℕ
[2299] open  nodup : widths.Nodup
[2300] open  layout : Aiur.MultiStarkSpec.RomLayout
[2301] open  isZk : Bool
[2302] open  numQueries : ℕ
[2303] open  intervals : ℕ → List (ℕ × ℕ)
[2304] open  disjoint : ∀ w ∈ widths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (intervals w)
[2305] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace Ix.Cert.MultiStark.Fp)
[2306] open  satisfied : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries Aiur.MultiStarkSpec.LookupGroupPolicy.friAware root (Aiur.MultiStarkBridge.memsegPreambleLedger widths intervals) traces
[2307] open  rowBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ cap
[2308] open  romBound : (Aiur.MultiStarkBridge.extractWidthROM widths layout (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ cap
[2309] open  budget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries) traces < Aiur.Library.U32.Goldilocks.modulus
[2310] open  romCount : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w layout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) widths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
[2311] open  widthBound : ∀ w ∈ widths, w < Aiur.Library.U32.Goldilocks.modulus
[2312] open  memBound : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[2313] open  shaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system) (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true
[2314] open  initial : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) root = Except.ok ()
[2315] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf source entry id
[2316] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert
[2317] open  {rows} : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[2318] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2319] open  rowBound : rows.length ≤ cap
[2320] open  cells : Aiur.HeapInROM (cert.compiled.traceROM rom) heap
[2321] open  trace : (cert.compiled.traceROM rom).Valid
[2322] open  vm : Aiur.Generic.OpenSource.EvalFnBounded source.world (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) entry (List.map Aiur.Value.field (List.ofFn (IxVM.Refinement.packDigest (Address.b2m16 claim.ser)))) [] (Aiur.Value.tuple []) heap
[2323] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[2324] open (local)  a : kv ∈ p.consts
[2325] open (local)  a : kv ∈ p.blobs
[2326] open (local)  a : kv ∈ p.roles
[2327] open (local)  a : kv ∈ p.trees
[2328] open (local)  a : kv ∈ p.advice
[2329] open (local)  z : Bool
[2330] open (local)  key : ByteArray
[2331] open (local)  allowed : ByteArray
[2332] open (local)  other : ByteArray
[2333] open (local)  idx : Ix.Cert.Aggr.V7Child.EntryIndex
[2334] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope z key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) rootEnv = Except.ok ()
[2335] open  ok : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2336] open (local)  old : Ix.Cert.IxVMBridge.Digest8
[2337] open  execution : IxCCAiur.IxVM.V7VerifiedLeaf.Applied cap cert env
[2338] open  {idx} : Ix.Cert.Aggr.V7Child.EntryIndex
[2339] open  {d} : Ix.Cert.IxVMBridge.Digest16
[2340] open  h : Ix.Cert.IxVMBridge.ClaimsFor (↑idx) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[2341] open  {h} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2342] open  {h'} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2343] open  wrap : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[2344] open  a : Address
[2345] open  size : a.hash.size = 64
[2346] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[2347] open  compiled : Aiur.Optimized.GenericArtifact specialized
[2348] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[2349] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[2350] open  a : cfg.bits ≤ 24
[2351] open  a : plan.WellFormedActivation
[2352] open  {rom} : Aiur.WidthROM IxVM_A.F
[2353] open  a : rom.Valid
[2354] open  a : rom.entries.length ≤ 2 ^ 39
[2355] open  d : IxVM.Refinement.Digest
[2356] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[2357] open  {output} : Aiur.WireValue IxVM_A.F
[2358] open  {result} : Aiur.Value IxVM_A.F
[2359] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2360] open  {root} : Aiur.Circuit.Message IxVM_A.F
[2361] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2362] open  a : root.channel ∉ cfg.names
[2363] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[2364] open  a : rows.length ≤ 2 ^ 39
[2365] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[2366] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[2367] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[2368] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[2369] open (local)  v : Aiur.SourceValue IxVM_A.F
[2370] open  {G} : CompressWrapPureG.ByteOracleFn
[2371] open  {idxA} : ℕ
[2372] open  {k} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest
[2373] open  {kb} : ByteArray
[2374] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2375] open  {ad} : StarkWire.Digest32Words
[2376] open  {od} : StarkWire.Digest32Words
[2377] open  {r} : Aiur.SourceValue MultiStark.F
[2378] open  {t} : Aiur.Heap MultiStark.F
[2379] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2380] open  {log} : List Oracle.ObsFnGBridge.V6Entry
[2381] open  hShapes : Refine.Aggr.FixedParent.check s = true
[2382] open  hChecks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2383] open  hPolFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true
[2384] open  hChFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true
[2385] open  hShardFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true
[2386] open  hValid : WireBridge.FixedChild.checkKey kb = true
[2387] open  hTable : WireBridge.FixedChild.tableFor kb = some tbl
[2388] open  hKlen : kb.size < 2 ^ 40
[2389] open  hkbV : kb = Oracle.RelativizedAggrCore.setupVkV kV k
[2390] open  hAuth : Refine.Aggr.WordsCanon ad
[2391] open  hOut : Refine.Aggr.WordsCanon od
[2392] open  hOb : Oracle.ObsFnGBridge.ObsFnV6 s.world G "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] r t cs log
[2393] open  hBound : Refine.FieldArgsBounded cs Refine.callBound
[2394] open  hSamp : RefineG.Transcript.SampleBoundG G 64 cs
[2395] open  checks : Oracle.FixedExecDischarge.FrameChecks s G kb ad od r t cs log kA kV idxA k
[2396] open (local)  sl : Bool × StarkWire.Digest32Words
[2397] open (local)  a : sl ∈ slots
[2398] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[2399] open (local)  a : c ∈ children
[2400] open  {children} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[2401] open  {calls} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2402] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2403] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2404] open  h : Oracle.RelativizedAggr.FixedParentObservedG kA kV idxA children calls k l n
[2405] open (local)  site : Oracle.RelativizedAggr.ChildSite
[2406] open (local)  a : site ∈ sites
[2407] open (local)  a : c ∈ recovered
[2408] open (local)  a : c ∈ children k l n
[2409] open (local)  x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput
[2410] open (local)  y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x
[2411] open (local)  a : List.dlookup x (calls k l n c) = some y
[2412] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog log) = some y
[2413] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[2414] open  a : c ∈ children k l n
[2415] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog childTr) = some y
[2416] open  {blob} : List UInt8
[2417] open  {shape} : ℕ
[2418] open  {slots} : List (Bool × StarkWire.Digest32Words)
[2419] open  {nodes} : List Ix.Cert.Aggr.Recursion.ByteNode
[2420] open  frame : Oracle.FixedExecDischarge.Frame s G kb ad od r t cs log blob shape slots
[2421] open  reads : List.Forall₂ (Oracle.FixedExecDischarge.SlotRead G kb (Refine.Aggr.FixedAllowed.params blob) ad log) slots nodes
[2422] open (local)  a : shape = 0 ∨ shape = 1 ∨ shape = 12
[2423] open (local)  a : 2 ≤ shape
[2424] open (local)  a : shape ≤ 9
[2425] open (local)  a : nodes = []
[2426] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[2427] open (local)  c : StarkWire.U64List
[2428] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2429] open (local)  a : StarkWire.u64ListLen c ≤ 18
[2430] open  {C} : StarkWire.SysCircuitList
[2431] open  {I} : StarkWire.OptIdxList
[2432] open  {A} : StarkWire.NatList
[2433] open  {av} : Aiur.SourceValue MultiStark.F
[2434] open  {idv} : Aiur.SourceValue MultiStark.F
[2435] open  {prv} : Aiur.SourceValue MultiStark.F
[2436] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[2437] open  ha : Refine.RepNatList h A av
[2438] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[2439] open  {vi} : Aiur.SourceValue MultiStark.F
[2440] open  {ai} : Aiur.SourceValue MultiStark.F
[2441] open  {aidx} : Aiur.SourceValue MultiStark.F
[2442] open  {vb} : Aiur.SourceValue MultiStark.F
[2443] open  {dh} : Aiur.SourceValue MultiStark.F
[2444] open  {vpd} : Aiur.SourceValue MultiStark.F
[2445] open  {addr1} : Aiur.SourceValue MultiStark.F
[2446] open  {as1} : Aiur.SourceValue MultiStark.F
[2447] open  {w1} : Aiur.SourceValue MultiStark.F
[2448] open  {as2} : Aiur.SourceValue MultiStark.F
[2449] open  {addr2} : Aiur.SourceValue MultiStark.F
[2450] open  {as3} : Aiur.SourceValue MultiStark.F
[2451] open  {w2} : Aiur.SourceValue MultiStark.F
[2452] open  {astop} : Aiur.SourceValue MultiStark.F
[2453] open  {mV} : Aiur.Heap MultiStark.F
[2454] open  {mA} : Aiur.Heap MultiStark.F
[2455] open  {m1} : Aiur.Heap MultiStark.F
[2456] open  {mh} : Aiur.Heap MultiStark.F
[2457] open  {mpd} : Aiur.Heap MultiStark.F
[2458] open  {m2} : Aiur.Heap MultiStark.F
[2459] open  {m3} : Aiur.Heap MultiStark.F
[2460] open  {m4} : Aiur.Heap MultiStark.F
[2461] open  {m5} : Aiur.Heap MultiStark.F
[2462] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2463] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2464] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2465] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2466] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2467] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2468] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2469] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2470] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2471] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[2472] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[2473] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[2474] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[2475] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[2476] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[2477] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[2478] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[2479] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[2480] open  {B} : StarkWire.BatchProof
[2481] open  {bv} : Aiur.SourceValue MultiStark.F
[2482] open  {found} : Aiur.SourceValue MultiStark.F
[2483] open  checked : Refine.Aggr.FixedBatch.check s = true
[2484] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[2485] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[2486] open  rep : Refine.RepBatch h B bv
[2487] open  ok : Refine.ProofDes.BatchProofOk 1 B
[2488] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[2489] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[2490] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[2491] open  {cb} : ByteArray
[2492] open  key : WireBridge.FixedChild.checkKey kb = true
[2493] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2494] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[2495] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[2496] open  {pb} : ByteArray
[2497] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[2498] open  {dv} : Aiur.SourceValue MultiStark.F
[2499] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[2500] open (local)  name : String
[2501] open (local)  a : name ∈ Refine.retainedNames
[2502] open (local)  X : StarkWire.U64ListList
[2503] open (local)  a : Refine.RepU64ListList t X found
[2504] open  {d} : Refine.Aggr.B2M16.Addr64
[2505] open  {key} : Aiur.SourceValue MultiStark.F
[2506] open  {da} : Aiur.SourceValue MultiStark.F
[2507] open  {ad} : Aiur.SourceValue MultiStark.F
[2508] open  {out} : Aiur.SourceValue MultiStark.F
[2509] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[2510] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[2511] open  index : Refine.Canon idx
[2512] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[2513] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[2514] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[2515] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2516] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[2517] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[2518] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[2519] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[2520] open (local)  a : kb.size < 2 ^ 40
[2521] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[2522] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[2523] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[2524] open  klen : kb.size < 2 ^ 40
[2525] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[2526] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[2527] open  {spec} : Aiur.SourceValue MultiStark.F
[2528] open  {binding} : Aiur.SourceValue MultiStark.F
[2529] open  {cert} : Aiur.SourceValue MultiStark.F
[2530] open  ok : Refine.Aggr.FixedBinding.check s = true
[2531] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[2532] open  {od} : Aiur.SourceValue MultiStark.F
[2533] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[2534] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[2535] open  {kind} : Aiur.SourceValue MultiStark.F
[2536] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[2537] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[2538] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[2539] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[2540] open  valid : WireBridge.FixedChild.checkKey kb = true
[2541] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[2542] open  {hv} : Aiur.SourceValue MultiStark.F
[2543] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[2544] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[2545] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2546] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[2547] open  hh : Refine.RepShardHeaderList h B.headers hv
[2548] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[2549] open  ok : Refine.Aggr.FixedChallenge.check s = true
[2550] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[2551] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[2552] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[2553] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[2554] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[2555] open  {mv} : Aiur.SourceValue MultiStark.F
[2556] open  {nv} : Aiur.SourceValue MultiStark.F
[2557] open  {z} : Aiur.SourceValue MultiStark.F
[2558] open  {l} : Aiur.SourceValue MultiStark.F
[2559] open  {f} : Aiur.SourceValue MultiStark.F
[2560] open  {input} : Aiur.SourceValue MultiStark.F
[2561] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2562] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[2563] open  sample : Refine.Lenient.SampleBound 64 calls
[2564] open  hm : Refine.RepBatchMessageList h B.messages mv
[2565] open  hn : Refine.RepOpenedRound h B.pinned nv
[2566] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[2567] open  {NA} : ℕ
[2568] open  {NV} : ℕ
[2569] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2570] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2571] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[2572] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[2573] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[2574] open  {dA} : Cryptix.CertiFRI.P3.Digest
[2575] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[2576] open  hrA : kA.preprocessedCommit = some #[d₀]
[2577] open  hwA : kA.wireOk = true
[2578] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[2579] open  hkey : node.1 = vkA
[2580] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[2581] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[2582] open  hne : dA ≠ d₀
[2583] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[2584] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[2585] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[2586] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[2587] open  hrV : kV.preprocessedCommit = some #[rootV]
[2588] open  hidxV : ap.verifyIdx = idxV
[2589] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[2590] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2591] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[2592] open  hrA : kA.preprocessedCommit = some #[rootA]
[2593] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[2594] open  hidxA : ap.aggrIdx = idxA
[2595] open  hkSize : vkA.size < 2 ^ 40
[2596] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[2597] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[2598] open (local)  a : node.2.2.size < 2 ^ 40
[2599] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2600] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[2601] open  hsize : node.2.2.size < 2 ^ 40
[2602] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[2603] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[2604] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[2605] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[2606] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[2607] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[2608] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2609] open  {n} : Aiur.Heap MultiStark.F
[2610] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2611] open  {v} : Aiur.SourceValue MultiStark.F
[2612] open  {a} : Aiur.Heap MultiStark.F
[2613] open  {b} : Aiur.Heap MultiStark.F
[2614] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2615] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2616] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2617] open  claims : Refine.Aggr.FixedClaims.check s = true
[2618] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[2619] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[2620] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[2621] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[2622] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[2623] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[2624] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[2625] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[2626] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[2627] open  {sys} : Aiur.SourceValue MultiStark.F
[2628] open  {allowed} : Aiur.SourceValue MultiStark.F
[2629] open  {unit} : Aiur.SourceValue MultiStark.F
[2630] open  {mid} : Aiur.Heap MultiStark.F
[2631] open  {child} : Aiur.Heap MultiStark.F
[2632] open  {d} : Aiur.Heap MultiStark.F
[2633] open  {e} : Aiur.Heap MultiStark.F
[2634] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2635] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2636] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2637] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2638] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[2639] open  idx : Refine.Canon ap.aggrIdx
[2640] open  adOk : Refine.Aggr.WordsCanon ad
[2641] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[2642] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[2643] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[2644] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[2645] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[2646] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[2647] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[2648] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[2649] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[2650] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[2651] open  sample : Refine.Lenient.SampleBound 64 childCalls
[2652] open (local)  a : pb.size < 2 ^ 40
[2653] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[2654] open  ok : Refine.Aggr.FixedComp.check s = true
[2655] open  steps : Refine.Aggr.FixedComp.Steps s
[2656] open  {c} : StarkWire.SysCircuit
[2657] open  {row} : Array ℕ
[2658] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[2659] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[2660] open  hw : Refine.StarkVerifier.CircuitWf c
[2661] open  {ctx} : CompressWrapPure.EvalCtx
[2662] open  {lch} : StarkWire.ExtGl
[2663] open  {fch} : StarkWire.ExtGl
[2664] open  {accp} : StarkWire.ExtGl
[2665] open  {naccp} : StarkWire.ExtGl
[2666] open  {alpha} : StarkWire.ExtGl
[2667] open  {inorm} : ℕ
[2668] open  {vm} : Aiur.SourceValue MultiStark.F
[2669] open  {vmn} : Aiur.SourceValue MultiStark.F
[2670] open  {vp} : Aiur.SourceValue MultiStark.F
[2671] open  {vpn} : Aiur.SourceValue MultiStark.F
[2672] open  {vs2} : Aiur.SourceValue MultiStark.F
[2673] open  {vs2n} : Aiur.SourceValue MultiStark.F
[2674] open  {vpub} : Aiur.SourceValue MultiStark.F
[2675] open  {vf} : Aiur.SourceValue MultiStark.F
[2676] open  {vl} : Aiur.SourceValue MultiStark.F
[2677] open  {vt} : Aiur.SourceValue MultiStark.F
[2678] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[2679] open  hfch : Refine.ExtOk fch
[2680] open  halpha : Refine.ExtOk alpha
[2681] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[2682] open  code : Refine.Aggr.FixedDispatch.check s = true
[2683] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[2684] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[2685] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[2686] open  args : Refine.FieldArgsBounded cs Refine.callBound
[2687] open  sample : Refine.Lenient.SampleBound 64 cs
[2688] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[2689] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[2690] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[2691] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2692] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2693] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[2694] open  hfalse : ¬ExtStmt od
[2695] open (local)  kind : Bool
[2696] open (local)  d : StarkWire.Digest32Words
[2697] open  hlo : 2 ≤ shape
[2698] open  hhi : shape ≤ 9
[2699] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[2700] open  ok : Refine.Aggr.FixedEntry.check s = true
[2701] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[2702] open  {ns} : StarkWire.SysNodeList
[2703] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[2704] open  ok : Refine.Aggr.FixedEval.check s = true
[2705] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[2706] open  {f} : ℕ
[2707] open  hi : i < StarkWire.sysNodeListLen ns
[2708] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[2709] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[2710] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[2711] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2712] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[2713] open  samples : Refine.Lenient.SampleBound 64 cs
[2714] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[2715] open (local)  a : Refine.Lenient.SampleBound 64 vc
[2716] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[2717] open  {args} : StarkWire.NatList
[2718] open  {gv} : CompressWrapPure.ExtTriple
[2719] open  {vg0} : Aiur.SourceValue MultiStark.F
[2720] open  {vg1} : Aiur.SourceValue MultiStark.F
[2721] open  {vg2} : Aiur.SourceValue MultiStark.F
[2722] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[2723] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[2724] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[2725] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[2726] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[2727] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[2728] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[2729] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[2730] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[2731] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[2732] open  hb : base < 2 ^ 32
[2733] open  hi : Refine.Canon i
[2734] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2735] open  {a} : Refine.Aggr.B2M16.Addr64
[2736] open  {expected} : Refine.Aggr.B2M16.Addr64
[2737] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[2738] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[2739] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[2740] open  {tl} : StarkWire.U64List
[2741] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[2742] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[2743] open  {kindV} : Aiur.SourceValue MultiStark.F
[2744] open  {aV} : Refine.Aggr.B2M16.Addr64
[2745] open  {aA} : Refine.Aggr.B2M16.Addr64
[2746] open  hdv : kindV = Aiur.Value.field 0 → Refine.Aggr.B2M16.RepAddr64 h aV dv
[2747] open  hda : kindV ≠ Aiur.Value.field 0 → Refine.Aggr.B2M16.RepAddr64 h aA da
[2748] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs
[2749] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[2750] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[2751] open  {lcount} : ℕ
[2752] open  {k} : ℕ
[2753] open  {inj} : CompressWrapPure.ExtTriple
[2754] open  {bv} : CompressWrapPure.ExtTriple
[2755] open  ok : Refine.Aggr.FixedLogup.check s = true
[2756] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[2757] open  hlc : lcount < 2 ^ 16
[2758] open  hk1 : 1 ≤ k
[2759] open  hk : k ≤ 8
[2760] open  hgv : Refine.StarkVerifier.TripOk gv
[2761] open  lks : StarkWire.SysLookupList
[2762] open  {acc} : StarkWire.ExtGl
[2763] open  {rem} : ℕ
[2764] open  {p0} : StarkWire.ExtGl
[2765] open  {p1} : StarkWire.ExtGl
[2766] open  {p2} : StarkWire.ExtGl
[2767] open  {r0} : StarkWire.ExtGl
[2768] open  {r1} : StarkWire.ExtGl
[2769] open  {r2} : StarkWire.ExtGl
[2770] open  hacc : Refine.ExtOk acc
[2771] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[2772] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[2773] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[2774] open  hg : g ≤ j
[2775] open  hr1 : 1 ≤ rem
[2776] open  hrk : rem ≤ k
[2777] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[2778] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[2779] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2780] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[2781] open  hi : i < tbl.circuits.size
[2782] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[2783] open  {base} : Aiur.SourceValue MultiStark.F
[2784] open  {zeros} : Aiur.SourceValue MultiStark.F
[2785] open  {nzeros} : Aiur.SourceValue MultiStark.F
[2786] open  {md} : Aiur.SourceValue MultiStark.F
[2787] open  {lookup} : Aiur.SourceValue MultiStark.F
[2788] open  {nlk} : Aiur.SourceValue MultiStark.F
[2789] open  {k} : Aiur.SourceValue MultiStark.F
[2790] open  {mw} : Aiur.SourceValue MultiStark.F
[2791] open  {pw} : Aiur.SourceValue MultiStark.F
[2792] open  {ph} : Aiur.SourceValue MultiStark.F
[2793] open  {s2w} : Aiur.SourceValue MultiStark.F
[2794] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[2795] open  atCircuit : C.toL[i]? = some c
[2796] open  p0 : Aiur.projectValue out 0 = Except.ok base
[2797] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[2798] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[2799] open  p4 : Aiur.projectValue out 4 = Except.ok md
[2800] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[2801] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[2802] open  p7 : Aiur.projectValue out 7 = Except.ok k
[2803] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[2804] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[2805] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[2806] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[2807] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[2808] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[2809] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[2810] open  a : i < StarkWire.sysNodeListLen ns
[2811] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[2812] open  {S} : StarkWire.SysKey
[2813] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[2814] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[2815] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[2816] open  {ids} : StarkWire.NatList
[2817] open  {circs} : StarkWire.SysCircuitList
[2818] open  {pis} : StarkWire.OptIdxList
[2819] open  {lds} : StarkWire.NatList
[2820] open  {accs} : StarkWire.ExtGlList
[2821] open  {s1} : StarkWire.OpenedRound
[2822] open  {s2} : StarkWire.OpenedRound
[2823] open  {q} : StarkWire.OpenedRound
[2824] open  {po} : StarkWire.PreprocessedOpt
[2825] open  {zeta} : StarkWire.ExtGl
[2826] open  {vc} : Aiur.SourceValue MultiStark.F
[2827] open  {va} : Aiur.SourceValue MultiStark.F
[2828] open  {v1} : Aiur.SourceValue MultiStark.F
[2829] open  {v2} : Aiur.SourceValue MultiStark.F
[2830] open  {vpo} : Aiur.SourceValue MultiStark.F
[2831] open  {vq} : Aiur.SourceValue MultiStark.F
[2832] open  {vaccp} : Aiur.SourceValue MultiStark.F
[2833] open  {vlch} : Aiur.SourceValue MultiStark.F
[2834] open  {vfch} : Aiur.SourceValue MultiStark.F
[2835] open  {valpha} : Aiur.SourceValue MultiStark.F
[2836] open  {vzeta} : Aiur.SourceValue MultiStark.F
[2837] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[2838] open  _hc : Refine.RepNatList h ids vc
[2839] open  _hp : Refine.RepOptIdxList h pis vp
[2840] open  _hl : Refine.RepNatList h lds vl
[2841] open  _ha : Refine.RepExtList h accs va
[2842] open  _h1 : Refine.RepOpenedRound h s1 v1
[2843] open  _h2 : Refine.RepOpenedRound h s2 v2
[2844] open  _hpo : Refine.RepPrepOpt h po vpo
[2845] open  _hq : Refine.RepOpenedRound h q vq
[2846] open  _haccp : Refine.RepExt h accp vaccp
[2847] open  _hlch : Refine.RepExt h lch vlch
[2848] open  _hfch : Refine.RepExt h fch vfch
[2849] open  _halpha : Refine.RepExt h alpha valpha
[2850] open  _hzeta : Refine.RepExt h zeta vzeta
[2851] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[2852] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[2853] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[2854] open  {lk} : Aiur.SourceValue MultiStark.F
[2855] open  {rk} : Aiur.SourceValue MultiStark.F
[2856] open  ok : Refine.Aggr.FixedPair.check s = true
[2857] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2858] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2859] open  {out} : StarkWire.Digest32Words
[2860] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[2861] open (local)  a : child = Refine.Aggr.wordsV d
[2862] open (local)  a : Refine.Aggr.WordsCanon d
[2863] open (local)  a : Refine.Aggr.WordsCanon out
[2864] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2865] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[2866] open  vi : Refine.Canon ap.verifyIdx
[2867] open  ai : Refine.Canon ap.aggrIdx
[2868] open  auth : Refine.Aggr.WordsCanon ad
[2869] open  recursive : Bool
[2870] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[2871] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[2872] open  hc : c.QueryBound Q
[2873] open  code : Refine.Aggr.FixedParent.check s = true
[2874] open  output : Refine.Aggr.WordsCanon od
[2875] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[2876] open (local)  a : shape < 10
[2877] open (local)  a : 10 ≤ shape
[2878] open (local)  a : shape ≤ 12
[2879] open (local)  a : 13 ≤ shape
[2880] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[2881] open  samples : Refine.Aggr.FixedSamples.check cs = true
[2882] open  {H} : StarkWire.ShardHeaderList
[2883] open  {P} : StarkWire.OpenedRound
[2884] open  {pv} : Aiur.SourceValue MultiStark.F
[2885] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[2886] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[2887] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[2888] open  hP : Refine.StarkVerifier.RepRound h P pv
[2889] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[2890] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[2891] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[2892] open  {pins} : StarkWire.ExtGlListList
[2893] open  a : Refine.RepNatList h A av
[2894] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[2895] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2896] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[2897] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[2898] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[2899] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[2900] open  valid : Refine.ProofDes.BatchProofOk 1 B
[2901] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[2902] open  {c} : StarkWire.DigestBytesList
[2903] open  ok : Refine.Aggr.FixedPrep.check s c = true
[2904] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[2905] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[2906] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[2907] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2908] open  {vk} : Refine.Aggr.B2M16.Addr64
[2909] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[2910] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[2911] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[2912] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[2913] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2914] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[2915] open  {out} : StarkWire.ByteList
[2916] open  {pb} : StarkWire.ByteList
[2917] open  {pre} : Refine.Range.Preamble
[2918] open  {c} : Aiur.Heap MultiStark.F
[2919] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[2920] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2921] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[2922] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2923] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[2924] open  hh : Refine.RepShardHeaderList b pre.headers hv
[2925] open  hm : Refine.RepBatchMessageList b pre.messages mv
[2926] open  hp : Refine.RepOpenedRound b pre.pinned pv
[2927] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[2928] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[2929] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[2930] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[2931] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[2932] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[2933] open (local)  {l} : StarkWire.ByteList
[2934] open (local)  {r} : StarkWire.ByteList
[2935] open (local)  {ls} : List StarkWire.ByteList
[2936] open (local)  {rs} : List StarkWire.ByteList
[2937] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[2938] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[2939] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[2940] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[2941] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[2942] open  {bytes} : List StarkWire.ByteList
[2943] open  {xs} : List StarkWire.ByteList
[2944] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2945] open  nc : ¬Refine.Range.Collision64 xs
[2946] open  sub : bytes ⊆ xs
[2947] open (local)  {pb} : StarkWire.ByteList
[2948] open (local)  {pre} : Refine.Range.Preamble
[2949] open (local)  a : pb ∈ xs
[2950] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2951] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[2952] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[2953] open (local)  {out} : StarkWire.ByteList
[2954] open (local)  {bytes} : List StarkWire.ByteList
[2955] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[2956] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2957] open  {c} : StarkWire.U64List
[2958] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[2959] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[2960] open  width : StarkWire.u64ListLen c = 18
[2961] open  channel : AggregatePure.aggrClaimField c 0 = 1
[2962] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[2963] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[2964] open  ok : Refine.Aggr.FixedRomPull.check s = true
[2965] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[2966] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[2967] open  baseOk : base < 2 ^ 32
[2968] open  canon : Refine.Canon i
[2969] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2970] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[2971] open  hit : tbl.circuits[i]? = some row
[2972] open  {zs} : StarkWire.NatList
[2973] open  ok : Refine.Aggr.FixedRoots.check s = true
[2974] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[2975] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[2976] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[2977] open  hacc : Refine.RepExt h acc va
[2978] open  halpha : Refine.RepExt h alpha valpha
[2979] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[2980] open  ok : Refine.Aggr.FixedSamples.check cs = true
[2981] open  {st} : CompressWrapPure.ChallengerState
[2982] open  {ip} : Aiur.SourceValue MultiStark.F
[2983] open  {op} : Aiur.SourceValue MultiStark.F
[2984] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2985] open  a : ∀ c ∈ cs', c ∈ cs
[2986] open  a : Refine.Transcript.ChRep h st ip op
[2987] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[2988] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[2989] open (local)  a : j < k
[2990] open (local)  a : j ≤ k
[2991] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[2992] open  {hd} : StarkWire.ShardHeader
[2993] open  {shard} : ℕ
[2994] open  {q} : StarkWire.ShardProof
[2995] open  {inp} : StarkWire.ByteList
[2996] open  {z0} : StarkWire.ExtGl
[2997] open  {qv} : Aiur.SourceValue MultiStark.F
[2998] open  {iv} : Aiur.SourceValue MultiStark.F
[2999] open  {lv} : Aiur.SourceValue MultiStark.F
[3000] open  {fv} : Aiur.SourceValue MultiStark.F
[3001] open  {zv} : Aiur.SourceValue MultiStark.F
[3002] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[3003] open  ood : Refine.Aggr.FixedShard.Ood s S
[3004] open  hSok : Refine.StarkVerifier.SysOk S
[3005] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[3006] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[3007] open  hHd : Refine.RepShardHeader h hd hv
[3008] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[3009] open  hShard : shard < 2 ^ 32
[3010] open  hQ : Refine.RepProof h q qv
[3011] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[3012] open  hInp : Refine.RepBytes h inp iv
[3013] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[3014] open  hLch : Refine.RepExt h lch lv
[3015] open  hFch : Refine.RepExt h fch fv
[3016] open  hZ0 : Refine.RepExt h z0 zv
[3017] open  hPins : Refine.RepExtListList h pins nv
[3018] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[3019] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[3020] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[3021] open  hb : Refine.StarkVerifier.Bounded cs
[3022] open  hsamp : Refine.Lenient.SampleBound fuel cs
[3023] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[3024] open  {acc} : Aiur.SourceValue MultiStark.F
[3025] open  a : calls ⊆ cs
[3026] open  a : Refine.RepShardHeaderList h B.headers hv
[3027] open  a : Refine.RepProofList h B.proofs pv
[3028] open  a : Refine.RepOpenedRound h B.pinned nv
[3029] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[3030] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[3031] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[3032] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[3033] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[3034] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[3035] open  {active} : StarkWire.SysCircuitList
[3036] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[3037] open  ha : Refine.RepNatList h ids idv
[3038] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[3039] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[3040] open  hp : Refine.RepExtListList h pins pv
[3041] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[3042] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[3043] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[3044] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[3045] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[3046] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[3047] open (local)  a : cs ∈ traces
[3048] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[3049] open (local)  a : rn ∈ recNodes
[3050] open (local)  a : rn.2.2.size < 2 ^ 40
[3051] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[3052] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3053] open (local)  a : cs ∈ sum.traces
[3054] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[3055] open (local)  a : lf ∈ sum.leaves
[3056] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[3057] open (local)  a : rn ∈ sum.recNodes
[3058] open (local)  ex : StarkWire.Digest32Words
[3059] open (local)  a : ex ∈ sum.externals
[3060] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[3061] open  hsome : read n = some step
[3062] open  hne : step.od ≠ od
[3063] open  hnone : read n = none
[3064] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[3065] open  vkA : ByteArray
[3066] open  blob : List UInt8
[3067] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[3068] open  od : StarkWire.Digest32Words
[3069] open  hread : read n = some step
[3070] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[3071] open  hod : step.od = od
[3072] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[3073] open (local)  a : blob' = blob
[3074] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[3075] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[3076] open (local)  a : nL.1 = vkA
[3077] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[3078] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[3079] open (local)  a : nR.1 = vkA
[3080] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[3081] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3082] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[3083] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[3084] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[3085] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3086] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[3087] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[3088] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[3089] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[3090] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[3091] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[3092] open  {d} : Ix.Cert.IxVMBridge.Digest8
[3093] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor8 idxV d node.2.1
[3094] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[3095] open  {cd} : StarkWire.Digest32Words
[3096] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[3097] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[3098] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3099] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[3100] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[3101] open  hs : kA.toPinnedSystem = some sysA
[3102] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[3103] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3104] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[3105] open (local)  a : c ∈ cs
[3106] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[3107] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[3108] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[3109] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[3110] open  {P} : Cryptix.CertiFRI.Stark.Profile
[3111] open  {balance} : Bool
[3112] open  {plain} : Bool
[3113] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[3114] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[3115] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[3116] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[3117] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[3118] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[3119] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[3120] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[3121] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[3122] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[3123] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[3124] open  a : i < 65536
[3125] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[3126] open  a : Refine.RepShardHeader h hd hv
[3127] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[3128] open  a : Refine.RepProof h q pv
[3129] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[3130] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[3131] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[3132] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[3133] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[3134] open  a : Refine.RepExtListList h pins nv
[3135] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[3136] open  ok : Refine.Aggr.FixedWeights.check s = true
[3137] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[3138] open  count : Refine.Canon tbl.circuits.size
[3139] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[3140] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[3141] open  {vm} : ByteArray
[3142] open  {aggr} : ByteArray
[3143] open  {n} : ByteArray × ByteArray × ByteArray
[3144] open  ok : Refine.Aggr.PinnedChild64 (Refine.Aggr.B2M16.allowedV64 (Aggr.allowedBlob vm vi aggr ai).data.toList) (Refine.Aggr.B2M16.allowedA64 (Aggr.allowedBlob vm vi aggr ai).data.toList) n
[3145] open  vm : ByteArray
[3146] open  aggr : ByteArray
[3147] open  vi : ℕ
[3148] open  ai : ℕ
[3149] open  {R} : Refine.Aggr.RepIface
[3150] open  L : Refine.Aggr.SliceLeaves R
[3151] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" [ad, od] [] r h cs
[3152] open (local)  a : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length
[3153] open  W' : Refine.Aggr.WeakLeaf R
[3154] open  a : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length
[3155] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey (Refine.Aggr.childDec R cs i).1 = some k
[3156] open (local)  a : Ix.Cert.MultiStark.Pinned.keyOk k = true
[3157] open (local)  a : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[3158] open (local)  a : WireBridge.keyRowWeightsMirrorOk k = true
[3159] open (local)  a : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (Refine.Aggr.childDec R cs i).1 = true
[3160] open (local)  a : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
[3161] open  {l} : Refine.Aggr.B2M16.Addr64
[3162] open  {r} : Refine.Aggr.B2M16.Addr64
[3163] open  {L} : List Refine.Aggr.B2M16.Addr64
[3164] open  {M} : List Refine.Aggr.B2M16.Addr64
[3165] open  {O} : List Refine.Aggr.B2M16.Addr64
[3166] open  run : Refine.Aggregation.StructuralMerge64 l r L M O
[3167] open  x : Refine.Aggr.B2M16.Addr64
[3168] open (local)  a : x ∈ L
[3169] open (local)  a : x ∈ M
[3170] open (local)  a : x ∈ O
[3171] open  {x} : Aiur.SourceValue MultiStark.F
[3172] open  {y} : Aiur.SourceValue MultiStark.F
[3173] open  {b} : Refine.Aggr.B2M16.Addr64
[3174] open  hx : Refine.Aggr.B2M16.RepAddr64 h a x
[3175] open  hy : Refine.Aggr.B2M16.RepAddr64 h b y
[3176] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_address_order" [x, y] h r h' cs
[3177] open  a : Refine.Aggr.B2M16.Addr64
[3178] open  b : Refine.Aggr.B2M16.Addr64
[3179] open  {l} : Option Refine.Aggr.B2M16.Addr64
[3180] open  {m} : Option Refine.Aggr.B2M16.Addr64
[3181] open  {o} : Option Refine.Aggr.B2M16.Addr64
[3182] open  hx : Refine.Aggr.B2M16.RepOptAddr64 h l x
[3183] open  hy : Refine.Aggr.B2M16.RepOptAddr64 h m y
[3184] open  hz : Refine.Aggr.B2M16.RepOptAddr64 h o z
[3185] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs
[3186] open  hne : L ≠ []
[3187] open  hx : Refine.Aggregation.RepAL64 h L x
[3188] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_canonical_root" [x] h r h' cs
[3189] open  hx : Refine.Aggr.B2M16.RepAddr64 h d x
[3190] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs
[3191] open  {addr} : Aiur.SourceValue MultiStark.F
[3192] open  ha : Refine.Aggr.B2M16.RepAddr64 h a addr
[3193] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_load_preimage_addr" [addr] h r h' cs
[3194] open  {l} : List UInt8
[3195] open  {s} : Aiur.SourceValue MultiStark.F
[3196] open  hs : MultiStarkSource.Aggregate.Leaf.Stream h l s
[3197] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_parse_check_env" [s] h r h' cs
[3198] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_read_address" [s] h r h' cs
[3199] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[3200] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[3201] open  {maxDepth} : ℕ
[3202] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[3203] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[3204] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[3205] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[3206] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3207] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3208] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3209] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3210] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[3211] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3212] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3213] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3214] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3215] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[3216] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[3217] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3218] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3219] open (local)  {ap} : AggregatePure.AllowedParams
[3220] open (local)  {w} : AggregatePure.ChildProofWitness
[3221] open (local)  {dig} : StarkWire.Digest32Words
[3222] open (local)  a : AggregateSpec.TreeUsesChild t w
[3223] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[3224] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3225] open  {blob} : ByteArray
[3226] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[3227] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3228] open  {allow} : StarkWire.ByteList
[3229] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[3230] open  canonical : CompressWrapSpec.ValidBytes allow
[3231] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[3232] open  {LeafConcl} : Ix.Cert.IxVMBridge.Digest8 → Prop
[3233] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3234] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[3235] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3236] open  {ko} : Cryptix.CertiFRI.P3.Digest
[3237] open  {cp} : ByteArray × ByteArray
[3238] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3239] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[3240] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[3241] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[3242] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[3243] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[3244] open (local)  a : cb.size < 2 ^ 35
[3245] open (local)  a : n.2.1.size < 2 ^ 35
[3246] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3247] open  {entryA} : String
[3248] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[3249] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3250] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[3251] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[3252] open  {pkgBytesV} : ByteArray
[3253] open  {srcBytesV} : ByteArray
[3254] open  {pinnedPkgV} : ByteArray
[3255] open  {pinnedVkV} : ByteArray
[3256] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[3257] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[3258] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[3259] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[3260] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[3261] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3262] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3263] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3264] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[3265] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[3266] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[3267] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[3268] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[3269] open (local)  {tbl} : List ByteArray
[3270] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3271] open (local)  t : AggregatePure.AggrTreeWitness
[3272] open (local)  a : t.rootStep = w
[3273] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[3274] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[3275] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[3276] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3277] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[3278] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3279] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3280] open (local)  dd : Ix.Cert.IxVMBridge.Digest16
[3281] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[3282] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3283] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3284] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3285] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[3286] open (local)  tbl : List ByteArray
[3287] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[3288] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[3289] open (local)  refClaim : ByteArray
[3290] open (local)  refRoleBytes : ByteArray
[3291] open (local)  refConstBytes : ByteArray
[3292] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[3293] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[3294] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[3295] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3296] open  view : IxVM.Refinement.View
[3297] open  hashedBlobs : List ByteArray
[3298] open  refs : List ByteArray
[3299] open  b₀ : Address
[3300] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3301] open  Dep : Address → Address → Prop
[3302] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3303] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3304] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[3305] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[3306] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[3307] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3308] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3309] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[3310] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[3311] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[3312] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3313] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3314] open  {ap} : AggregatePure.AllowedParams
[3315] open  {root} : Cryptix.CertiFRI.P3.Digest
[3316] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[3317] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[3318] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[3319] open  hr : k.preprocessedCommit = some #[root]
[3320] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3321] open (local)  a : kind = 1
[3322] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[3323] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3324] open  {s} : AggregatePure.AggrStepWitness
[3325] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[3326] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3327] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3328] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3329] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[3330] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3331] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[3332] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3333] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3334] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[3335] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[3336] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3337] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[3338] open (local)  s : AggregatePure.AggrStepWitness
[3339] open (local)  a : raw m = some s
[3340] open (local)  idxV : ℕ
[3341] open (local)  blob : ByteArray
[3342] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[3343] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[3344] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[3345] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[3346] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[3347] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[3348] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[3349] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[3350] open  LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop
[3351] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d pre → LeafConcl d
[3352] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[3353] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[3354] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[3355] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[3356] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[3357] open  {κ} : ℕ → ℕ → ℝ
[3358] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[3359] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[3360] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3361] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[3362] open  {W} : ι → ℕ
[3363] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[3364] open  hcl : Class A adv root
[3365] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[3366] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3367] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[3368] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[3369] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[3370] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3371] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3372] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3373] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3374] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3375] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[3376] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[3377] open  {pkgBytesF} : ByteArray
[3378] open  {srcBytesF} : ByteArray
[3379] open  {pinnedPkgF} : ByteArray
[3380] open  {pinnedVkF} : ByteArray
[3381] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[3382] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[3383] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[3384] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3385] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3386] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3387] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3388] open  hsysO : keyO.toSystem = some sysO
[3389] open  hckO : keyO.check = true
[3390] open  hwO : keyO.wireOk = true
[3391] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3392] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[3393] open  {vkBytesO} : ByteArray
[3394] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3395] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3396] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[3397] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[3398] open  hsrcO : LO.base.source = prepO.environment.source
[3399] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[3400] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[3401] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[3402] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[3403] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[3404] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[3405] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[3406] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[3407] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3408] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3409] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[3410] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[3411] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3412] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3413] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[3414] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3415] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3416] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3417] open (local)  WI : Bool → ℕ
[3418] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3419] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3420] open  vkDigest : Address
[3421] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3422] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3423] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[3424] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3425] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[3426] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3427] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[3428] open (local)  i : Fin 7
[3429] open (local)  i : Fin (7 + 1)
[3430] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3431] open (local)  WO : ℕ
[3432] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3433] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3434] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3435] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3436] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3437] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3438] open  {NS} : ℕ
[3439] open  hS : setup.QueryBound NS
[3440] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[3441] open  root : K × A → Node
[3442] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[3443] open  hcol : Refine.Range.Collision64 xs
[3444] open (local)  a : lf.2.2.2.size < 2 ^ 40
[3445] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV lf.2
[3446] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[3447] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[3448] open  hlen : cb.size < 2 ^ 35
[3449] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3450] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[3451] open  {leafOd} : StarkWire.Digest32Words
[3452] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[3453] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[3454] open  hfit : leafNode.2.2.size < 2 ^ 40
[3455] open  hknow : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV leafNode
[3456] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[3457] open (local)  a : (read m).isSome = true
[3458] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[3459] open (local)  {d} : ℕ
[3460] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[3461] open (local)  {od} : StarkWire.Digest32Words
[3462] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3463] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[3464] open  {bytesV} : ByteArray
[3465] open  {equationsV} : Json
[3466] open  {rootsV} : List String
[3467] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[3468] open  {limitsV} : Ix.Kernel.Admission.Limits
[3469] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[3470] open  {frV} : IxCC.AiurBackend.Driver.Front
[3471] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[3472] open  {envV?} : Option IxCC.Ixon.V3.Env
[3473] open  {rootIdxV} : ℕ
[3474] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[3475] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[3476] open  {fuelEraseV} : Bool
[3477] open  {fuelEraseMinV} : ℕ
[3478] open  {deadFieldEraseV} : Bool
[3479] open  {constFoldV} : Bool
[3480] open  {partialEvalTargetedV} : Bool
[3481] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[3482] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[3483] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[3484] open  {manifestRootV} : IxCC.Src.CId
[3485] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[3486] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[3487] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[3488] open  {bindSlopeV} : ℕ
[3489] open  {bindSlackV} : ℕ
[3490] open  {maxDepthV} : ℕ
[3491] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[3492] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[3493] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[3494] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[3495] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[3496] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3497] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[3498] open  hsysA : kA.toPinnedSystem = some sysA
[3499] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[3500] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[3501] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[3502] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[3503] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[3504] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[3505] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[3506] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[3507] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[3508] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[3509] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3510] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[3511] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[3512] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[3513] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[3514] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[3515] open (local)  {fslots} : ℕ
[3516] open (local)  {slots} : ℕ
[3517] open (local)  {width} : ℕ
[3518] open (local)  _hfslots : 32 ≤ fslots
[3519] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[3520] open (local)  _hwidth : 32 ≤ width
[3521] open (local)  {W_aux} : Type
[3522] open (local)  [inst] : Fintype W_aux
[3523] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3524] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3525] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3526] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[3527] open (local)  {Q} : ℕ
[3528] open (local)  {NvF} : ℕ
[3529] open (local)  {NvV} : ℕ
[3530] open (local)  {NvA} : ℕ
[3531] open (local)  {NvO} : ℕ
[3532] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3533] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3534] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3535] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[3536] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[3537] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[3538] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[3539] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[3540] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3541] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3542] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3543] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3544] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3545] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3546] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3547] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[3548] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3549] open (local)  m : ℕ
[3550] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3551] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3552] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3553] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3554] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3555] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3556] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[3557] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[3558] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[3559] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[3560] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[3561] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[3562] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[3563] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[3564] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3565] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3566] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3567] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[3568] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[3569] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3570] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[3571] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3572] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3573] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3574] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3575] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3576] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3577] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3578] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3579] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3580] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3581] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3582] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3583] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3584] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3585] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3586] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3587] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3588] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3589] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3590] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3591] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3592] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3593] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3594] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3595] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3596] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3597] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3598] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[3599] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[3600] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[3601] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[3602] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[3603] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[3604] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[3605] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[3606] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[3607] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[3608] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[3609] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[3610] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[3611] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[3612] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3613] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[3614] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3615] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3616] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3617] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3618] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[3619] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[3620] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3621] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3622] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3623] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3624] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3625] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3626] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3627] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3628] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3629] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[3630] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[3631] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3632] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3633] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3634] open  {rA} : Cryptix.CertiFRI.P3.Digest
[3635] open  hkey : kA.preprocessedCommit = some #[rA]
[3636] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3637] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[3638] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[3639] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[3640] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[3641] open  {a} : Ix.Cert.IxVMBridge.Digest8
[3642] open  {b} : Ix.Cert.IxVMBridge.Digest8
[3643] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[3644] open  hLeaf8 : ∀ {preV : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d preV → LeafConcl d
[3645] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3646] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3647] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3648] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.OuterExtractHolds8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[3649] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[3650] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[3651] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3652] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3653] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3654] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[3655] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[3656] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[3657] open  hwO : keyO.key.wireOk = true
[3658] open  hrwO : keyO.randomizerWidth < 65536
[3659] open  hmlO : keyO.minLogDegree < 65536
[3660] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3661] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[3662] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[3663] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[3664] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3665] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3666] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3667] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[3668] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[3669] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3670] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3671] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[3672] open (local)  a : keyO.toSystem = some sysO
[3673] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3674] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3675] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3676] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3677] open  Vview : IxVM.Refinement.View
[3678] open  seeds : List Address
[3679] open  AxHolds : Address → Address → Prop
[3680] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[3681] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3682] open  LiteralClassOf : Address → Address → Prop
[3683] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[3684] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3685] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[3686] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[3687] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[3688] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[3689] open  shardCount : ℕ → ℕ
[3690] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[3691] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[3692] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[3693] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3694] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[3695] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[3696] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[3697] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3698] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[3699] open  {rejectInactive} : Bool
[3700] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[3701] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[3702] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[3703] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[3704] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[3705] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3706] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[3707] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3708] open  {view} : IxVM.Refinement.View
[3709] open  {hashedBlobs} : List ByteArray
[3710] open  {refs} : List ByteArray
[3711] open  {b₀} : Address
[3712] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3713] open  {Dep} : Address → Address → Prop
[3714] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[3715] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[3716] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3717] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3718] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[3719] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3720] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3721] open  {m} : ℕ
[3722] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3723] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3724] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[3725] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3726] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3727] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3728] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3729] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[3730] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3731] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3732] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3733] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[3734] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[3735] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[3736] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[3737] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3738] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[3739] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3740] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3741] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3742] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3743] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3744] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3745] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3746] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3747] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3748] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[3749] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3750] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3751] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3752] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3753] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3754] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3755] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[3756] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3757] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3758] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3759] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3760] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[3761] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3762] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[3763] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[3764] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3765] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3766] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3767] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3768] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3769] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3770] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3771] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3772] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3773] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3774] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3775] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3776] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3777] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3778] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3779] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3780] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3781] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3782] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[3783] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3784] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3785] open (local)  {Nv} : ℕ
[3786] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[3787] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[3788] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3789] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[3790] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[3791] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[3792] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[3793] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3794] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3795] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3796] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3797] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3798] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[3799] open  {q} : ℕ
[3800] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3801] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3802] open  {δ} : ℝ
[3803] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[3804] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[3805] open  {q'} : ℕ
[3806] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[3807] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3808] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[3809] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3810] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3811] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3812] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3813] open  {budget} : ℕ
[3814] open  {κ} : ℝ
[3815] open  {ε} : ℝ
[3816] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3817] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3818] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[3819] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[3820] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3821] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[3822] open  cost : c.total q ≤ n
[3823] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[3824] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[3825] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[3826] open  loss : δ + ε ≤ κ
[3827] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[3828] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3829] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[3830] open (local)  q' : ℕ
[3831] open (local)  δ : ℝ
[3832] open (local)  a : δ < 1
[3833] open  m : ℕ
[3834] open  hm2 : 2 ≤ m
[3835] open  hdvd : m ∣ 2 ^ 32
[3836] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3837] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[3838] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3839] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[3840] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3841] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[3842] open  queries : n ^ 2 ≤ 2 ^ 125
[3843] open  err : δ < 1 / 512
[3844] open (local)  q : ℕ
[3845] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3846] open  V : Type u_1
[3847] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[3848] open  {args} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[3849] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3850] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[3851] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[3852] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3853] open  fixed : cL.sys.FixedOk
[3854] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[3855] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[3856] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[3857] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[3858] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3859] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[3860] open  cap : n ≤ 2 ^ 64
[3861] open  costL : cL.total Q ≤ n
[3862] open  costO : cO.total Q ≤ n
[3863] open  d : Ix.Cert.IxVMBridge.Digest16
[3864] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3865] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3866] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[3867] open  queries : n ^ 2 ≤ 2 ^ 127
[3868] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[3869] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[3870] open  hsysL : keyL.toPinnedSystem = some cL.sys
[3871] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[3872] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[3873] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[3874] open  cap : n ^ 2 ≤ 2 ^ 123
[3875] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[3876] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[3877] open  queries : n ≤ 2 ^ 61
[3878] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[3879] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3880] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[3881] open  fixed : c.sys.FixedOk
[3882] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[3883] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[3884] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[3885] open  commit : c.sys.fri.commitPowBits ≤ G.width
[3886] open  fit : c.Fits budget
[3887] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3888] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[3889] open  cost : c.total budget ≤ n
[3890] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3891] open  err : κ < 1 / 512
[3892] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3893] open  cost : c.total Q ≤ n
[3894] open  {tot} : ℝ
[3895] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[3896] open  hsys : key.toPinnedSystem = some c.sys
[3897] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[3898] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[3899] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[3900] open  queries : n ≤ 2 ^ 60
[3901] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[3902] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[3903] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3904] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3905] open  PO : Cryptix.CertiFRI.Stark.Profile
[3906] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[3907] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[3908] open  hwO : kO.wireOk = true
[3909] open  hckO : kO.check = true
[3910] open  hksO : kO.toSystem = some sysO
[3911] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[3912] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[3913] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[3914] open  prepO : Aiur.Modules.Prepared outerProg.prog
[3915] open  hmO : outerProg.Matches prepO
[3916] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[3917] open  hfindO : prepO.find? outerProg.entry = some selO
[3918] open  hresO : selO.resolved.name = outerProg.entry
[3919] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[3920] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[3921] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[3922] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3923] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3924] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3925] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3926] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[3927] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3928] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3929] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3930] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3931] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3932] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3933] open  hwO : kO.key.wireOk = true
[3934] open  hrwO : kO.randomizerWidth < 65536
[3935] open  hmlO : kO.minLogDegree < 65536
[3936] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[3937] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[3938] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[3939] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3940] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3941] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3942] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3943] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3944] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3945] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3946] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3947] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3948] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3949] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[3950] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[3951] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[3952] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3953] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3954] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3955] open (local)  {NvO} : Fin (7 + 1) → ℕ
[3956] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[3957] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[3958] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[3959] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3960] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3961] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[3962] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[3963] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[3964] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[3965] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3966] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3967] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[3968] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[3969] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3970] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3971] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[3972] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[3973] open  preO : Cryptix.CertiFRI.Stark.Preset
[3974] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[3975] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[3976] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[3977] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[3978] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3979] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3980] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3981] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3982] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3983] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3984] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3985] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3986] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[3987] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[3988] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[3989] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3990] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3991] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3992] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3993] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3994] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3995] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3996] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3997] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3998] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3999] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[4000] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[4001] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4002] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4003] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4004] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) t
[4005] open  {path} : List ℕ
[4006] open  found : t.atPath path = some (Ix.Cert.Aggr.V7Child.ReceiptTree.leaf claim env)
[4007] open (local)  a : a ∈ o.rom.entries
[4008] open (local)  a : b ∈ o.rom.entries
[4009] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base
[4010] open  mem : (claim, env) ∈ t.leaves
[4011] open (local)  i : Ix.Cert.Aggr.V7Child.EntryIndex
[4012] open (local)  d : Ix.Cert.IxVMBridge.Digest16
[4013] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[4014] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest claim) refClaim refRoleBytes refConstBytes rt falseAddr
[4015] open  checked : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[4016] open (local)  p : List ℕ
[4017] open (local)  x : Ix.Cert.Aggr.V7Child.ReceiptTree
[4018] open (local)  a : t.atPath p = some x
[4019] open (local)  mode : Bool
[4020] open (local)  wire : ByteArray
[4021] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[4022] open (local)  c : Ix.Claim
[4023] open (local)  e : ByteArray
[4024] open (local)  a : (c, e) ∈ t.leaves
[4025] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) c)
[4026] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaim refRoleBytes refConstBytes rt falseAddr
[4027] open (local)  b : Ix.Claim
[4028] open (local)  eb : ByteArray
[4029] open (local)  a : Ix.Claim
[4030] open (local)  ea : ByteArray
[4031] open (local)  a : (b, eb) ∈ t.leaves
[4032] open (local)  a : (a, ea) ∈ t.leaves
[4033] open (local)  pB : IxCCAiur.IxVM.VerifyParams
[4034] open (local)  pA : IxCCAiur.IxVM.VerifyParams
[4035] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB
[4036] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pA
[4037] open (local)  a : IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1
[4038] open (local)  a : IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1
[4039] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[4040] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[4041] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pA.claim
[4042] open (local)  a : (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).rest).rest).addr = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).rest).bindingAddr
[4043] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pB.claim
[4044] open (local)  a : Ix.Kernel.Binding.roleSpecKindNat r = 5
[4045] open (local)  k : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4046] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[4047] open (local)  a : c ∈ env.consts
[4048] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[4049] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4050] open (local)  hint : Ix.Kernel.ReducibilityHint
[4051] open (local)  a : c = Ix.Kernel.ConstantInfo.defnInfo cv value hint
[4052] open (local)  mI : ℕ
[4053] open (local)  rP : ℕ
[4054] open (local)  rules : List (Ix.Kernel.RecRule Ix.Kernel.Mode.anon)
[4055] open (local)  a : c = Ix.Kernel.ConstantInfo.recInfo cv mI rP rules
[4056] open (local)  r : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[4057] open (local)  a : r ∈ rules
[4058] open (local)  lvls : List Ix.Kernel.Level
[4059] open (local)  pins : List (Ix.Kernel.Expr Ix.Kernel.Mode.anon)
[4060] open (local)  a : r.fire = Ix.Kernel.RecRuleFire.nested lvls pins
[4061] open (local)  l : Ix.Kernel.Level
[4062] open (local)  a : l ∈ lvls
[4063] open (local)  pin : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4064] open (local)  a : pin ∈ pins
[4065] open (local)  tbl : Ix.Kernel.ProjTable Ix.Kernel.Mode.anon
[4066] open (local)  a : c = Ix.Kernel.ConstantInfo.projInfo tbl
[4067] open (local)  b : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4068] open (local)  a : tbl.bodies[i]? = some b
[4069] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[4070] open (local)  a : c = Ix.Kernel.ConstantInfo.indInfo cv caps
[4071] open (local)  a : caps.unitlike = true
[4072] open (local)  a : caps.eta = true
[4073] open (local)  rl : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[4074] open (local)  a : rl ∈ rules
[4075] open (local)  c : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4076] open (local)  a : c ∈ Ix.Kernel.natOpNames ∨ c ∈ Ix.Kernel.natDivModNames
[4077] open (local)  a : Ix.Kernel.natOpStored env c = true
[4078] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4079] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[4080] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[4081] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[4082] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[4083] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[4084] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4085] open (local)  a : env.find? n = some ci
[4086] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[4087] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[4088] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[4089] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4090] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[4091] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4092] open (local)  b : IxCCAiur.IxVM.IxonWire.WRoleBinding
[4093] open (local)  a : b ∈ rt.bound
[4094] open (local)  a : IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled b.roleIdx = false
[4095] open (local)  pe : Ix.Kernel.PrimEnable
[4096] open (local)  a : pe.int = true
[4097] open (local)  a : pe.bitVec = true
[4098] open (local)  a : pe.str = true
[4099] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[4100] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[4101] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[4102] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[4103] open (local)  a : c₀ ∈ block
[4104] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pA.claim
[4105] open (local)  a : hdr.validator = 3 ∨ hdr.validator = 4
[4106] open (local)  a : pCtx.hasAxioms = true
[4107] open (local)  X : Ix.Kernel.Env Ix.Kernel.Mode.anon
[4108] open (local)  a : Ix.Kernel.EnvExt envB X
[4109] open (local)  a : ci ∈ envB.consts
[4110] open (local)  a : ci ∈ envT.consts
[4111] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[4112] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[4113] open (local)  a : a ∈ seeds
[4114] open (local)  a : Ix.Kernel.EnvExtThmBlind envB X
[4115] open (local)  refClaimB : ByteArray
[4116] open (local)  refClaimT : ByteArray
[4117] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4118] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4119] open (local)  statement : ByteArray
[4120] open (local)  a : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive statement proof
[4121] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) proof = Except.ok ()
[4122] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[4123] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[4124] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[4125] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[4126] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4127] open  {extNames} : Fin (m + 1) → String
[4128] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4129] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4130] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[4131] open  vkDig : Fin (m + 1) → ByteArray
[4132] open  cb : Fin (m + 1) → ByteArray
[4133] open  hvk0 : (vkDig 0).size = 32
[4134] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[4135] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[4136] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[4137] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[4138] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4139] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[4140] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4141] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4142] open (local)  i : Fin (m + 1)
[4143] open  {fuels} : Fin k → ℕ
[4144] open  {extNames} : Fin k → String
[4145] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4146] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4147] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[4148] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[4149] open  vkDig : Fin k → ByteArray
[4150] open  cb : Fin k → ByteArray
[4151] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[4152] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[4153] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4154] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[4155] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4156] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4157] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[4158] open (local)  i : Fin k
[4159] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4160] open (local)  i : Fin 3
[4161] open (local)  i : Fin (3 + 1)
[4162] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4163] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[4164] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4165] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4166] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4167] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4168] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4169] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[4170] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[4171] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[4172] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[4173] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[4174] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[4175] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4176] open (local)  i : Fin m
[4177] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4178] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4179] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4180] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4181] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4182] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4183] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4184] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4185] open (local)  WF : ℕ
[4186] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[4187] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4188] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4189] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[4190] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4191] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4192] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4193] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[4194] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[4195] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[4196] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4197] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[4198] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4199] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[4200] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[4201] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[4202] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4203] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[4204] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[4205] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4206] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4207] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4208] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[4209] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4210] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[4211] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[4212] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4213] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4214] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4215] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4216] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4217] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4218] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4219] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[4220] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4221] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4222] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4223] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4224] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[4225] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4226] open  cps : Fin (m + 1) → ByteArray × ByteArray
[4227] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[4228] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4229] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[4230] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[4231] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap (2 ^ 39) kV sysV TV idxV d pre → LeafConcl d
[4232] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1706
[4233] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[4234] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[4235] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap (2 ^ 39) kA kV sysV TV idxV lf.2
[4236] open  sourceOk : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[4237] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[4238] open  entryRun : r.observed s k
[4239] open  bindingRun : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap rhs
[4240] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) a.role)
[4241] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) refClaim refRoleBytes refConstBytes rt falseAddr
[4242] open (local)  child : Ix.Cert.Aggr.V7Child.ReceiptTree
[4243] open (local)  a : t.atPath p = some child
[4244] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4245] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4246] open  only : t.leaves = [(claim, env)]
[4247] open  layers : ∀ (p : List ℕ) (x : Ix.Cert.Aggr.V7Child.ReceiptTree), t.atPath p = some x → Ix.Cert.Aggr.V7Child.ReceiptTree.Bound s k false x
[4248] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4249] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4250] open  {W} : Type u_3
[4251] open  {Msg} : Type u_4
[4252] open  {Chal} : ℕ → Type u_5
[4253] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V
[4254] open  p : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[4255] open  context : X × W → A
[4256] open  out : X × W → ByteArray × ByteArray
[4257] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → ∀ (qs : List (X × Y)) (credit : ℕ), Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq i.2 (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) d = some (qs, credit) → ∀ (n : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) n → Refine.EndToEnd.V7CheckedCoverage.InvalidAt s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) p n → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4258] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → (inspect i).isSome = true
[4259] open  {a} : A
[4260] open  {out} : ByteArray × ByteArray
[4261] open  {bq} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[4262] open  pass : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq db (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root a zk out) d = some (qs, credit)
[4263] open  missing : ¬Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4264] open  {keys} : Ix.Cert.Aggr.V7Child.WrapKeys
[4265] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑keys.vmIdx = true
[4266] open  pass : Refine.EndToEnd.V7CheckedDirect.ready keys.vmKey = true
[4267] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[4268] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32
[4269] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32 → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[4270] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage k.sys pb.batch.preamble) = some pb.batch.preamble → 1 ≤ pb.batch.proofs.size → pb.batch.proofs.size = pb.batch.preamble.headers.size → (∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (hi : i < pb.batch.proofs.size), (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).shard (Cryptix.CertiFRI.Observation.ext γ :: Cryptix.CertiFRI.Stark.observeNat i :: Cryptix.CertiFRI.Stark.secondMessage pb.batch.proofs[i]) = i) → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey) (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4271] open  pass : Refine.EndToEnd.V7CheckedDirect.ready vk = true
[4272] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[4273] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → k.sys.fri.numQueries + 1 ≤ slots
[4274] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4275] open  accepted : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted keys claim env
[4276] open  opened : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[4277] open  read : (X → Option Y) → N → Option T
[4278] open  valid : T → Prop
[4279] open  project : T → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[4280] open  rootOf : X × W → N
[4281] open  labels : ∀ (a : X × W), key (rootOf a) = (zk, Ix.Cert.Aggr.V7Child.PairChild.recursive (out a).1 (out a).2)
[4282] open  readable : ∀ (db : X → Option Y) (n : N), (∀ p ∈ queries n, db p.1 = some p.2) → (read db n).isSome = true
[4283] open  localOk : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → valid w → (project w).output = (key n).2 ∧ List.map key (next i.2 n) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) (key n).1 (project w)
[4284] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → ¬valid w → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4285] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i
[4286] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[4287] open  h : Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4288] open  same : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive out.1 out.2
[4289] open  hsz : key.size < 2 ^ 64
[4290] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[4291] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[4292] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4293] open  hm : Refine.Outer.NarrowCW.Matches prep
[4294] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[4295] open  hsrc : LO.base.source = prep.environment.source
[4296] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[4297] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[4298] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4299] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[4300] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4301] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[4302] open  reserved : Ix.Cert.IxVMBridge.Digest8
[4303] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[4304] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[4305] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4306] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[4307] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[4308] open (local)  i : Fin 8
[4309] open  {predKey} : ByteArray
[4310] open  hsz : predKey.size < 2 ^ 64
[4311] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4312] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[4313] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4314] open  hsrc : L.base.source = prep.environment.source
[4315] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[4316] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[4317] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[4318] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[4319] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4320] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[4321] open  hname : R.name = sel.resolved.name
[4322] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[4323] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[4324] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[4325] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[4326] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[4327] open  hm : Refine.Outer.NarrowRec.Matches prepared
[4328] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[4329] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[4330] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[4331] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[4332] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[4333] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4334] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[4335] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[4336] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[4337] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[4338] open  h64 : Refine.Lenient.SampleBound 64 calls
[4339] open  cb₀ : ByteArray
[4340] open  hcb₀ : cb₀.size < 2 ^ 35
[4341] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[4342] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4343] open  hm : Refine.Outer.NarrowCW.Matches prepared
[4344] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4345] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[4346] open  vkDig₀ : ByteArray
[4347] open  hvk32 : vkDig₀.size = 32
[4348] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[4349] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4350] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[4351] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[4352] open  {x} : MultiStark.F
[4353] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[4354] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[4355] open  {ms} : StarkWire.BatchMessageList
[4356] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[4357] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[4358] open  {ws} : StarkWire.NatList
[4359] open  {wv} : Aiur.SourceValue MultiStark.F
[4360] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[4361] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[4362] open  weights : Refine.RepNatList h ws wv
[4363] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[4364] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[4365] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[4366] open  {name} : String
[4367] open  {args} : List (Aiur.SourceValue MultiStark.F)
[4368] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[4369] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[4370] open  ob : Oracle.ObsFnGBridge.ObsFnV6 MultiStarkSource.Aggregate.W G "MultiStark::ix_aggr" [ad, od] [] r h cs log
[4371] open  hs : RefineG.Transcript.SampleBoundG G 64 cs
[4372] open (local)  e : Cryptix.CertiFRI.P3.DomainSep.KeyedInput × Cryptix.CertiFRI.P3.Digest
[4373] open (local)  a : e ∈ (CallsLogBase.verifyBatchBytesCoreGWithLog G 1 (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4374] open (local)  kind' : ℕ
[4375] open (local)  dV : StarkWire.Digest32Words
[4376] open (local)  dA : StarkWire.Digest32Words
[4377] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind' dV dA (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4378] open (local)  kind : ℕ
[4379] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4380] open  hChildWeak : RefineG.AggrSlice.ChildWeakBridgeG G
[4381] open  W' : RefineG.AggrSlice.WeakLeafG RefineG.Combine.aggrRepIface G
[4382] open  a : Refine.Aggr.ExternalCheck cs i → c.2.1.size < 2 ^ 35
[4383] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List c.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2
[4384] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List c.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2) = some y
[4385] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k
[4386] open (local)  a : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true
[4387] open  ob : Oracle.ObsFnGBridge.ObsFnV6 s.world G "MultiStark::ix_aggr" [ad, od] h r t cs log
[4388] open  policyFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true
[4389] open  chFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true
[4390] open  shardFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true
[4391] open  hfuel : fuel ≤ 64
[4392] open  ob : Oracle.ObsFnGBridge.ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs log
[4393] open  hsamp : RefineG.Transcript.SampleBoundG G fuel cs
[4394] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[4395] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[4396] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[4397] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[4398] open  {kb'} : ByteArray
[4399] open  {cb'} : ByteArray
[4400] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[4401] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[4402] open  {r0} : ℕ
[4403] open  {r1} : ℕ
[4404] open  {r2} : ℕ
[4405] open  {r3} : ℕ
[4406] open  {r4} : ℕ
[4407] open  {r5} : ℕ
[4408] open  {r6} : ℕ
[4409] open  {r7} : ℕ
[4410] open  {s0} : ℕ
[4411] open  {s1} : ℕ
[4412] open  {s2} : ℕ
[4413] open  {s3} : ℕ
[4414] open  {s4} : ℕ
[4415] open  {s5} : ℕ
[4416] open  {s6} : ℕ
[4417] open  {s7} : ℕ
[4418] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[4419] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[4420] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[4421] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[4422] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[4423] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[4424] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4425] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[4426] open (local)  a : k.toPinnedSystem = some S
[4427] open  {dV} : StarkWire.Digest32Words
[4428] open  {dA} : StarkWire.Digest32Words
[4429] open  {rowsK} : ℕ
[4430] open  {rowsP} : ℕ
[4431] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[4432] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4433] open  hkb : kb.size ≤ 8 * rowsK + 7
[4434] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4435] open  hpb : pb.size ≤ 8 * rowsP + 7
[4436] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[4437] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[4438] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[4439] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[4440] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
