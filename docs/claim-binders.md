# Claim binder inventory

820 theorems, 39226 binder occurrences.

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
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer` — 111, 95, 112, 96, 70, 113–119
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.pending_pinned` — 109, 108, 120
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks` — 67, 121–123
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls` — 67, 124–125, 122, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff` — 67, 127–128
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked` — 67, 129–131, 122–123, 122, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header` — 67–70, 132, 45, 133–135, 43, 136–141, 84–85, 142–143, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_step` — 67–68, 70, 43–45, 49–50, 57, 144–145, 84–85, 142, 146, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.commitment` — 67–68, 70, 147–149, 84–85, 150–151, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_lookups` — 67–68, 70, 132, 152–159, 84–85, 160–161, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes` — 67–70, 132–134, 43, 54, 45, 135, 46, 136–137, 162–164, 84–85, 165–166, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes_checked` — 67–68, 70, 132–133, 46, 45, 44, 134, 43, 54, 49–50, 162, 167, 164, 84–85, 165, 168, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system` — 67–68, 70, 43–44, 49–50, 148, 84–85, 169–170, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_widths` — 67–68, 70, 132, 45, 152, 171–173, 156, 174–177, 84–85, 178–179, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros_with_user` — 67–68, 70, 132–133, 45, 152, 180, 156, 181–182, 84–85, 183–184, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.finish_circuit` — 67–68, 70, 132–133, 45, 171–172, 185, 47, 186, 144, 187–188
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit` — 67–70, 135, 43, 136–138, 84–85, 169, 189, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_nodes` — 67–70, 43, 135–137, 162, 84–85, 169, 189, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned` — 67–68, 70, 95–96, 112, 72, 113, 190, 77–78, 191–195
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_scanned` — 67–68, 70, 43–44, 49–50, 173, 84–85, 169–170, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_tables` — 67–68, 70, 43–44, 49–50, 155, 84–85, 169–170, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.lookup_payload` — 67–68, 70, 89, 196–197, 72, 75, 94–98, 77–78, 198–203
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.node_span` — 67–68, 70, 132–133, 46, 45, 44, 134, 43, 54, 49–50, 196–197, 162, 204, 167, 164, 205–207
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail` — 67–68, 70, 72, 95–96, 113, 208–211, 84–85, 212–213, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows` — 67–70, 72, 214–215, 43, 216–219, 209–210, 220–222, 84–85, 223–224, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_pinned` — 67–68, 70, 72, 95–96, 113, 112, 225, 94, 226, 77–78, 227, 84–85, 228–229, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block` — 67–68, 70, 72, 113, 95–96, 230, 209, 231, 84–85, 228, 232, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first` — 67–68, 70, 72, 95–96, 113, 225, 92, 230, 77–78, 233, 84–85, 228, 234, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first` — 67–68, 70, 72, 95, 112, 136–137, 235, 209, 236, 84–85, 237–238, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush` — 67–68, 70, 72, 95, 112, 136–137, 235, 239, 209, 231, 84–85, 237–238, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init` — 67–68, 70, 72, 95, 112, 137, 129, 240–241, 84–85, 242–243, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed` — 67–68, 70, 72, 95, 112, 137, 129, 240, 244, 84–85, 242, 245, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables` — 67–68, 70, 72, 95, 112, 137, 136, 246, 209, 236, 84–85, 237, 247, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables` — 67–68, 70, 72, 95, 112, 137, 136, 248, 209, 236, 84–85, 237, 249, 103
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled` — 70, 95–96, 113, 111, 225, 92, 250, 233
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt` — 67–70, 72–73, 251, 75, 225, 77, 252, 83, 253–254, 84–85, 255–256, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded` — 67–70, 72–73, 257, 46, 75, 225, 258–260, 77, 261, 83, 253, 262–263, 84–85, 264–265, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState` — 67–70, 72–73, 266, 113, 77, 252, 83, 267–268, 84–85, 269–270, 88
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases` — 271–273
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First.checked` — 43–54, 274–279
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom` — 280–285, 136, 50, 286–296, 296, 296–297
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection` — 283, 298–299, 136, 50, 286, 300–302
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts` — 281
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom` — 280–282, 303–305, 283–285, 136, 50, 286–290, 306, 292, 307, 293–294
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec` — 308–312, 50, 313–316
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound` — 310–311, 317, 315
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom` — 280–282, 318–320, 283, 136, 50, 286, 300, 321–323, 292, 324, 295–296, 296, 296–297
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec` — 308–311, 325, 312, 50, 326, 315, 327
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom` — 280–282, 318–320, 283, 136, 50, 286, 300, 321–322, 328, 292, 324
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128` — 329, 5, 330–332, 23, 333, 25–27, 334–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 340–342, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 343, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 344, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 345, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 346, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 347, 341–342, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128` — 329, 5, 330–331, 348, 332, 23, 333, 25–27, 334–336, 349, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 350, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 351, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 352, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 353, 341–342, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128` — 329, 5, 330–331, 348, 332, 23, 333, 25–27, 334–336, 354, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 355, 341–342, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 356, 341–342, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128` — 329, 5, 330–332, 23, 333, 25–27, 334–336, 357, 338–339
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25` — 358–395, 296, 396
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J` — 358–368, 397, 370, 398–399, 373, 400–401, 376–384, 402–405, 389–395, 296, 406
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23` — 358–359, 407, 360–366, 408, 367, 409–410, 370, 411–414, 379, 381–382, 415, 384, 416–419, 389–390, 420, 391, 421–425
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23` — 358–359, 407, 360–366, 408, 367, 409–410, 370, 411–414, 379, 381–382, 415, 384, 426–429, 389–390, 420, 391, 421–425
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 430–453, 6, 454–478, 475–476, 479–480, 478, 475–476, 481
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 430–453, 6, 454–455, 482, 458–478, 475–476, 479–480, 478, 475–476, 481
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 430–435, 437–443, 445–453, 6, 454–455, 482–483, 459–464, 484, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 432–435, 437–441, 448–453, 485, 6, 454–457, 483, 459, 486, 461–464, 487, 466–471, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs` — 488
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 489–517, 26, 518–530
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone` — 531–536, 329, 5, 330–332, 23, 333, 25–27, 334–336, 537, 130, 538–549, 295–296, 296, 296–297, 130, 550–552, 130, 553–555, 130, 553, 556–558, 130, 559–561
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone` — 531–535, 562, 329, 5, 330–331, 348, 332, 23, 333, 25–27, 334–336, 563, 130, 538–544, 546–549, 130, 550, 564, 545, 551–552, 130, 553–555, 130, 553, 565–566, 130, 553–555, 130, 553, 565, 130, 567–571, 545, 572–577, 295–296, 296, 296–297, 130, 578, 551, 579, 130, 553–555, 130, 553, 580–621, 424–425, 594–609, 622, 612, 623–624, 613–621, 625–634, 597–598, 600, 635–639, 617, 640–654, 634, 597–598, 600, 655–657, 638, 658, 617, 640, 659–665, 646, 666, 648–654, 634, 597–598, 600, 667–669, 638, 670, 617, 640, 671–675, 664–665, 594–604, 676–678, 608, 679, 610–615, 680, 617, 681–685, 425, 594–604, 676–678, 608, 679, 686, 612, 623–624, 613–615, 680, 617, 681–684, 594–604, 676–677, 687, 608, 688, 610–615, 680, 617, 689–692, 685, 425, 594–604, 676–677, 687, 608, 688, 686, 612, 623–624, 613–615, 680, 617, 689–692, 594–604, 676, 606–617, 693–696, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 693–696, 594–604, 676, 606–617, 697–700, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 697–700
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` — 701–702, 491, 703–705, 495–512, 706–708, 516, 709, 26, 518–527, 710, 529–530
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone` — 711, 532–533, 712–716, 1–3, 717, 19, 718, 21, 719–722, 495–499, 723–729, 516, 730, 26–27, 335, 731–733
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone` — 711, 532–533, 734, 625–634, 597–598, 600, 635–639, 617, 640–654, 634, 597–598, 600, 655–657, 638, 658, 617, 640, 659–665, 646, 666, 648–654, 634, 597–598, 600, 667–669, 638, 670, 617, 640, 671–675, 664–665, 594–604, 676–678, 608, 679, 610–615, 680, 617, 681–685, 425, 594–604, 676–678, 608, 679, 686, 612, 623–624, 613–615, 680, 617, 681–684, 594–604, 676–677, 687, 608, 688, 610–615, 680, 617, 689–692, 685, 425, 594–604, 676–677, 687, 608, 688, 686, 612, 623–624, 613–615, 680, 617, 689–692, 594–604, 676, 606–617, 693–696, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 693–696, 594–604, 676, 606–617, 697–700, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 697–700
* `Ix.Cert.Aggr.V7Child.BindingDischarge.canonical` — 735–738
* `Ix.Cert.Aggr.V7Child.BindingDischarge.observed` — 735, 739–749, 749
* `Ix.Cert.Aggr.V7Child.BindingDischarge.verified` — 735, 740–745, 748
* `Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed` — 735, 750–751
* `Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields` — 739, 752–759
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields` — 739, 752–753, 760–762
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields` — 739, 752–753, 760, 754–755, 763, 757, 761, 764–765
* `Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields` — 739, 766–767, 752–753, 768–769
* `Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream` — 739, 752–753, 760, 766, 770
* `Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields` — 739, 752–757, 771–775
* `Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields` — 739, 752–753, 761, 767, 776
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog` — 739–740, 742, 741, 745, 777–797
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.cross` — 739–740, 742, 741, 745, 777–782, 798–814, 791, 796, 815
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge` — 739–740, 742, 741, 745, 779–782, 735, 816, 744, 746, 817, 747, 818–824, 791, 749, 749, 796–797
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires` — 739–740, 742, 741, 825, 745, 777–778, 826
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.selected` — 739–740, 742, 741, 745, 777–778, 827–828, 747, 829–833
* `Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields` — 739, 752–755, 763, 757, 771–774, 834
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields` — 739, 752–753, 760, 754–755, 835
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields` — 739, 752–753, 760, 754–755, 763, 757, 761, 764, 836
* `Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream` — 739, 752–753, 760, 766, 837
* `Ix.Cert.Aggr.V7Child.LinkChecks.dynamic` — 739–740, 838–840, 752–753, 841–845
* `Ix.Cert.Aggr.V7Child.LinkChecks.evaluation` — 739–740, 838–840, 752–753, 841, 846, 842, 777–778, 843–844, 847–852, 749, 749
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic` — 739–740, 853, 741–742, 854, 843–844, 855–857
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation` — 739–740, 853, 777–778, 741–742, 854, 843–844, 847, 855, 858–859, 848–849, 857, 749, 749
* `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap` — 739–740, 860–863
* `Ix.Cert.Aggr.V7Child.PairChild.accepted_frame` — 864, 740, 865
* `Ix.Cert.Aggr.V7Child.RangeChecks.join` — 739–740, 838–840, 752–753, 841, 846, 842, 777–778, 866, 847–851, 867, 749, 749
* `Ix.Cert.Aggr.V7Child.RangeChecks.leaf` — 739, 838–840, 752–753, 841–842, 866, 868–869
* `Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs` — 739, 840, 752–753, 841–842, 866, 870
* `Ix.Cert.Aggr.V7Child.RangeChecks.root` — 739–740, 838–840, 752–753, 841, 846, 842, 868, 871, 851, 872, 749
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_join` — 739–740, 853, 777–778, 741–742, 854, 866, 847, 855, 873, 859, 848–849, 857, 749, 749
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf` — 739–740, 853, 741–742, 854, 866, 868, 855, 874, 857
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_root` — 739–740, 853, 741–742, 854, 868, 855, 875–876, 857, 749
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link` — 877, 720, 878–884
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk` — 877, 720, 878–879, 739–740, 742, 885, 880–882, 886–891
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff` — 877, 720, 878–883
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed` — 877, 720, 878–879, 739–740, 742, 885, 880–882, 887, 892–895
* `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt` — 739–740, 742, 741, 896, 816, 897–902
* `Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff` — 739–740, 742, 885, 741, 903
* `Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction` — 904, 704, 739–740, 742, 885, 720, 878, 905–906, 881, 907–908, 887, 909–915
* `Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached` — 720, 878, 904, 916–917, 906, 881, 908, 887, 918–921
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff` — 720, 878, 904, 879, 922–926, 525
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff` — 720, 878, 904, 879, 922–926, 525, 888–889
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff` — 720, 878, 904, 879, 922–926, 525
* `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at` — 740, 742, 741, 816, 897, 901, 899, 902, 927–930
* `Ix.Cert.Aggr.V7Child.WrapTrace.binding` — 739–740, 46, 741, 931–932, 742, 862, 933–936
* `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation` — 739–740, 46, 931, 862, 934
* `Ix.Cert.Aggr.V7Child.boundSlot` — 739, 752–753, 840–841, 937–943, 846, 944–946, 749
* `Ix.Cert.Aggr.V7Child.catalogDispatch` — 739–740, 862, 752, 846, 947–949
* `Ix.Cert.Aggr.V7Child.catalogInputs` — 739–740, 838–840, 752–753, 841, 846, 825, 950–951, 842, 768, 952–954, 851, 955, 749, 749
* `Ix.Cert.Aggr.V7Child.decoded_header` — 956–958
* `Ix.Cert.Aggr.V7Child.decoderWords_sound` — 752, 959–961
* `Ix.Cert.Aggr.V7Child.dischargeDispatch` — 739–740, 862, 752, 846, 947–948, 962
* `Ix.Cert.Aggr.V7Child.dischargeInputs` — 739–740, 838–840, 752–753, 841, 846, 963, 950–951, 842, 964, 952–954, 851, 965, 749, 749
* `Ix.Cert.Aggr.V7Child.installed_header` — 956, 929, 300, 966
* `Ix.Cert.Aggr.V7Child.leafWrap` — 739, 752–753, 841, 840, 967–968, 741, 969–970, 742, 971, 932, 862, 972–973, 933, 974–977
* `Ix.Cert.Aggr.V7Child.linkOne_eq` — 978–979
* `Ix.Cert.Aggr.V7Child.pairChildrenBinding` — 740, 950–951, 980–981, 846, 952–954, 982–984
* `Ix.Cert.Aggr.V7Child.pairDispatch` — 739–740, 862, 752, 846, 947–948, 985
* `Ix.Cert.Aggr.V7Child.pairInputs` — 739–740, 838–840, 752–753, 841, 846, 927, 986–987, 950–951, 842, 988, 952–954, 851, 989, 749, 749
* `Ix.Cert.Aggr.V7Child.pairSlotRows` — 739, 967–968, 941–943, 990–991, 752, 992, 753, 993–998, 846, 999–1002, 749, 749
* `Ix.Cert.Aggr.V7Child.pairSlots` — 739, 967–968, 840, 941–943, 842, 752–753, 841, 846, 1003–1005, 995–996, 988, 999, 851, 1006, 749, 749
* `Ix.Cert.Aggr.V7Child.quadChildrenBinding` — 740, 846, 1007, 778, 864, 1008–1022
* `Ix.Cert.Aggr.V7Child.quadDispatch` — 739–740, 862, 752, 846, 947–948, 1023
* `Ix.Cert.Aggr.V7Child.quadSlotRows` — 739–740, 838–839, 846, 997–998, 1024–1038, 1007, 778, 864, 1008, 1013–1017, 1039–1043, 749, 749, 749, 749
* `Ix.Cert.Aggr.V7Child.quadSlots` — 739, 967–968, 840, 941–943, 842, 752–753, 841, 846, 1003, 1044, 944–945, 1045, 749, 749, 749, 749
* `Ix.Cert.Aggr.V7Child.recursiveWrap` — 739, 752–753, 841, 840, 967–968, 741, 969–970, 742, 971, 932, 862, 972–973, 1046–1048, 975–976, 1049
* `Ix.Cert.Aggr.V7Child.remainingDispatch` — 739–740, 862, 752, 846, 947–948, 1050
* `Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected` — 739–740, 862, 752, 846, 1051, 947–948, 1052
* `Ix.Cert.Aggr.V7Child.terminalBinding` — 740–741, 932, 742, 862, 1053–1059
* `Ix.Cert.Aggr.V7Child.verifiedCatalogInputs` — 739–740, 745, 950–951, 741–742, 1060, 768, 747, 829, 1061, 952–953, 1062, 749, 749
* `Ix.Cert.Aggr.V7Child.verifiedPair` — 739–740, 950–951, 741–742, 862, 300, 752, 846, 1060, 988, 948, 985, 954, 952–953, 1063, 749, 749
* `Ix.Cert.Aggr.V7Child.verifiedQuad` — 739–741, 1003, 742, 862, 300, 752, 846, 1044, 948, 1064, 944, 1063, 749, 749, 749, 749
* `Ix.Cert.Aggr.V7Child.verifiedQuadChildren` — 739–740, 1007, 778, 864, 1008, 741–742, 862, 300, 752, 846, 1060, 1044, 948, 1023, 1017, 1013–1016, 1063, 749, 749, 749, 749
* `Ix.Cert.Aggr.V7Child.wrapDispatch` — 739–740, 860–862, 752, 846, 1060, 948, 1065–1066
* `Ix.Cert.Aggr.V7DirectKey.canonical_sizes` — 956, 1067–1068
* `Ix.Cert.Aggr.V7DirectKey.capacity` — 956, 1069–1072
* `Ix.Cert.Aggr.V7DirectKey.covered` — 956, 300, 441, 933, 1069–1070, 1073–1074, 130, 1075
* `Ix.Cert.Aggr.V7DirectKey.dispatch` — 956, 1067–1068, 1076
* `Ix.Cert.Aggr.V7DirectKey.first_message` — 956, 1067, 1077, 1068, 1078
* `Ix.Cert.Aggr.V7DirectKey.installed` — none
* `Ix.Cert.Aggr.V7DirectKey.shard_message` — 956, 1067, 1079, 1068, 1080–1082, 63, 1083
* `Ix.Cert.Aggr.V7DirectReceipt.accepted` — 956, 300, 441, 933, 1073
* `Ix.Cert.Aggr.V7DirectReceipt.canonical` — 1067, 1079, 1084–1089
* `Ix.Cert.Aggr.V7DirectReceipt.qrom_bound` — 720–722, 495–499, 1090–1094, 1–3, 717, 1095, 19, 1096, 21, 719, 723–727, 1097–1098, 516, 1099, 26–27, 335, 1100
* `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound` — 1101, 779–782, 1102–1105, 793–794, 1106, 796–797
* `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound` — 1101, 779–782, 1102, 1107, 818–819, 1108–1109, 796–797
* `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` — 1101, 779–781, 1110–1114
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 1115, 781–782, 1116–1117, 1103, 1118–1124
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 1115, 781–782, 1116–1117, 1107, 818–819, 1108, 1125, 796–797
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 1126–1128, 1115, 781, 1129–1137
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 1115, 781, 1138, 1116, 1139–1140, 818–819, 1141–1142, 1123–1124
* `Ix.Cert.Aggr.aggregated_root_sound` — 1143–1177, 1115, 781, 1178–1183
* `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok` — 1184–1185
* `Ix.Cert.Aggr.quadJoin_sound_19` — 1126–1127, 1186–1216, 1216, 1216, 1216, 1216, 1216–1220, 1217
* `Ix.Cert.Aggr.quadJoin_sound_20` — 1126–1127, 1186–1213, 1221, 1215–1216, 1216, 1216, 1216, 1216, 1216–1220
* `Ix.Cert.Frontend.verifyElabProof_e2e_sound` — 1222–1238, 1235–1238
* `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` — 1222–1224, 1239–1240, 1225–1229, 1232–1233, 1241, 1235–1238, 1235–1238
* `Ix.Cert.Frontend.verifyStandaloneElabV1_sound` — 1242, 1224–1229, 1243–1244
* `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts` — 741, 956, 929, 300, 1245
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding` — 741, 956, 300, 441, 1246–1249
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root` — 741, 956, 1250, 300, 1251–1253, 218, 1254–1256
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree` — 741, 969–970, 742, 931–932, 972–973, 933, 1257–1258
* `Ix.Cert.IxVMBridge.V7Envelope.root_binding` — 741, 956, 300, 1251, 1259, 1252, 1260, 441, 1261–1262
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root` — 956, 300, 1263, 862, 1264, 441, 534, 1265–1266
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root` — 956, 300, 1263, 862, 441, 534, 1267
* `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq` — 1252, 1260, 1264, 217, 1268–1272
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 1273, 8, 1274–1276, 19, 39–41, 21, 1277–1278, 24–27, 1279, 29, 1280–1281
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 1282, 7, 1273, 8, 1283–1285, 1276, 19, 39, 21, 1277–1278, 24–27, 1279, 29, 1280, 1286
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 711, 532, 1287–1292, 1289–1290, 122, 1293–1295, 122, 1296
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 1297, 928, 1298–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 1297, 928, 1298–1300, 1317–1318, 1303–1308, 475, 1319–1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 1297, 928, 1298–1299, 1321–1323, 1317, 1324–1328, 1303–1308, 475, 1319–1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 1329–1332, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 1329, 1333, 1331–1332, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 1329, 1334, 1331–1332, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 1329, 1335, 1331, 1336, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 1329, 1337–1345, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1331, 1346, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 1329, 1347–1348, 1339–1345, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1331, 1349, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 1329, 1350, 1331, 1336, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 1311, 454, 1312, 466, 1306, 468, 1313–1316
* `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds` — 625–634, 597–598, 600, 635–639, 617, 640–654, 634, 597–598, 600, 655–657, 638, 658, 617, 640, 659–665, 646, 666, 648–654, 634, 597–598, 600, 667–669, 638, 670, 617, 640, 671–675, 664–665, 594–604, 676–678, 608, 679, 610–615, 680, 617, 681–685, 425, 594–604, 676–678, 608, 679, 686, 612, 623–624, 613–615, 680, 617, 681–684, 594–604, 676–677, 687, 608, 688, 610–615, 680, 617, 689–692, 685, 425, 594–604, 676–677, 687, 608, 688, 686, 612, 623–624, 613–615, 680, 617, 689–692, 594–604, 676, 606–617, 693–696, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 693–696, 594–604, 676, 606–617, 697–700, 424–425, 594–604, 676, 606–609, 622, 612, 623–624, 613–617, 697–700
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 1351, 1322–1323, 1283, 1352–1355, 1276, 1356–1358, 6, 1359, 454–456, 1360, 466, 1306, 468, 1313–1314, 1361–1362
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — 711, 532, 1287, 1363, 713–715, 1364, 1–3, 717, 19, 718, 21, 719–722, 495–499, 723–729, 516, 1365, 26–27, 335, 731–733
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64` — 711, 532, 1287, 1366–1370, 360–361, 363, 1371–1375, 384, 1376–1381, 664–665
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 1297, 1382–1385, 711, 1351, 1322–1323, 1386–1391, 466, 1306, 468, 1313–1316
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 1297, 711, 1298–1300, 1351, 1322–1323, 1392–1394, 1387–1388, 1395, 466, 1306, 468, 1313–1316
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 1396–1420, 1414–1415, 1421–1424, 1411–1412, 1425–1427
* `Ix.Cert.Security.guardedArity_soundness_133` — 956, 1428, 1322–1323, 1429–1434, 1276, 6, 466, 1306, 468, 1314, 1362
* `Ix.Cert.Security.guardedField_soundness_133` — 956, 1428, 1322–1323, 1429–1433, 1276, 6, 466, 1306, 468, 1314, 1362
* `Ix.Cert.Security.guardedMemo_soundness_133` — 956, 1428, 1322–1323, 430–431, 441, 1435–1438, 1429–1433, 1276, 6, 466, 1306, 468, 1314, 1362
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 956, 1428, 1322–1323, 1429–1434, 1276, 6, 466, 1306, 468, 1314, 1362
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 956, 1428, 1322–1323, 1429–1434, 1276, 6, 466, 1306, 468, 1314, 1362
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 1282, 7, 1283–1284, 19, 39, 21, 1439, 23, 1440, 25–27, 1441–1444
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 1273, 8, 1274–1276, 19, 39–41, 21, 1277–1278, 24–27, 1279, 29, 1280, 1445
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch` — 956, 929, 300, 534, 1446
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe` — 1447–1449
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound` — 556–558, 130, 538–540, 557–558, 1450–1455, 551, 1456–1457, 130, 553–555, 130, 553, 557–558, 1451–1453, 1458, 1454–1455, 1459–1460, 130, 553–555, 130, 553
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` — 1461, 531, 1462–1463, 533–534, 1464–1466, 749, 1467–1468
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound` — 531–536, 329, 5, 330–332, 23, 333, 25–27, 334–336, 537, 130, 538–541, 544–549, 1469, 295–296, 296, 296–297, 130, 550–551, 1470, 130, 553–555, 130, 553
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` — 531–535, 562, 358–359, 407, 360–366, 408, 367, 409–410, 370, 411–414, 379, 381–382, 415, 384, 1471–1474, 424–425
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound` — 531–535, 562, 329, 5, 330–331, 348, 332, 23, 333, 25–27, 334–336, 563, 130, 538–541, 544, 546–549, 1475, 130, 550, 564, 545, 551, 1470, 130, 553–555, 130, 553, 565, 1476, 130, 553–555, 130, 553
* `Ix.Cert.Whir.FixedHopV7Claims.eq_word` — 1477, 752–753, 1478–1483
* `Ix.Cert.Whir.FixedHopV7Claims.root_aggregate` — 1477, 753, 1480, 956, 300, 1263, 862, 1264, 1484–1485, 441, 534, 1486–1487, 1482, 1265–1266, 1488–1493
* `Ix.Cert.Whir.FixedHopV7Claims.root_transfer` — 1477, 752, 1480, 1494–1495, 1481–1482, 1496–1498, 1492, 1499
* `Ix.Cert.Whir.FixedHopV7Claims.same_claims` — 1477, 752–753, 1478–1479, 1500, 1480, 959, 1501, 1481–1482, 1502–1504
* `Ix.Cert.Whir.FixedHopV7Claims.same_limbs` — 1477, 752–753, 1478–1479, 1500, 1480, 959, 1481–1482, 1505–1506
* `Ix.Cert.Whir.FixedHopV7Claims.source_checked` — 1477, 1484, 1507
* `Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64` — 1477, 752–753, 1500, 1480, 1508, 1481, 1509
* `Ix.Cert.Whir.FixedHopV7FullSound.root_checks` — 1477, 752–753, 1501, 1500, 1480–1481, 1510
* `Ix.Cert.Whir.FixedHopV7FullSound.root_wire` — 1477, 753, 1480, 956, 300, 1263, 862, 1264, 1484–1485, 441, 534, 1486–1487, 1265–1266, 1488–1490
* `Ix.Cert.Whir.V7BatchFraming.checked_batch` — 1511, 928, 1512, 929, 1513–1514
* `Ix.Cert.Whir.V7BatchFraming.checked_mismatch` — 1511, 928, 1512, 929, 1084, 1515, 1513–1514, 1516–1517
* `Ix.Cert.Whir.V7BatchFraming.decoded_mismatch` — 1511–1512, 1084, 1515, 1513, 1518, 1517
* `Ix.Cert.Whir.V7BatchFraming.direct_receipt` — 956, 300, 1263, 862, 742, 740, 816, 534, 95, 49, 1511, 1519–1522
* `Ix.Cert.Whir.V7BatchFraming.fixed_receipt` — 956, 300, 1263, 862, 742, 1264, 1523–1524, 1512, 740, 816, 534, 95, 49, 1511, 1525, 1266, 1520–1521, 1526, 1513, 1527
* `Ix.Cert.Whir.V7BatchFraming.reject_wrong_count` — 1511, 928, 1512, 929, 1084, 1513, 1528–1529
* `Ix.Cert.Whir.V7Circuit.accepted_draw` — 67, 956, 929, 300, 1530, 534, 1084, 283, 1531–1535, 295–296, 296, 296–297, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7Circuit.accepted_scan` — 67, 956, 929, 300, 1530, 534, 283, 1531–1532, 1534, 295–296, 296, 296–297
* `Ix.Cert.Whir.V7Circuit.checks_entry` — 67, 1531
* `Ix.Cert.Whir.V7Circuit.decoder` — 67, 49–50, 1531, 1538–1540, 84–85, 169, 1541–1542
* `Ix.Cert.Whir.V7Circuit.first_layout` — 67, 49–50, 1543
* `Ix.Cert.Whir.V7Circuit.scanned` — 67, 49–50, 1531, 1544
* `Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin` — 956, 929, 300, 534, 1446
* `Ix.Cert.Whir.V7ClaimLink.direct_batch` — 956, 300, 1263, 862, 441, 534, 95, 49, 1511, 1267, 1520
* `Ix.Cert.Whir.V7ClaimLink.fixed_batch` — 956, 300, 1263, 862, 1264, 1484, 441, 534, 95, 49, 1511, 1265–1266, 1520, 1545
* `Ix.Cert.Whir.V7ClaimLink.full_wire_binding` — 929, 1546–1549
* `Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire` — 956, 929, 300, 1530, 534, 1084, 1446, 1533, 283, 325, 1550–1555, 295–296, 296, 296–297
* `Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch` — 929, 1084, 1547, 1533, 1556
* `Ix.Cert.Whir.V7FirstDraw.accepted_draw` — 67, 956, 929, 300, 1530, 534, 1084, 283, 1557, 1532–1534, 1558, 295–296, 296, 296–297, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit` — 67, 956, 929, 300, 1530, 534, 283, 1557, 1532, 1534, 295–296, 296, 296–297
* `Ix.Cert.Whir.V7FirstDraw.decoder` — 67, 49–50, 1557, 1559, 1539–1540, 84–85, 169, 1541–1542
* `Ix.Cert.Whir.V7FirstDraw.draw` — 67, 49–50, 70, 95, 112, 96, 197, 196, 1557, 1560–1565
* `Ix.Cert.Whir.V7FirstDraw.first_circuit` — 67, 49–50, 1557, 1544
* `Ix.Cert.Whir.V7FirstDraw.reached` — 67, 49–50, 929, 1084, 1557, 1566, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7Pinned.accepted_pinned` — 67, 956, 929, 300, 1530, 534, 1084, 283, 1567, 1532–1534, 295–296, 296, 296–297
* `Ix.Cert.Whir.V7Pinned.reached` — 67, 49–50, 929, 1084, 1567, 1566
* `Ix.Cert.Whir.V7Rom.accepted_first` — 67, 956, 929, 300, 1530, 534, 1084, 283, 1568, 1532–1534, 1569, 295–296, 296, 296–297, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7Rom.accepted_start` — 67, 956, 929, 300, 1530, 534, 283, 1568, 1532, 1534, 295–296, 296, 296–297
* `Ix.Cert.Whir.V7Rom.checked` — 67, 1568, 130–131, 130–131, 1570, 130–131, 1571, 122, 1572
* `Ix.Cert.Whir.V7Rom.observe` — 67, 49–50, 929, 1084, 1568, 1573–1574, 1533, 1575, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7Rom.start` — 67, 49–50, 70, 1568, 84–85, 1576–1578
* `Ix.Cert.Whir.V7System.accepted_draw` — 67, 956, 929, 300, 1530, 534, 1084, 283, 1579, 1532–1534, 295–296, 296, 296–297, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.Whir.V7System.checks_entry` — 67, 1579
* `Ix.Cert.Whir.V7System.decoder` — 67, 49–50, 1579, 1539–1540, 84–85, 169, 1541–1542
* `Ix.Cert.Whir.V7System.observed` — 67, 49–50, 929, 1084, 1579, 1544, 1533, 1575, 1536–1537, 1536–1537, 1536–1537
* `Ix.Cert.compileWritten_sound_live` — 1580–1606, 1411–1416, 1607, 1418–1420, 1414–1415, 1421, 1608, 1423–1424, 1411–1412, 1425, 1609–1610, 1411–1413, 1611–1612, 1611, 1613–1614, 1414–1416, 1615, 1418–1420, 1414–1415, 1421, 1616, 1423–1424, 1411–1412, 1425, 1617–1618, 1411–1412, 1425, 1617–1618, 1411–1413, 1611–1612, 1611, 1613–1614, 1414–1416, 1615, 1418–1420, 1414–1415, 1421, 1616, 1423–1424, 1411–1412, 1425, 1617–1618, 1411–1412, 1425, 1617–1625
* `Ix.HostAdmission.Checked.no_empty_type` — 1626, 1581, 1627, 1597, 1591, 1628–1630, 1423–1424, 1631–1632
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 1626, 1581, 1627, 1597, 1591, 1628
* `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound` — 1626, 1581, 1633–1638, 1628, 1639–1641, 1640, 1642–1644, 1643, 1645, 1629–1630, 1423–1424, 1631–1632
* `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` — 1626, 1581, 1646–1647, 1635, 1648–1651, 1640–1641, 1640, 1642–1643, 1645, 1629–1630, 1423–1424, 1631–1632
* `Ix.HostAdmission.certify_pinned_trustAnchors` — 1597, 1591, 1627, 1652–1653, 1643–1644
* `Ix.Kernel.Admission.checkBytesStrict_no_empty_type` — 1654, 1581, 1655–1657, 1591, 1658–1662, 1629, 1663, 1423–1424, 1631, 1664
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 1654, 1581, 1656–1657, 1665, 1591, 1658–1661, 1666, 1629, 1663, 1423–1424, 1631, 1664
* `Ix.Kernel.model_exists` — 1667, 1580–1581, 1668–1671
* `Ix.Kernel.model_exists_cfg` — 1667, 1580–1581, 1668–1669, 1672, 1670, 1673
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 1674–1689, 46, 1690–1691, 1591, 1692–1703
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1780
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1717, 1781–1782, 1720–1742, 1783, 1744–1780
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 1690, 1784–1799, 1684–1685, 1800, 1741, 1801, 1149, 1802–1805, 1144–1146, 1150, 1806–1827, 1712, 1828–1834, 1747–1764, 1164, 1835–1848, 1155, 1849–1865, 442, 1866–1881, 1769–1780, 1882–1887
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 1580–1581, 1888, 1140, 1889–1899
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 1900–1904, 1799, 1905–1907, 1685, 1908–1934, 1076, 1935–1944
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 1717, 197, 441, 1917–1919, 1945–1948, 1927–1929, 1949–1950, 1819, 1951–1957, 1955, 1958–1963, 1957, 1964–1971
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 1900–1902, 1904, 1799, 1905–1907, 1685, 1908–1919, 1972, 1921–1929, 1973–1974, 1932, 1975–1978, 1936–1940, 1979–1981
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 1717, 1982–1994, 1992–1993, 1995–1996, 1983–1994, 1992–1993, 1995–1996
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 1717, 197, 441, 1917–1919, 1945–1946, 1982, 1948, 1927–1929, 1949–1950, 1819, 1951–1954, 1973, 1997, 1932, 1998–1999, 1977–1978, 1936, 2000–2006
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 1900–1902, 1904, 1799, 1905, 2007, 1677, 1814, 46, 1917–1918, 2008–2019
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 1717, 2020, 1983–1994, 1992–1993, 1995–1996, 1983–1994, 1992–1993, 1995–1996
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 2021–2027, 1591, 2028–2038, 2035, 2039–2042, 1418–1419, 2031–2036, 2043–2048, 1418–1419, 2049, 1423–1424
* `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional` — 1626, 1581, 2050–2051, 2024, 2052–2053, 1591, 2054–2056, 1613, 2057–2058, 1419, 130, 2059–2061, 2031–2038, 2035, 2039–2040, 2031–2036, 2058, 1419, 2062, 1423–1424, 2043, 2058, 1419, 2062, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional` — 1626, 1581, 2024, 2052–2053, 1591, 2054–2055, 2063, 1613, 2057–2058, 1419, 130, 2059–2061, 2031–2038, 2035, 2039–2040, 2031–2036, 2058, 1419, 2062, 1423–1424, 2043, 2058, 1419, 2062, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` — 1626, 1581, 2024, 2052–2053, 1591, 2054, 2064–2065, 2058, 1419, 2058, 1419, 130, 2059–2061, 2031–2038, 2035, 2039–2040, 2031–2036, 2058, 1419, 2062, 1423–1424, 2043, 2058, 1419, 2062, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv` — 1626, 1581, 2024, 2052–2053, 1591, 2054, 2064–2065, 1613, 2057–2058, 1419, 2058, 1419, 130, 2059–2061, 2031–2038, 2035, 2039–2040, 2031–2036, 2058, 1419, 2062, 1423–1424, 2043, 2058, 1419, 2062, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional` — 1626, 1581, 2024, 2052–2053, 1591, 2054, 2066–2067, 1613, 2057–2058, 1419, 2031–2036, 2045–2048, 2058, 1419, 2068, 1423–1424, 2043, 2045–2048, 2058, 1419, 2068, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional` — 1626, 1581, 2024, 2052–2053, 1591, 2054, 2069–2070, 1613, 2057–2058, 1419, 2031–2036, 2045–2048, 2058, 1419, 2068, 1423–1424, 2043, 2045–2048, 2058, 1419, 2068, 1423–1424, 2031–2038, 2035, 2039–2042
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 2071, 441, 2072, 1864–1865, 2073–2074, 1149, 2075–2077, 1351, 1322, 2078, 711, 2079–2084, 1284, 1387, 1283, 1352–1353, 2085–2090, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 442, 2071, 441, 2072, 1864–1865, 2073–2074, 1149, 2075–2077, 1351, 1322, 2078, 711, 2079–2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 2095–2096, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 1690, 2097–2143, 440, 2144–2165, 6, 466, 2166, 468, 1313, 2167–2172
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 1690, 2173–2174, 2097–2126, 2175–2176, 2129–2143, 440, 2144–2160, 2177–2178, 2163–2165, 6, 466, 2166, 468, 1313, 2167–2172
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2092
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1947, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 1580–1581, 442, 2201, 2071, 441, 2202–2203, 1864–1865, 2073–2074, 2076, 2184, 1149, 2204, 2077, 1351, 1322, 2078, 711, 2079–2081, 2205, 2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2191, 2206–2207, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200
* `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied` — 430–431, 1149, 2208–2209, 1919, 441, 300, 2210–2213, 1883, 2214, 1885–1887, 2215–2218, 1886, 2219
* `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff` — 430–431, 1149, 2208–2209, 2220
* `IxCCAiur.IxVM.V7LeafMemo.replayed_iff` — 430–431, 1149, 2208–2209, 1919, 300, 740, 933, 2221–2222
* `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo` — 430–431, 1149, 1919, 2223–2224, 1154, 2225, 1162–1163, 1165, 1745, 2226–2234, 2213, 1883, 2214, 1885–1887, 2215–2218, 1886, 2219
* `IxCCAiur.IxVM.V7VectorRun.run_of_lowered` — 430–431, 1149, 1919, 2223–2224, 1162–1163, 1165, 2231, 2227–2229, 2233–2234, 1840–1841, 2235, 1843, 2236–2252, 2213, 1883, 2214, 1885–1887, 2215–2218, 1886, 2219
* `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain` — 1580–1581, 430–431, 1149, 2253, 1919, 2254, 1154, 2255–2256, 1745, 2226, 2257–2259, 933, 2260, 739–740, 46, 741–742, 931–932, 862, 934–936, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266–2272
* `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row` — 740, 933, 300, 2273, 130, 2274
* `IxCCAiur.IxVM.V7VerifiedLeaf.compiled` — 430–431, 1149, 1919, 2253, 740, 933, 300, 1626, 1581, 2254, 2273, 2275, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266
* `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique` — 740, 933, 2276–2278
* `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap` — 1580–1581, 430–431, 1149, 2253, 1919, 2254, 1154, 2255–2256, 1745, 2226, 2257–2259, 933, 2260, 969–970, 742, 971, 932, 862, 741, 972–975, 739, 2279–2280, 841, 840, 967–968, 976, 2281, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266
* `IxCCAiur.IxVM.V7VerifiedWrap.unpack` — 2282–2283
* `IxVM.Refinement.Endpoint.circuitComposed` — none
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 1149, 2284–2286, 1146, 2287–2288, 1150, 2289–2306, 1181, 2307, 1183
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — none
* `Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG` — 1477, 2308, 434–435, 2309–2337
* `Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG` — 1477, 2308, 2311–2326, 2328–2332, 2334–2335
* `Oracle.RelativizedAggr.FixedParentObservedG.covered` — 434–435, 2309, 2338–2339, 2310, 2340–2342, 2334–2335, 2343–2344, 2336, 2345, 2336, 2346–2349, 2347–2348, 2350
* `Oracle.RelativizedAggr.oracleGatedFixedGood_of_fixedParentObservedG` — 434–435, 2309, 2338–2339, 2310, 2340–2342, 2351–2352, 2347–2348, 2353
* `Oracle.RelativizedAggr.ordered_slot_count` — 1477, 2308, 2311, 2313–2318, 2354–2363
* `Refine.Aggr.ChildObserved.single` — 2311, 2315, 752, 197, 2364–2367
* `Refine.Aggr.FixedActive.result` — 1477, 2312, 2368–2373, 752, 2316–2317, 2374–2376
* `Refine.Aggr.FixedAllowed.entry_blob` — 2377–2392, 752, 2393–2417
* `Refine.Aggr.FixedBatch.body` — 1477, 2418–2420, 752–753, 2317, 2421–2426
* `Refine.Aggr.FixedBatch.calculations` — 1477, 2311, 2418, 752, 2316–2317, 2427–2428
* `Refine.Aggr.FixedBatch.canonical` — 2311, 2429, 2418, 2430–2433
* `Refine.Aggr.FixedBatch.canonical_size` — 2434, 2418, 2435
* `Refine.Aggr.FixedBatch.entry` — 1477, 2436, 2315, 2429, 752–753, 2317, 2421–2422, 2437–2439, 554, 2440–2441
* `Refine.Aggr.FixedBatch.extract` — 1477, 2311, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2447–2451, 2438–2439, 554, 2452–2459
* `Refine.Aggr.FixedBatch.pinned` — 2311, 2429, 2418, 2312, 2430–2433, 2460–2463
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 2311–2312, 2464
* `Refine.Aggr.FixedBinding.bridge` — 1477, 2436, 2444, 2377–2378, 2445, 2315, 752, 2316–2317, 2465–2469, 2451
* `Refine.Aggr.FixedBinding.catalog` — 1477, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2468, 2471, 2451
* `Refine.Aggr.FixedBinding.cross` — 1477, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2468, 2472, 2451
* `Refine.Aggr.FixedBinding.discharge` — 1477, 2473, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2468, 2474, 2451
* `Refine.Aggr.FixedBinding.dynamic` — 1477, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2468, 2475, 2451
* `Refine.Aggr.FixedBinding.eval` — 1477, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2468, 2476, 2451
* `Refine.Aggr.FixedBudget.extract` — 1477, 2311–2312, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2477–2478, 2460, 2462, 2448–2451, 2438–2439, 554, 2479, 2459
* `Refine.Aggr.FixedBudget.result` — 1477, 2311–2312, 2418, 752, 2316, 2480, 2317, 2481–2482, 2478, 2460, 2483, 2425, 2484–2486
* `Refine.Aggr.FixedChallenge.transcript` — 2311, 2429, 2312, 2418, 1477, 2487, 2478, 2460, 2431, 2488, 2432, 2484, 2489–2492, 752, 2316, 2480, 2493–2501, 2485, 2502–2504
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 434–435, 439–440, 437–438, 2505–2510, 432, 2511–2512, 2340, 2513, 448, 2514–2520
* `Refine.Aggr.FixedChildBridge.of_leaf` — 2311, 2521, 2313–2314, 434–435, 2522, 2133, 2523–2527, 2459, 2528
* `Refine.Aggr.FixedChildBridge.of_recursive` — 2311, 432, 2521, 2313–2314, 434–435, 2529, 2309, 2523, 448, 2530–2537
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 434–435, 439–440, 437–438, 2505–2510, 2309, 432, 2313–2314, 2340, 2513, 2538–2541
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 956, 2429, 2434, 2542–2545
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 956, 2429, 2434, 2542–2544, 2546
* `Refine.Aggr.FixedClaims.leaf` — 752, 992, 2547, 753, 2317, 2548, 2315, 2549, 1477, 441, 2429, 2446, 2550–2555, 2449, 2556–2564
* `Refine.Aggr.FixedClaims.recursive` — 752, 992, 2547, 753, 2317, 2548, 2315, 2549, 1477, 2521, 2313, 2436, 2444, 2565, 2443, 2566–2567, 2446, 2568–2569, 2550–2551, 2570–2573, 2552–2553, 2574–2575, 2554, 2422, 2555, 2576–2581, 2561, 2582–2589, 2458, 2590–2591
* `Refine.Aggr.FixedComp.result` — 1477, 2592–2593, 752–753, 2317, 2594–2615, 2315, 2616–2619
* `Refine.Aggr.FixedDispatch.leaf` — 1477, 2436, 2443, 752–753, 2317, 441, 2444, 2378, 2445–2446, 2620–2621, 2555, 2449–2450, 2622, 2438–2439, 554
* `Refine.Aggr.FixedDispatch.recursive` — 1477, 2521, 2313, 2436, 2444, 2443, 2446, 752–753, 2317, 2620, 2422, 2555, 2576–2578, 2623–2625, 2458, 2590–2591
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2314, 2317, 2626–2627
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1477, 2311, 432, 2521, 2313–2314, 2317, 434–435, 2529, 2522, 2309, 2133, 2523, 448, 2524, 2530, 2525, 2531–2532, 2526, 2533–2534, 2628–2629, 2459, 2528, 2536–2537
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1477, 2314, 2317, 2630–2634
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — none
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2314, 2355, 2626, 2635–2637
* `Refine.Aggr.FixedEntry.result` — 1477, 2445, 2470, 2315, 752, 2316–2317, 2638–2639
* `Refine.Aggr.FixedEval.result` — 1477, 71, 2640, 2599, 2641–2643, 63, 2644, 2315, 752–753, 2317, 2645–2648
* `Refine.Aggr.FixedExecution.calls` — 1477, 2311, 2429, 2312, 2418, 2317, 2649, 2478, 2460, 2650, 2484, 2451, 2651–2652
* `Refine.Aggr.FixedExecution.extract` — 1477, 2311–2312, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2649, 2478, 2460, 2462, 2448–2451, 2438–2439, 554, 2653–2654, 2459
* `Refine.Aggr.FixedFingerprint.result` — 1477, 2640, 2599, 2641, 44, 71, 197, 2655–2659, 2315, 752, 2316–2317, 2660–2663, 2647, 2664–2667
* `Refine.Aggr.FixedInputs.pull` — 1477, 2312, 71, 1253, 752, 2316, 2446, 2317, 2668–2672
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1477, 752–753, 2499, 2549, 2315, 2673–2677
* `Refine.Aggr.FixedLimbs.result` — 1477, 2678, 752, 2316, 2446, 2317, 2679–2680
* `Refine.Aggr.FixedLoader.authenticated_read` — 2681, 2436, 2444, 2315, 752–753, 2317, 2682–2686, 2622
* `Refine.Aggr.FixedLoader.load_sys_one` — 2436, 2444, 2315, 752–753, 2317, 2683, 2687–2688, 2622
* `Refine.Aggr.FixedLogup.result` — 1477, 71, 44, 197, 2689–2690, 2640, 2599, 2604, 2691–2692, 2656, 752, 2606–2615, 2693, 2643, 2694, 2616, 2695–2700, 218, 2701–2708, 2315, 753, 2317, 2709–2716
* `Refine.Aggr.FixedLookup.lookup` — 1477, 2312, 71, 1253, 752, 2316, 2446, 2317, 2717, 2670–2671, 2718
* `Refine.Aggr.FixedMaps.circuit` — 1477, 752, 2316, 2446, 2317, 1253, 2312, 2719–2721
* `Refine.Aggr.FixedMeta.read` — 1477, 2312, 2368, 1253, 2594, 752, 2316–2317, 2446, 2722–2734, 2721, 2735–2745
* `Refine.Aggr.FixedNode.circuit` — 1477, 2312, 2368, 1253, 2594, 752, 2316, 2446, 2317, 2746, 2734, 2721
* `Refine.Aggr.FixedNode.reads` — 1477, 2312, 71, 2640, 2747–2748, 1253, 752, 2316, 2446, 2317, 2749–2750
* `Refine.Aggr.FixedOodLoop.result` — 1477, 2312, 2751–2763, 2602, 2600–2601, 2604, 2764–2765, 2608, 2614, 2766–2775, 2315, 752–753, 2499, 2776–2792
* `Refine.Aggr.FixedPair.pair` — 1477, 2793–2794, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2795–2796, 2451
* `Refine.Aggr.FixedPair.structural` — 1477, 2793–2794, 2436, 2444, 2377–2378, 2445, 2470, 2315, 752, 2316–2317, 2795, 2797, 2451
* `Refine.Aggr.FixedPair.wrap` — 1477, 2473, 2436, 2444, 2377–2378, 2445, 2315, 752, 2316–2317, 2798, 2795, 2799, 2634, 2800–2802
* `Refine.Aggr.FixedParent.child` — 1477, 2311–2312, 2521, 2313, 2436, 2444, 2443, 2446, 752, 2316–2317, 2803, 2478, 2460, 2462, 2804, 2576, 2805–2809, 2451, 2651
* `Refine.Aggr.FixedParent.covered_miss_le` — 1126, 2810, 26, 2811
* `Refine.Aggr.FixedParent.extract` — 1477, 2311–2314, 752, 2316–2317, 2315, 2812, 2803, 2478, 2460, 2462, 2807, 2813–2814, 2451, 2651, 2815–2818
* `Refine.Aggr.FixedParent.of_replay` — 1477, 2311–2314, 752, 2316, 2315, 2317, 2819–2820, 2815–2818
* `Refine.Aggr.FixedPinLoop.result` — 1477, 2368–2369, 2821–2822, 2480, 2823, 2315, 752, 2316–2317, 2824–2829
* `Refine.Aggr.FixedPinRows.result` — 1477, 2312, 2368–2369, 2830, 2370, 2831, 2371, 2494, 752, 2316–2317, 2832–2835
* `Refine.Aggr.FixedPolicy.extract` — 1477, 2311–2312, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2836, 2478, 2460, 2462, 2448–2451, 2438–2439, 554, 2453, 2837, 2459
* `Refine.Aggr.FixedPolicy.tableFacts` — 1477, 2312, 2317, 2418, 752, 2316, 2311, 2838, 2422, 2430, 2460, 2839, 2427
* `Refine.Aggr.FixedPolicy.widths` — 1477, 2312, 2317, 2418, 752, 2316, 2840, 2425, 2427
* `Refine.Aggr.FixedPrep.merkle` — 1477, 752, 2316, 2549, 2317, 2841–2843
* `Refine.Aggr.FixedPrep.result` — 1477, 752, 2316, 2549, 2317, 2841–2843
* `Refine.Aggr.FixedRangeEntry.child` — 1477, 2521, 2313, 752, 2316, 2315, 2317, 2436, 2444, 2443, 2844, 2576–2578, 2845, 2624–2625, 2458, 2590–2591
* `Refine.Aggr.FixedRangeEntry.join` — 1477, 2521, 2313, 752, 2316, 2315, 2470, 2317, 2436, 2444, 2844, 2576–2578, 2846, 2624–2625, 2458, 2590–2591, 2458, 2590–2591
* `Refine.Aggr.FixedRangeEntry.leaf` — 1477, 752, 2316, 2315, 2470, 2317, 2847, 2674, 2436, 2444, 2844, 2848–2850, 2624
* `Refine.Aggr.FixedRangeEntry.output` — 1477, 752, 2316, 2315, 2470, 2317, 2844, 2851, 2451
* `Refine.Aggr.FixedRangeEntry.root` — 1477, 2521, 2313, 752, 2316, 2315, 2470, 2317, 2674, 2436, 2444, 2844, 2848, 2804, 2576–2578, 2852, 2624–2625, 2458, 2590–2591
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 1126, 2810, 26, 2811
* `Refine.Aggr.FixedRangeExecution.extract` — 1477, 2311–2314, 752, 2316, 2315, 2317, 2853, 2819, 2651, 2815–2818
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1477, 2311–2314, 752, 2316, 2315, 2317, 2853, 2819–2820, 2815–2818
* `Refine.Aggr.FixedRangeLeaf.verify` — 1477, 2311–2312, 2317, 2316, 2854–2856, 2551, 2857, 2480, 2493, 2823, 2495–2498, 2858–2859, 2478, 2460, 2860–2867, 2451, 2651, 2868–2870
* `Refine.Aggr.FixedRangeTree.join` — 2311–2312, 2521, 2313–2314, 2871–2879
* `Refine.Aggr.FixedRangeTree.leaf` — 2311–2312, 2521, 2313–2314, 2880
* `Refine.Aggr.FixedRangeTree.reconstruct` — 2311–2312, 2521, 2313, 2854, 2881–2890, 2868–2869
* `Refine.Aggr.FixedRangeTree.result` — 2311–2312, 2521, 2313–2314, 2478, 2460, 2431, 2462, 2891–2895
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1477, 2436, 2444, 2565, 2443, 2315, 2683, 752, 2568, 753, 2572–2573, 2896, 2422, 2687, 2579, 2897, 2587–2588, 2898–2899
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1477, 2436, 2444, 2565, 2443, 2315, 2683, 752, 2568, 753, 2572–2573, 2896, 2422, 2687, 2579, 2897, 2587–2589, 2898–2899, 2591, 2458, 2590
* `Refine.Aggr.FixedRecursive.result` — 1477, 2436, 2444, 2565, 2443, 2315, 752, 2568, 753, 2572–2573, 2896, 2521, 2313, 2422, 2576, 2579, 2897, 2587–2589, 2898–2902, 2458, 2590–2591
* `Refine.Aggr.FixedRomPull.result` — 1477, 2312, 71, 1253, 752, 2316, 2446, 2317, 2903–2908
* `Refine.Aggr.FixedRoots.facts` — 1477, 2312, 1253, 2368, 2594–2595, 2909, 2734, 2910
* `Refine.Aggr.FixedRoots.result` — 1477, 71, 44, 197, 2640, 2911, 2599, 2641, 2700, 2604, 2766, 2774, 2315, 752, 2316–2317, 2912–2913, 2694, 2914–2917, 2647, 2918
* `Refine.Aggr.FixedSamples.bound` — 2317, 2919–2922, 2315, 752–753, 2923–2926
* `Refine.Aggr.FixedSamples.covered_failure_le` — 1126, 2810, 26, 2811
* `Refine.Aggr.FixedSamples.failure` — 2317, 2927, 554, 2928, 554, 2929
* `Refine.Aggr.FixedSamples.twoRejected` — 2340, 2317, 2930, 2927
* `Refine.Aggr.FixedShard.result` — 197, 1477, 2312, 2751, 2931–2934, 2600–2601, 2935, 2831, 2480, 2936–2940, 2494, 2315, 752–753, 2317, 2941–2961
* `Refine.Aggr.FixedShardLoop.shards` — 1477, 2311, 2429, 2418, 2317, 2962, 2650, 2652, 752, 2316, 2480, 2823, 2494, 2498, 2495–2497, 2963, 2446, 2499, 2964–2973
* `Refine.Aggr.FixedSplit.result` — 1477, 2312, 2368, 2974, 2755, 2369, 2831, 752, 2316, 2372–2373, 2823, 2939, 2493, 2317, 2975–2981
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1477, 2311, 432, 2312, 2309, 2133, 2354, 2982
* `Refine.Aggr.FixedTraversal.extract_range` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2626, 2983, 887, 2341, 2314, 2984–2990
* `Refine.Aggr.FixedTraversal.extract_tree` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2626, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999–3001
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 3002
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1477, 2311–2312, 2309, 3003–3007
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999, 3008–3018
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2626, 2983, 887, 2314, 3019–3020, 2985–2986, 2459, 3021, 2987–2990
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999, 3008–3010, 3022–3024
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 2311, 434–435, 2133, 2314, 2513, 2518
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2626, 2983, 887, 2341, 2854, 3025–3026
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999, 3008, 3027–3028
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999, 3008, 3029
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 432, 434–435, 2309, 2313–2314, 2513, 3030
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 432, 434–435, 2309, 2133, 3031, 2313–2314, 2513, 3032
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1477, 2311, 432, 2312, 2309, 2354, 2983, 887, 2341, 2314, 2999, 3008, 3033
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1477, 2311, 432, 2312, 434–435, 2529, 2522, 2309, 2133, 2354, 2626, 2983, 887, 3034–3036
* `Refine.Aggr.FixedVerifiedNode.extract` — 3037, 2311–2312, 441, 434–435, 439–440, 437–438, 2505–2510, 2340, 432, 2341, 3038–3041, 2853, 2803, 2478, 2460, 2462, 3042, 2213, 1883, 2214, 1885–1887, 3043–3045, 1183, 3046–3047, 2815–2818
* `Refine.Aggr.FixedVerifier.acceptance` — 1477, 2311, 2429, 2312, 2418, 2317, 752, 2316, 2649, 2478, 2460, 2462, 2650, 2484, 2451, 2427, 3048, 2651–2652, 2459
* `Refine.Aggr.FixedVerifier.extract` — 1477, 2311–2312, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2803, 2478, 2460, 2462, 2448–2451, 2438–2439, 554, 2653, 2459
* `Refine.Aggr.FixedVerifier.gates` — 1477, 2311–2312, 2442, 441, 2443, 2436, 2444, 2378, 2445–2446, 752–753, 2317, 2803, 2478, 2460, 2462, 2448–2451, 2625, 3049, 1323, 3050–3052, 2459, 3053
* `Refine.Aggr.FixedVerifier.ood` — 1477, 2312, 2751, 3054, 2755–2763, 2602, 2600–2601, 2604, 2764–2765, 2608, 2614, 2766–2775, 2315, 752–753, 2499, 2776–2792
* `Refine.Aggr.FixedVerifier.output` — 2311, 2429, 2418, 441, 2896, 2446, 2650, 3055–3058
* `Refine.Aggr.FixedVerifier.shards` — 1477, 2311, 2429, 2312, 2418, 2317, 752, 2316, 3059–3060, 2478, 2460, 2650, 2484, 2451, 2651, 2427, 3061, 2931, 1253, 2933, 2831, 2480, 2823, 2937, 2940, 2938–2939, 2494, 2315, 752, 2316, 2499, 3062, 2964, 3063–3073, 2834, 3074
* `Refine.Aggr.FixedWeights.weights` — 1477, 2312, 2317, 752–753, 2446, 3075–3079
* `Refine.Aggr.PinnedChild64.hostKeys` — 3080–3081, 941–942, 3082–3083
* `Refine.Aggr.allowedBlob_keys` — 3084–3087
* `Refine.Aggr.children_accepted` — 3088–3089, 2445, 2470, 2315, 752, 2317, 3090, 2622, 130, 3091
* `Refine.Aggr.children_weakAccepted` — 3088–3089, 3092, 2445, 2470, 2315, 752, 2317, 3090, 2622, 63, 3093, 1339, 3094–3099
* `Refine.Aggregation.StructuralMerge64.membership` — 3100–3109
* `Refine.Aggregation.address_order64_refines` — 3110–3111, 2315, 752–753, 2317, 2673, 3112–3115
* `Refine.Aggregation.aggrAddressOrder64_eq_one` — 3116–3117
* `Refine.Aggregation.assert_axioms_merge64_refines` — 3118–3120, 3110–3111, 2495, 2315, 752–753, 2317, 3121–3124, 2622
* `Refine.Aggregation.canonical_root64_refines` — 3102, 3110, 2315, 752–753, 2317, 3125–3127
* `Refine.Aggregation.load_canonical_tree64_refines` — 2442, 3110, 2315, 752–753, 2317, 3128–3129, 2622
* `Refine.Aggregation.load_preimage_addr64_refines` — 2673, 3130, 2315, 752–753, 2317, 3131–3132, 2622
* `Refine.Aggregation.parse_check_env64_refines` — 3133–3134, 2315, 752–753, 2317, 3135–3136
* `Refine.Aggregation.read_address64_calls` — 3134, 2315, 752–753, 2317, 3137
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 1704, 1580–1581, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3147–3148, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3145–3146, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 1704, 1580–1581, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1352–1353, 2085–2088, 3147–3148, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked` — 1704, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2139, 3150–3152
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 434–435, 2309, 2133, 2341, 2313, 3153, 887, 430–431, 2523, 3154–3162
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 434–435, 2309, 2133, 2341, 3163, 887, 430–431, 3164–3166, 3157–3162
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 434–435, 2309, 2133, 3167, 2341, 3163, 887, 430–431, 3168–3169, 3166, 3170
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 434–435, 2309, 2133, 2341, 2340, 887, 3171–3177, 2523, 3178, 3154, 3179–3183, 3180–3182, 3184, 3158–3162, 3158–3162
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 1704, 1690, 1115, 781, 3224, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3207, 3210, 3225, 3211–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3210, 3225, 3211–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3224, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3207, 3210, 3225, 3211–3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3210, 3225, 3211–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 3204–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 1704, 1690, 3234–3240, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 3204–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3204–3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 1704, 1690, 3234–3240, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 3204–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 1704, 1580–1581, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 1704, 1580–1581, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 3215, 461–464, 3216–3217, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 436, 432, 434, 437, 439, 448–450, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203, 458–464, 3241, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 1704, 1690, 1128, 1115, 781, 3248, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1128, 1115, 781, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3249, 1116, 3250, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3249, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1704, 1690, 3234–3240, 436, 432, 434, 437, 439, 448–450, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203, 458–464, 3241, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 454–457, 454–456, 3203, 458–464, 3247, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 432, 434, 437, 439, 448–450, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203, 483, 459–464, 3251, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 1704, 1690, 1128, 1115, 781, 3248, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1128, 1115, 781, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3249, 1116, 3250, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3249, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1704, 1690, 3234–3240, 432, 434, 437, 439, 448–450, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203, 483, 459–464, 3251, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 454–457, 454–456, 3203, 483, 459–464, 3252, 466–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 2341, 3253, 2313, 2542, 3254–3260
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 441, 2341, 3261
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 441, 2341, 434–435, 439–440, 437–438, 2505–2510, 2340, 432, 3038–3040, 3262
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 441, 2341, 430–431, 2313–2314, 3263–3265, 2351, 3266–3267
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 441, 2341, 434–435, 439–440, 437–438, 2505–2510, 2340, 432, 430–431, 3038–3040, 3268–3270, 3262, 3271, 2336, 3272, 3267
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 441, 434–435, 439–440, 437–438, 2505–2508, 432, 430–431, 3273–3274, 3038–3040, 3268–3270, 3275–3276, 3276–3278, 3271, 2336, 3272, 3267, 3279–3280, 474, 3281–3282, 3158–3162
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 2313–2314, 3263
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 434–435, 2309, 2133, 2313–2314, 430–431, 3283, 2340, 3284, 887, 3285–3288, 3158–3162
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 434, 2309, 430–431, 3289, 442, 2133, 435, 440, 438, 3290, 1784, 1190, 3291–3298, 877, 3299, 26, 3300–3304, 384, 475–477, 3218, 475–476, 479–480
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 430–431, 441, 2341, 2313–2314, 3263
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 430–431, 441, 2341, 3305, 434–435, 3306–3312, 2340, 3313–3315
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 430–431, 441, 2341, 3305, 434–435, 3306, 3313–3314
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 1115, 781, 3249, 1116, 3250, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 1128, 1115, 781, 3248, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3249, 1116, 3250, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1128, 1115, 781, 3248, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3249, 1116, 3250, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 458–464, 3350, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1128, 1115, 781, 3248, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 483, 459–464, 3358, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3359, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 6, 3360–3364
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3359, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 6, 3360–3364
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3359, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 3365–3366, 3360–3364, 3367–3368, 458–464, 3350, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3359, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3365–3366, 3360–3364, 3367–3368, 483, 459–464, 3358, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 1784, 877, 500, 3291, 3377–3379, 3299, 26, 3300, 3380
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 1126, 2810, 26, 2811
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 1126, 2810, 26, 2811
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 1126, 2810, 26, 2811
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 2340, 2882, 3381–3382
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1477, 2311, 432, 2312, 434–435, 440, 2529, 2522, 2309, 2133, 2354, 3289, 2626, 442, 438, 3290, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1477, 2311, 432, 2312, 434–435, 440, 2529, 2522, 2309, 2133, 2354, 3289, 2626, 442, 438, 3290, 3172, 3176, 3385, 2429, 3386–3388, 2983, 887, 2314, 3389, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 2311, 434–435, 440, 2133, 3289, 442, 438, 3290, 3390–3394
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1477, 2311, 432, 2312, 434–435, 439–440, 437–438, 2505–2508, 2529, 2522, 2309, 2133, 2354, 3273–3274, 2626, 449–450, 3395, 3275–3276, 3396, 3276, 3397–3401, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted` — 1477, 2311, 432, 2312, 434–435, 440, 2529, 2522, 2309, 2133, 2354, 3289, 2626, 442, 438, 3290, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted` — 1477, 2311, 432, 2312, 434–435, 440, 2529, 2522, 2309, 2133, 2354, 3289, 2626, 442, 438, 3290, 3172, 3176, 3385, 2429, 3386–3388, 2983, 887, 2314, 3389, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 2311, 2429, 2434, 441, 3049, 1323, 3050–3051, 2430, 3402, 3055, 3052–3053
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3441–3446, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 1115, 781, 3226, 1116, 3452–3483
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3441–3446, 3449, 1115, 781, 3226, 1116, 3452–3482, 3484
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3441–3446, 3449, 1128, 1115, 781, 3248, 3453–3482, 3485
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3441–3446, 3449, 1115, 781, 3249, 1116, 3486, 3453–3482, 3487
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3441–3446, 3449, 3453–3470, 3488, 3471, 3489, 3473–3479, 3490, 3481–3482, 3491–3492
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3493–3496, 3335–3336, 3497, 3338–3340, 3498–3501, 3453–3457, 3502, 3459–3461, 3503–3505, 3465–3466, 3468, 3506–3508, 3476, 3509–3512
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3443, 3442, 3446, 3445, 3493–3496, 3335–3336, 3497, 3338–3340, 3498–3501, 1115, 781, 3226, 1116, 3452–3457, 3513, 3459–3461, 3514–3516, 3465–3466, 3469, 3468, 3506, 3517–3519, 3477, 3476, 3509, 3520–3523
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3443, 3442, 3446, 3445, 3493–3496, 3335–3336, 3497, 3338–3340, 3498–3501, 1128, 1115, 781, 3248, 3453–3457, 3513, 3459–3461, 3514–3516, 3465–3466, 3469, 3468, 3506, 3517–3519, 3477, 3476, 3509, 3520–3522, 3524
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3443, 3442, 3446, 3445, 3493–3496, 3335–3336, 3497, 3338–3340, 3498–3501, 1115, 781, 3249, 1116, 3486, 3453–3457, 3513, 3459–3461, 3514–3516, 3465–3466, 3469, 3468, 3506, 3517–3519, 3477, 3476, 3509, 3520–3522, 3525
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3443, 3442, 3446, 3445, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 3453–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3488, 3529–3531, 3477, 3476, 3478, 3532–3536
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 2174, 3403–3420, 3537–3538, 3423–3429, 3539–3540, 2138, 2141, 3541, 2139, 3542, 2142–2143, 440, 2144–2148, 3543–3544, 2152–2154, 2156–2157, 3545–3549, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3443, 3442, 3446, 3445, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 3453–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3488, 3529–3531, 3477, 3476, 3478, 3532–3536
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3453–3457, 3550, 3459–3461, 3551–3553, 3465–3466, 3468, 3488, 3554, 3476, 3555–3557
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 3453–3457, 3558, 3459–3461, 3559–3561, 3465–3466, 3470, 3468, 3562–3563, 3478, 3476, 3564–3567
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 1704, 1580–1581, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2074, 2076, 2184, 1149, 2185, 2077, 1351, 1322, 2078, 711, 2079–2081, 3568, 2188, 1284, 1387, 1283, 3569, 2085, 2189–2191, 3570–3571, 6, 466, 1306, 468, 1314, 2092
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 3171–3172, 434–435, 2309, 2133, 3173–3176, 887, 2340, 3572–3574, 2429, 3387, 3575–3576, 3158–3162, 3158–3162
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 434–435, 2309, 2133, 2313–2314, 3263, 3577–3578
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 430–431, 434, 439, 437, 2309, 3579, 3269–3270, 2341, 3580–3582
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 3289, 1297, 1382–1383, 3321, 1385, 3322–3331, 430–431, 434, 2309, 442, 2133, 435, 440, 438, 3583–3586, 464, 3587, 466, 1306, 468, 3370, 1314, 3588, 1316, 3589, 474–475, 3590, 477, 3591, 475, 3590, 479–480, 3591, 475, 3590, 3592
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 3289, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 430–431, 434, 2309, 442, 2133, 435, 440, 438, 3583–3586, 464, 3587, 466, 1306, 468, 1314, 1316, 3589, 474–475, 3590, 477, 3591, 475, 3590, 479–480, 3591, 475, 3590, 3592
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1329, 3601, 1331–1332, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 3215, 461–464, 3602, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481, 1311, 454, 1312, 466, 1306, 468, 1313–1316, 3215, 461–464, 3602, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353, 3604–3605, 3356–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1329, 3606, 1331, 3607–3609, 1332, 3610–3613, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1329, 3601, 1331, 3607–3609, 1332, 3610–3612, 3614, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3615–3616, 3236–3238, 3617, 3240, 3618–3631, 781, 1297, 1382–1383, 3321, 1385, 3322–3331, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3204–3208, 3632, 3210–3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208, 3632, 3210–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 1382–1383, 3321, 1385, 3322–3331, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 1382–1383, 3321, 1385, 3322–3331, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 1382–1383, 3321, 1385, 3322–3331, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 1382–1383, 3321, 1385, 3322–3331, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 1382–1383, 3321, 1385, 3322–3331, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 483, 459–464, 3252, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 1382–1383, 3321, 1385, 3322–3331, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 483, 459–464, 3252, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 1382–1383, 3321, 1385, 3322–3331, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 483, 459–464, 3252, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 1382–1383, 3321, 1385, 3322–3331, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 483, 459–464, 3252, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 1704, 1690, 1115, 781, 1297, 1382–1383, 3321, 1385, 3322–3331, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3215, 461–464, 3216–3217, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 1382–1383, 3321, 1385, 3322–3331, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3204–3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 3221–3222, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 458–464, 3247, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1115, 781, 3226, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1704, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 3234–3240, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316, 483, 459–464, 3252, 466, 3351, 468, 3352–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 1704, 1690, 1115, 781, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3202, 6, 454–457, 454–456, 3203–3215, 461–464, 3216–3217, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 454–457, 454–456, 3203–3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 1382–1385, 3332, 3322–3324, 3334–3341, 3633, 3327, 3634–3636, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 1382–1385, 3332, 3322–3324, 3334, 3637, 3633, 3327, 3634–3636, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3050, 3638, 1297, 1382–1383, 3639, 1385, 3332, 3322–3324, 3448, 3335–3341, 3633, 3327, 3640, 3635–3636, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 3332, 1298–1300, 3322–3324, 3448, 3641–3643, 3633, 3327, 3644, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334, 3637, 3342–3344, 3327, 3345–3346, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 3332, 1298–1299, 3333, 3323–3324, 3448, 3335–3341, 3348, 3343–3344, 3327, 3345–3346, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 1297, 3332, 1298–1299, 3333, 3323–3324, 3448, 3641, 3348, 3343–3344, 3327, 3345–3346, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3215, 461–464, 3216, 3223, 466, 3351, 468, 3352–3357, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 1382–1383, 3321, 1385, 3322–3331, 1115, 781, 3226, 1116, 3227, 436, 444, 3645
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 1382–1383, 3321, 1385, 3322–3331, 3646–3652, 436, 444, 3645
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1704, 1690, 1297, 1382–1383, 3321, 1385, 3322–3331, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222, 436, 3653, 3645
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 1382–1383, 3321, 1385, 3322–3331, 1115, 781, 3226, 1116, 3227, 3654
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 1382–1383, 3321, 1385, 3322–3331, 3646–3652, 3654
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1704, 1690, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222, 436, 3653, 3645
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 1704, 1690, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 434, 3654, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1115, 781, 3226, 1116, 3227, 436, 444, 3645, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 3646–3652, 436, 444, 3645, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 1115, 781, 3226, 1116, 3227, 3654, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1297, 3332, 1298–1299, 3333, 3323–3324, 3347, 3326, 3348, 3343–3344, 3327, 3345–3346, 3646–3652, 3654, 1303–1308, 475, 3349, 1320, 1311, 454, 1312, 466, 1306, 468, 1314, 1316
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1115, 781, 3226, 1116, 3227, 436, 444, 3645, 3655–3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1115, 781, 3249, 1116, 3250, 436, 444, 3645, 3655–3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 3646–3652, 436, 444, 3645, 3655–3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 1115, 781, 3226, 1116, 3227, 3654–3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 3646–3652, 3654–3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222, 436, 3653, 3645, 3658–3659, 3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222, 1115, 781, 3249, 1116, 3250, 436, 3653, 3645, 3660–3662, 3657
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1704, 1690, 434, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 435, 440, 3195–3197, 453, 3199, 3221–3222, 3646–3652, 436, 3653, 3645, 3660–3662, 3657
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 1115, 781, 3226, 1116, 3452–3457, 3663, 3459–3461, 3664, 3527, 3665, 3465–3469, 3666–3668, 3475–3477, 3669–3672
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 1128, 1115, 781, 3248, 3453–3457, 3663, 3459–3461, 3664, 3527, 3665, 3465–3469, 3666–3668, 3475–3477, 3669–3671, 3673
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 1115, 781, 3249, 1116, 3674, 3453–3457, 3663, 3459–3461, 3664, 3527, 3665, 3465–3469, 3666–3668, 3475–3477, 3669–3671, 3675
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3441–3442, 3447, 3444–3445, 3322–3325, 3676–3677, 3450–3451, 3453–3457, 3678, 3459–3461, 3679, 3527, 3680, 3465–3468, 3470, 3681–3683, 3475–3476, 3478, 3684–3687
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3441–3442, 3447, 3444–3445, 3323–3324, 3448, 3335–3341, 3449–3451, 3453–3457, 3678, 3459–3461, 3679, 3527, 3680, 3465–3468, 3470, 3681–3683, 3475–3476, 3478, 3684–3686, 3688
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3443, 3442, 3446, 3445, 3449, 1115, 781, 3226, 1116, 3452–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3529, 3689, 3531, 3477, 3476, 3478, 3532, 3690, 3534, 3691
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 2174, 3403–3420, 3537–3538, 3423–3429, 3539–3540, 2138, 2141, 3541, 2139, 3542, 2142–2143, 440, 2144–2148, 3543–3544, 2152–2154, 2156–2157, 3545–3549, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3443, 3442, 3446, 3445, 3449, 1115, 781, 3226, 1116, 3452–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3529, 3689, 3531, 3477, 3476, 3478, 3532, 3690, 3534, 3691
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3443, 3442, 3446, 3445, 3449, 1128, 1115, 781, 3248, 3453–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3529, 3689, 3531, 3477, 3476, 3478, 3532, 3690, 3534, 3692
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3185–3186, 434, 439, 437, 2309, 3187–3189, 3437–3440, 3323–3324, 3447–3448, 3335–3341, 3450–3451, 3443, 3442, 3446, 3445, 3449, 1115, 781, 3249, 1116, 3674, 3453–3457, 3513, 3459–3461, 3526–3528, 3465–3466, 3469, 3468, 3470, 3529, 3689, 3531, 3477, 3476, 3478, 3532, 3690, 3534, 3693
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3323–3324, 3447, 3334–3341, 3694, 3450–3451, 3442, 3445, 3453–3457, 3558, 3459–3461, 3559–3561, 3465–3466, 3470, 3468, 3562, 3695, 3478, 3476, 3564, 3696–3697
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 3442, 3445, 3453–3457, 3558, 3459–3461, 3559–3561, 3465–3466, 3470, 3468, 3562, 3695, 3478, 3476, 3564, 3696, 3698
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3323–3324, 3447–3448, 3335–3341, 3449–3451, 3442, 3445, 3453–3457, 3558, 3459–3461, 3559–3561, 3465–3466, 3470, 3468, 3562–3563, 3478, 3476, 3564–3566, 3699
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 1704, 1690, 2097–2120, 2122–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3705–3706, 3475–3476, 3707–3710
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1704, 1690, 2097–2109, 3441, 2110–2120, 2122–2126, 3444, 2127–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 3442, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3445, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3711–3712, 3475–3476, 3707–3709, 3713
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 1704, 1690, 2097–2120, 2122–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3705–3706, 3475–3476, 3707–3709, 3714
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1704, 1690, 2097–2109, 3441, 2110–2120, 2122–2126, 3444, 2127–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 3442, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3445, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3711–3712, 3475–3476, 3707–3709, 3715
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 1704, 1690, 2097–2120, 2122–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3705, 3716, 3475–3476, 3707, 3717–3718
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 1704, 1690, 2097–2109, 3441, 2110–2120, 2122–2126, 3444, 2127–2128, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 3442, 2144–2148, 3433–3434, 2151–2154, 2156–2160, 3445, 3700–3701, 3453–3457, 3702, 3459–3461, 3703, 3560, 3704, 3465–3468, 3711, 3719, 3475–3476, 3707, 3717, 3720
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1353, 2085–2088, 3145–3146, 3453–3457, 3721, 3459–3461, 3722, 3552, 3723, 3465–3466, 3724–3728
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 1704, 1580–1581, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 3729, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1353, 2085–2088, 1274, 3145–3146, 3453–3457, 3721, 3459–3461, 3722, 3552, 3723, 3465–3466, 3724, 3730, 3726–3727, 3731
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 3729, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1353, 2085–2088, 1274, 3145–3146, 3453–3457, 3721, 3459–3461, 3722, 3552, 3723, 3465–3466, 3724, 3730, 3726, 3732–3734
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2074, 2076, 2184, 1149, 2185, 2077, 1351, 1322, 3729, 2078, 711, 2079–2081, 3568, 2188, 1284, 1387, 1283, 1353, 2085, 2189–2191, 1274, 3570–3571, 3453–3457, 3721, 3459–3461, 3722, 3552, 3723, 3465–3466, 3724, 3730, 3726, 3732–3733, 3735
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2074, 1149, 3143, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 3144, 2187, 2084, 1284, 1387, 1283, 1353, 2085–2088, 3145–3146, 3453–3457, 3721, 3459–3461, 3722, 3552, 3723, 3465–3466, 3724–3726, 3732–3733, 3736
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 3737–3742
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 3737–3738, 3741, 3739–3740, 3743
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 3737–3738, 3744, 3741, 3739–3740, 3745–3746
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 3737–3741, 3747, 3746, 3748
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 3737–3738, 3746, 3749–3751
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 3737–3738, 3746, 3749–3750
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 3737–3738, 3740, 46, 3752, 2690, 3753, 3741, 3754–3764
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 3737–3738, 3741, 3740, 46, 3752, 2690, 3753–3763, 3765
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 3737, 3749–3750
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 3766–3771
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 3772–3774, 3766–3768, 3775–3777
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 3766–3768, 3775–3777
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 3737–3740, 3746, 3778
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 3737–3738, 3660, 3746, 3749–3750, 3779–3780
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 46, 3741, 3781–3782
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 3737, 3749–3750
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 3737, 3749–3750, 3783–3784
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 3737, 26, 46, 3741, 3754, 3785, 1581, 430–431, 3786, 441–442, 3787–3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 3737, 26, 46, 3741, 3754, 3785, 1581, 430–431, 3786, 441–442, 3787–3798, 3806, 3800–3804, 3807, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 3737, 26, 46, 3741, 3754, 3785, 1581, 430–431, 3786, 441–442, 3787–3793, 3808–3811, 3795, 3797, 3812–3813, 3800–3802, 3814–3815, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 3737, 26, 46, 3741, 3754, 3785, 1581, 430–431, 3786, 441–442, 3787–3793, 3808–3811, 3795, 3797, 3812, 3816, 3800–3802, 3814–3815, 3817, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 3737, 26, 3785, 1581, 430–431, 1351, 441–442, 3752, 2690, 3754, 3787, 3818–3819, 3790–3791, 3820–3825, 3802, 3826–3827, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 3737, 26, 46, 3741, 3785, 1581, 430–431, 1351, 441–442, 3752, 3787, 3818–3819, 3790–3791, 3820–3824, 3799, 3828, 3802, 3826, 3829, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 3737, 26, 46, 3753, 3785, 1581, 430–431, 1351, 441–442, 3752, 3787, 3818–3819, 3790–3791, 3820–3824, 3781, 3828, 3830, 3802, 3826, 3831, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 3737, 26, 46, 3785, 1581, 430–431, 1351, 441–442, 3787, 3818–3819, 3790–3791, 3820–3824, 3799, 3832, 3802, 3826, 3833–3834, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 3737, 26, 46, 3753, 3785, 1581, 430–431, 1351, 441–442, 3752, 3787, 3818–3819, 3790–3791, 3820–3821, 1283, 3835–3837, 3823, 3813, 3828, 3802, 3826, 3838, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 3737, 26, 46, 3753, 3785, 1581, 430–431, 1351, 441–442, 3752, 3787, 3818–3819, 3790–3791, 3820–3821, 1283, 3835–3837, 3823, 3839, 3828, 3830, 3802, 3826, 3838, 3805
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 3737, 26, 46, 3741, 3754, 3785, 1581, 430–431, 3786, 441–442, 3787–3797, 3840, 3759, 3802, 3841, 3799–3801, 3842–3843, 3805
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3441, 3444, 3442, 3445, 3844–3845, 3323–3324, 3846–3850, 3451, 3851–3854, 3448, 3337, 3855–3858, 3453–3456, 3859–3860, 3459–3461, 3861–3863, 3465–3468, 3470, 3681, 3864, 3683, 3475–3476, 3865–3870
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 2173, 2097–2120, 2122–2125, 2175–2176, 2126, 3441, 3444, 3442, 3445, 3844, 3871, 3323–3324, 3846, 3872–3874, 3848–3849, 3875, 3345, 3876, 3852–3854, 3448, 3337, 3855–3858, 3453–3456, 3877, 3860, 3459–3461, 3878, 3862, 3879, 3465–3468, 3470, 3880–3882, 3475–3476, 3865, 3883–3887
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3888, 3453–3456, 3889–3890, 3459–3461, 3891–3893, 3465–3466, 3468, 3894–3896, 3476, 3897–3900
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3901, 3453–3456, 3902–3903, 3459–3461, 3904, 3892, 3905, 3465–3466, 3468, 3894, 3906–3907, 3476, 3897, 3908–3910
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1704, 1690, 2174, 3403–3420, 3537–3538, 3423–3429, 3539–3540, 2138, 2141, 3541, 2139, 3542, 2142–2143, 440, 2144–2148, 3543–3544, 2152–2154, 2156–2157, 3545–3549, 3442, 3445, 3901, 3453–3456, 3902–3903, 3459–3461, 3904, 3892, 3905, 3465–3466, 3468, 3894, 3906–3907, 3476, 3897, 3908–3910
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3911–3913, 3332, 3845, 3323–3324, 3914, 3849, 3915, 3852–3854, 3448, 3337, 3855–3858, 3453–3456, 3859, 3916, 3459–3461, 3917–3919, 3465–3466, 3468, 3470, 3920–3921, 3476, 3865, 3922–3924
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3911, 3925, 3332, 3871, 3323–3324, 3926, 3849, 3927, 3852–3854, 3448, 3337, 3855–3858, 3453–3456, 3877, 3916, 3459–3461, 3928, 3918, 3929, 3465–3466, 3468, 3470, 3930–3931, 3476, 3865, 3932–3934
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3844–3845, 3323–3324, 3846–3850, 3451, 3851–3854, 3448, 3337, 3855–3858, 3453–3456, 3859, 3916, 3459–3461, 3917–3919, 3465–3466, 3468, 3470, 3563, 3562, 3476, 3865, 3935–3936, 3923, 3937
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1704, 1690, 2174, 3403–3431, 2138–2139, 3432, 2141–2143, 440, 2144–2148, 3433–3434, 2151–2154, 2156–2159, 3435–3436, 2160, 3442, 3445, 3844, 3871, 3323–3324, 3846, 3872–3874, 3848–3849, 3875, 3345, 3876, 3852–3854, 3448, 3337, 3855–3858, 3453–3456, 3877, 3916, 3459–3461, 3928, 3918, 3929, 3465–3466, 3468, 3470, 3938–3939, 3476, 3865, 3940–3941, 3933, 3942
* `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf` — 430–431, 1149, 1919, 2208–2209, 739–742, 816, 933, 300, 899, 3943, 2222, 2212, 3944–3945, 2213, 1883, 2214, 1885–1887, 2215–2218, 1886, 2219, 2213, 3946, 2214, 3947, 1886–1887
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf` — 430–431, 1149, 1919, 2208–2209, 739–742, 816, 933, 300, 1690, 3948, 2222, 2212, 899, 3943, 3949, 130, 2274, 3950–3952, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 3953, 2213, 3946, 2214, 3947, 1886–1887
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree` — 430–431, 1149, 1919, 2208–2209, 739–742, 816, 1690, 3954, 3948, 2222, 2212, 899, 3943, 3955–3957, 3955–3958, 2268, 3959–3963, 130, 2274, 3950–3951, 3964, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 3965, 2213, 3946, 2214, 3947, 1886–1887, 3966–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 3972–3978, 4050, 3980–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4051–4052, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 4046, 4053, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 4051–4052, 4054–4055, 3229–3232, 4056, 4054–4055, 3229–3232, 4057–4058, 391, 4059, 3958, 2268–2271, 4060
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 1115, 781, 3249, 1116, 3250, 436, 444, 4062
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 436, 444, 4062
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 1115, 781, 3249, 1116, 3250, 4062
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 4062
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 436, 444, 4062–4063
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 1115, 781, 3249, 1116, 3250, 436, 444, 4064
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 436, 444, 4064
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 1115, 781, 3249, 1116, 3250, 4064
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 4064
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 3234–3240, 436, 444, 4064, 4063
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3234–3240, 436, 444, 4064, 3368, 458–464, 3350, 466, 3369, 468, 3370–3371, 4065, 3373–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 3660, 4066–4069, 3662, 4070–4081
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 2690, 4082–4097
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1115, 781, 3226, 1116, 3227, 436, 444, 3365–3368, 458–464, 3350, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1115, 781, 3249, 1116, 3250, 436, 444, 3365–3368, 458–464, 3350, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 1128, 1115, 781, 3248, 3365–3368, 483, 459–464, 3358, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3234–3240, 3365–3368, 483, 459–464, 3358, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4098, 3366, 4099–4100, 3215, 461–464, 3216, 3223, 466, 4101, 468, 3370, 4102–4106, 3356, 4107, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 3365–3368, 3215, 461–464, 3216, 3223, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4108–4109, 3367–3368, 3215, 461–464, 3216, 3223, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4110–4111, 3367–3368, 3215, 461–464, 3216, 3223, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4108, 4112, 3367–3368, 3215, 461–464, 3216, 3223, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4110, 4113, 3367–3368, 3215, 461–464, 3216, 3223, 466, 3369, 468, 3370–3375, 3356, 3376, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3660, 4114, 3366, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 4115, 4081, 3215, 461–464, 3216, 3223, 466, 4116, 468, 3370, 4117–4121, 3356, 4122, 474–478, 475–477, 3218, 3208–3214, 475–477, 481, 481, 3219–3220, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 436, 444, 1115, 781, 3226, 1116, 3227, 3365–3366, 6, 3367–3368, 458–464, 3350, 466, 4123, 468, 4124, 3370, 4125–4128, 3373, 4129–4130, 3356, 4131, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 436, 444, 1115, 781, 3249, 1116, 3250, 3365–3366, 6, 3367–3368, 458–464, 3350, 466, 4123, 468, 4124, 3370, 4125–4128, 3373, 4129–4130, 3356, 4131, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1128, 1115, 781, 3248, 3365–3366, 6, 3367–3368, 483, 459–464, 3358, 466, 4123, 468, 4124, 3370, 4125–4128, 3373, 4129–4130, 3356, 4131, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 3234–3240, 3365–3366, 6, 3367–3368, 483, 459–464, 3358, 466, 4123, 468, 4124, 3370, 4125–4128, 3373, 4129–4130, 3356, 4131, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 436, 444, 3234–3240, 3365–3366, 4063, 6, 3367–3368, 458–464, 3350, 466, 4123, 468, 4124, 3370, 4125–4128, 3373, 4129–4130, 3356, 4131, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 3215, 461–464, 3216, 4134, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1383, 3321, 1385, 3322–3331, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 3185–3186, 2309, 432, 434, 437, 439, 448–450, 3187–3189, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 3215, 461–464, 3216, 4134, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–477, 481, 481, 3219–3220, 3228–3233, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382, 3593–3595, 3333, 3323–3324, 3347, 3326–3328, 3596–3600, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1385, 3332, 3322–3324, 3334–3341, 3633, 3327, 3634–3636, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 1382–1385, 3332, 3322–3324, 3334–3341, 3633, 3327, 3634–3636, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 3050, 3638, 1297, 1382–1383, 3639, 1385, 3332, 3322–3324, 3448, 3335–3341, 3633, 3327, 3640, 3635–3636, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 3370, 4136–4138, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 1115, 781, 3226, 1116, 3227, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3334–3344, 3327, 3345–3346, 436, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3194, 444, 3195–3197, 453, 451, 3198–3200, 4132–4133, 6, 458–464, 4142, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1704, 1690, 3234–3240, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 2126, 2175–2176, 2129–2131, 1297, 3332, 1298–1299, 3333, 3323–3324, 3448, 3335–3341, 3348, 3343–3344, 3327, 3345–3346, 432, 434, 437, 439, 448–450, 2174, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 4132–4133, 6, 483, 459–464, 4143, 466, 4135, 468, 4124, 4136–4137, 4128, 3353, 4139–4140, 3356, 4141, 474–478, 475–476, 479–480, 478, 475–476, 481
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 436, 444, 1115, 781, 3226, 1116, 3227, 4144
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 436, 444, 1128, 1115, 781, 3248, 4144
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 436, 444, 1115, 781, 3249, 1116, 3250, 4144
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 2173, 2097–2109, 3316, 2111, 3317–3319, 2115–2124, 3320, 4061, 2175–2176, 2129–2131, 6, 436, 444, 3234–3240, 4144
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 436, 444, 1115, 781, 3226, 1116, 3227, 4144, 3368, 458–464, 3350, 466, 3369, 468, 3370–3371, 4065, 3373–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 436, 444, 1128, 1115, 781, 3248, 4144, 3368, 458–464, 3350, 466, 3369, 468, 3370–3371, 4065, 3373–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 436, 444, 1115, 781, 3249, 1116, 3250, 4144, 3368, 458–464, 3350, 466, 3369, 468, 3370–3371, 4065, 3373–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1704, 1690, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 3138–3139, 1723–1726, 1862–1863, 3140–3142, 2138–2139, 3190, 2141, 2133, 433, 435, 440, 3191–3197, 453, 451, 3198–3200, 3221–3222, 6, 436, 444, 3234–3240, 4144, 3368, 458–464, 3350, 466, 3369, 468, 3370–3371, 4065, 3373–3375, 3356, 3376, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 2173, 2107–2109, 4145, 3660, 4146, 436, 434, 437, 439, 435, 438, 440, 2133, 442, 4147–4149, 4081, 458–464, 4150, 466, 4151, 468, 4124, 3370, 4152–4154, 4128, 4119, 4155–4156, 3356, 4157–4161, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 3660, 4146, 436, 434, 437, 439, 435, 438, 440, 2133, 442, 4147, 4162–4163, 4081, 458–464, 4150, 466, 4116, 468, 3370, 4117, 4164, 4119–4121, 3356, 4122, 4158–4161, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 3660, 4146, 4165–4166, 3662, 4070–4071, 4167–4168, 4115, 4115, 4081
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 3569, 2085, 2189–2198, 6, 466, 1306, 468, 1314, 2092
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 1704, 1690, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2074, 2076, 2184, 1149, 2185, 2077, 1351, 1322, 2078, 711, 2079–2081, 3568, 2188, 1284, 1387, 1283, 3569, 2085, 2189–2191, 3570–3571, 6, 466, 1306, 468, 1314, 2092
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 1704, 1690, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2074, 2076, 2184, 1149, 2185, 2077, 1351, 1322, 2078, 711, 2079–2081, 3568, 2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2191, 3570–3571, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091–2094
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 1704, 1690, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2074, 2076, 2184, 1149, 2185, 2077, 1351, 1322, 2078, 711, 2079–2081, 3568, 2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2191, 3570–3571, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 1704, 1690, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2074, 2184, 1149, 2185, 2076–2077, 1351, 1322, 2078, 711, 2079–2081, 2186–2188, 1284, 1387, 1283, 1352–1353, 2085, 2189–2198, 1356–1358, 6, 466, 1306, 468, 1313–1314, 2091, 2199–2200, 2171–2172
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1704, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 1329, 3601, 1331–1332, 1303–1308, 475, 1309–1311, 454, 1312, 466, 1306, 468, 1313–1316, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481, 1311, 454, 1312, 466, 1306, 468, 1313–1316, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353, 3604–3605, 3356–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1704, 1297, 1382–1385, 3332, 3322–3324, 3334–3341, 3633, 3327, 3634–3636, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1704, 3050, 3638, 1297, 1382–1383, 3639, 1385, 3332, 3322–3324, 3448, 3335–3341, 3633, 3327, 3640, 3635–3636, 1690, 436, 432, 434, 437, 439, 448–450, 442, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2138, 2141, 2184, 2139, 3242, 2133, 433, 435, 440, 3191–3194, 444, 3243–3244, 453, 451, 3198, 3245–3246, 3151–3152, 6, 458–464, 3247, 466, 3351, 468, 3370, 3352, 3603, 3353–3357, 474–478, 475–476, 479–480, 478, 475–476, 481
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 439–440, 437–438, 2505–2508, 3273–3274, 2529, 2522, 2309, 2133, 2354, 2626, 449–450, 3395, 442, 3290, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2139, 3150–3152, 3157, 3276, 3396, 3276, 4169, 3398–3401, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 442, 3290, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2139, 3150–3152, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 4170, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2139, 3150, 4171–4172, 2194–2197, 4173, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383, 4174
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 1704, 3289, 2311, 434–435, 440, 438, 2133, 442, 3290, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2139, 3150–3152, 3390–3394
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 442, 3290, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 1862–1863, 3140, 2183, 3149, 2139, 3150–3152, 3172, 3176, 3385, 2429, 3386–3388, 2983, 887, 2314, 3389, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383–3384
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 4170, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2139, 3150, 4171–4172, 2194–2197, 4173, 3172, 3176, 3385, 2429, 3386–3388, 2983, 887, 2314, 3389, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383, 4174
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned` — 1704, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2139, 3150, 4171–4172, 2194–2197, 4173
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 4170, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2139, 3150, 4171–4172, 2194–2197, 4173, 2983, 887, 2341, 2314, 2991, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383, 4174
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted` — 1704, 3289, 1477, 2311, 432, 2312, 434–435, 440, 438, 2529, 2522, 2309, 2133, 2354, 2626, 4170, 1598, 1705–1707, 1591, 1708–1712, 1684, 1713–1714, 2179, 1715, 2180, 1716–1717, 2181–2182, 1723–1726, 2183, 2139, 3150, 4171–4172, 2194–2197, 4173, 3172, 3176, 3385, 2429, 3386–3388, 2983, 887, 2314, 3389, 2985, 2992–2994, 2459, 2995, 2987, 2996, 2989–2990, 2997–2998, 2993–2994, 3383, 4174
* `Refine.EndToEnd.V7BindingDischarge.compiled` — 430–431, 1149, 1919, 2208–2209, 739–742, 735, 816, 744–745, 1690, 3948, 2222, 2212, 4175–4177, 3943, 4178, 749, 749, 130, 2274, 3950–3951, 4179, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 4180, 2213, 3946, 2214, 3947, 1886–1887, 3955, 4181–4182, 3961–3963, 130, 2274, 3950–3951, 3964, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 3965, 2213, 3946, 2214, 3947, 1886–1887, 3972–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 3972–3978, 4050, 3980–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4051–4052, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 4046, 4053, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 4051–4052, 4054–4055, 3229–3232, 4183, 4054–4055, 3229–3232, 4184
* `Refine.EndToEnd.V7BindingDischarge.single_digest` — 739–740, 816, 933, 300, 4185–4186
* `Refine.EndToEnd.V7BindingDischarge.single_two_run` — 430–431, 1149, 1919, 2208–2209, 739–742, 735, 816, 744–745, 1690, 3948, 2222, 2212, 4175–4177, 3943, 4178, 933, 300, 4185, 3972–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 3972–3978, 4050, 3980–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4051–4052, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 4046, 4053, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 4051–4052, 4054–4055, 3229–3232, 4187, 4054–4055, 3229–3232, 4188
* `Refine.EndToEnd.V7CheckedCoverage.checked_aggregate` — 430–431, 1149, 1919, 2208–2209, 739–742, 720, 878, 877, 879, 4189, 495–499, 1690, 3954, 3948, 2222, 2212, 4190–4191, 491, 502–516, 4192, 26, 518–519, 4193–4195, 525, 4196–4197
* `Refine.EndToEnd.V7CheckedCoverage.missing_occurrence` — 430–431, 1149, 1919, 2208–2209, 739–742, 720, 878, 877, 879, 1690, 3954, 3948, 2222, 2212, 880, 4198–4200, 881, 887–889, 4201–4202
* `Refine.EndToEnd.V7CheckedDirect.checked_direct` — 430–431, 1149, 1919, 2208–2209, 4203, 1690, 3948, 4204, 2212, 720–722, 495–499, 1092, 4205, 719, 4206–4208, 726–727, 1097–1098, 516, 1099, 26–27, 335, 4209
* `Refine.EndToEnd.V7CheckedDirect.key_bounds` — 956, 4210, 1071, 1068
* `Refine.EndToEnd.V7DirectCompiled.compiled_direct` — 430–431, 1149, 1919, 2208–2209, 4203, 1690, 3948, 4204, 2212, 720–722, 495–499, 1092, 1–3, 717, 4211, 19, 4212, 21, 719, 723–727, 1097–1098, 516, 1099, 26–27, 335, 4213
* `Refine.EndToEnd.V7DirectCompiled.of_opening` — 430–431, 1149, 1919, 2208–2209, 4203, 1690, 3948, 4204, 2212, 933, 300, 4214–4215, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 3953
* `Refine.EndToEnd.V7ExtractedTree.compiled_aggregate` — 430–431, 1149, 1919, 2208–2209, 739–742, 720–722, 495–499, 904, 916, 1690, 3954, 3948, 2222, 2212, 4190–4191, 491, 502–516, 4192, 26, 518–519, 4216, 922–923, 4217, 910, 4218, 4195, 4219, 525, 4220–4224
* `Refine.EndToEnd.V7ExtractedTree.covered_accepted` — 430–431, 1149, 1919, 2208–2209, 739–742, 4225, 4199, 4226
* `Refine.EndToEnd.V7ExtractedTree.of_receipts` — 430–431, 1149, 1919, 2208–2209, 739–742, 1690, 3954, 3948, 2222, 2212, 4199, 816, 4227, 899, 3943, 3955–3957, 3955–3958, 2268, 3959–3963, 130, 2274, 3950–3951, 3964, 2261–2262, 2261, 2263, 2261, 2264, 2261, 2265, 2261, 2266, 3228–3232, 3965, 2213, 3946, 2214, 3947, 1886–1887, 3966–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 3972–3978, 4050, 3980–3982, 1643, 1643, 3983–3990, 3987, 3991–4005, 130, 4006–4007, 3987, 4008–4011, 3985–3987, 3991–3994, 4012–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030–4037, 4034, 4038–4040, 1629, 1663, 4041–4045, 4017–4018, 4008, 4019, 4011, 4020, 3987–3989, 4021, 1423, 4022–4023, 1629, 4024–4027, 3985–3986, 4028, 3985–3986, 4029, 1629, 1663, 4030, 4051–4052, 4038–4040, 1629, 1663, 4041–4042, 1643, 3983, 4034–4037, 4046–4047, 4034–4037, 4046, 4053, 4034–4037, 1629, 4048, 4030, 1629, 4049, 4030, 4051–4052, 4054–4055, 3229–3232, 4056, 4054–4055, 3229–3232, 4057
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 928, 4228–4230
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 4231, 4228
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 4232–4233, 1322–1323, 4234–4248, 3183
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 4249–4252, 1322, 4253, 1386, 4254–4255, 4240, 4256–4265, 3183
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 4266–4268, 3580–3581, 4269, 2256, 4270–4272, 3183
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 4249–4250, 4273–4275, 3580–3581, 4269, 2256, 4270, 4276–4277, 3183
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 4249–4250, 4273–4275, 3580–3581, 4269, 2256, 4270, 4276–4281
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 4282–4284, 4262–4263, 4269, 2256, 4270, 4285, 4272, 4248, 3183
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 4282–4284, 4262–4263, 4269, 2256, 4270, 4285, 4272, 4278, 4286–4287, 4279–4280, 4288, 4248
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 4249–4250, 4273–4274, 4289, 4262–4263, 4269, 2256, 4270, 4290, 4277, 3183
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 4249–4250, 4273–4274, 4289, 4262–4263, 4269, 2256, 4270, 4290, 4277–4280, 4291
* `Refine.StarkVerifier.FixedSource.count` — 1477, 2315, 752–753, 2317, 4292–4294
* `Refine.StarkVerifier.FixedSource.pairs` — 1477, 2315, 752–753, 2317, 4295, 2493, 4293, 4296–4297
* `Refine.StarkVerifier.FixedSource.rows` — 1477, 2315, 752–753, 2317, 2311–2312, 2542, 4298, 2821, 4299, 2480, 4240, 4293, 4300–4305
* `Refine.StarkVerifier.FixedSource.transfer` — 1477, 2315, 752–753, 2317, 4306–4307, 4293, 4308–4309
* `RefineG.Combine.ix_aggr_children_acceptedG_closed` — 2308, 2445, 2470, 2315, 752, 2317–2318, 4310, 2622, 4311, 130, 3091, 4312–4316, 4312, 4317, 4314–4316, 4312, 4317, 3184, 4312–4313, 4318, 4315–4316, 4312, 4319, 4318, 4315–4316, 4312, 4319
* `RefineG.Combine.ix_aggr_children_weakAcceptedG_closed` — 2308, 4320–4321, 2445, 2470, 2315, 752, 2317–2318, 4310, 2622, 4311, 63, 3093, 4322, 4318, 4315–4316, 4312, 4323, 4318, 4315–4316, 4312, 4323, 4318, 4315–4316, 2347–2348, 4324, 1339, 4325, 3095–3097, 4326, 3099
* `RefineG.FixedDispatch.fixed_entry_observedGF` — 1477, 2308, 2445, 2470, 2315, 752, 2316–2318, 2638, 4327
* `RefineG.FixedShard.fixed_parent_observedGF_closed` — 1477, 2308, 197, 2311–2312, 2521, 2313, 2436, 2444, 2443, 2446, 752, 2316–2318, 2803, 4328–4330, 2478, 2460, 2462, 2804, 2576, 2805–2807, 4331, 2808, 4332, 2451, 4333
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 2311, 2429, 2434, 2430, 3402
* `WireBridge.FixedChild.pinned_of_domain` — 2311, 2429, 2434, 2542, 2430, 3402, 4334–4335
* `WireBridge.FixedChild.pinned_of_log23` — 2311, 2429, 2434, 2430, 3402, 4336
* `WireBridge.FixedChild.reject_claim_change` — 2312, 2311, 2429, 2434, 4337–4341
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 4342–4357, 2311, 2429, 2434, 2542, 4358–4360, 4334, 4361–4366
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 4367–4368, 2311, 2429, 2434, 2542, 172, 4369–4377, 4334, 4361, 4378–4379, 4362, 4380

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
[111] open  {m} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[112] open  {vkMeta} : Cryptix.CertiWHIR.Hop3Air.V7VkDigestMeta
[113] open  {d} : Cryptix.CertiFRI.P3.Digest64
[114] open  {out} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[115] open  p1 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv m sys vkMeta
[116] open  p2 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv m sys pre
[117] open  rows : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2ClaimsAt m pre.headers
[118] open  msgs : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt m pre.messages
[119] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape out sys.fri (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll (Cryptix.CertiWHIR.Hop3Air.v7BatchInit (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) d) (Cryptix.CertiFRI.Stark.batchFirstMessage sys pre)).inner.pending.data.toList
[120] open  empty : c.pending = ByteArray.empty
[121] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkBlocks prog = true
[122] open (local)  k : ℕ
[123] open (local)  hk : k < Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.mainCode.length
[124] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkCalls prog = true
[125] open  trap : Cryptix.CertiWHIR.Exec.Hop3Rom.FailTrap prog Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.addresses.failPc
[126] open (local)  hk : k < (Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubChInitFromBytes Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.initPc Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.b2).length
[127] open  {pc} : ℕ
[128] open  {code} : List Cryptix.CertiWHIR.Hop4Air.VmInstr
[129] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.check prog = true
[130] open (local)  i : ℕ
[131] open (local)  hi : i < prog.size
[132] open  {ci} : ℕ
[133] open  {nodeCur} : ℕ
[134] open  {ranked} : ℕ
[135] open  {romB2Start} : ℕ
[136] open  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[137] open  {claimDig} : Cryptix.CertiFRI.P3.Digest64
[138] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkEntry prog = true
[139] open  index : ci < count
[140] open  bound : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[141] open  rank : ranked ≤ ci
[142] open  a : st.pc = 1227
[143] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.Live s.mem romB2Start innerVk claimDig fri count ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 6) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ranked) st
[144] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkChunks prog = true
[145] open  index : p.ci < count
[146] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Ready s.mem start key claim fri count p) st
[147] open  {rank} : ℕ
[148] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkDecoder prog = true
[149] open  bound : rank ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[150] open  a : st.pc = 3588
[151] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 6) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat rank) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)) st
[152] open  {cursor} : ℕ
[153] open  {pref} : ℕ
[154] open  {argStart} : ℕ
[155] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkLookups prog = true
[156] open  small : ci < Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[157] open  limit : pref ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[158] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[159] open  room : argStart ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLkpArgs
[160] open  a : st.pc = 2562
[161] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_PREF) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ pref ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 4) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 5) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ argStart) st
[162] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkNodes prog = true
[163] open  span : nodeCur + h.nodeLenRaw.toNat ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[164] open  cap : n ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxConsts
[165] open  a : st.pc = 1791
[166] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.t✝ 2) = Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.cell✝ n) st
[167] open  base : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[168] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)) st
[169] open  a : st.pc = 1160
[170] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem start key claim fri) st
[171] open  {group} : ℕ
[172] open  {len} : ℕ
[173] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkWidths prog = true
[174] open  span : cursor + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[175] open  pos : 1 ≤ group
[176] open  lim : group ≤ 8
[177] open  bounded : len ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[178] open  a : st.pc = 2847
[179] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 10) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ len ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_GSIZE) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ group ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ count) st
[180] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkZeros prog = true
[181] open  span : nodeCur + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[182] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxZeros
[183] open  a : st.pc = 2359
[184] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 3) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ count ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.Degrees s.mem nodeCur count) st
[185] open  {off} : ℕ
[186] open  {maxDeg} : ℕ
[187] open  hu : user < 1024
[188] open  hd : maxDeg < 1024
[189] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri) st
[190] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinned prog = true
[191] open (local)  fuel : ℕ
[192] open (local)  st : Cryptix.CertiWHIR.Hop4Air.VmState
[193] open (local)  a : st.pc = 7263
[194] open (local)  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri c.inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[195] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[196] open  {s} : Cryptix.CertiWHIR.Hop4Air.VmState
[197] open  {fuel} : ℕ
[198] open  pc : s.pc = 7482
[199] open  obs : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Observed tape m s.mem sys pre c z0 sp pins
[200] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 99320) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[201] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[202] open (local)  a : ℕ
[203] open (local)  a : (fun a => Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.frame sp a ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.frame a) a
[204] open  ready : Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h
[205] open  num : s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)
[206] open  pc : s.pc = 1791
[207] open  run : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[208] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessages prog = true
[209] open  lo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[210] open  hi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[211] open  len : 72 + (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages < 2 ^ 32
[212] open  a : st.pc = 7138
[213] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.nMsgs = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat pre.messages.size) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt s.mem pre.messages ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[214] open  {c} : ℕ
[215] open  {v} : ℕ
[216] open  {seen} : List UInt8
[217] open  {xs} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[218] open  {j} : ℕ
[219] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkClaimRows prog = true
[220] open  cb : c + xs.size ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaims
[221] open  vb : v + (List.flatMap Array.toList xs.toList).length ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaimVals
[222] open  len : 72 + seen.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs < 2 ^ 32
[223] open  a : st.pc = 7017
[224] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 0) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat j) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat xs.size) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 3) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat c) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 4) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat 0) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt s.mem c v xs ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem fri seen ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[225] open  {next} : Cryptix.CertiFRI.P3.V7.V7Challenger
[226] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinnedMessage prog = true
[227] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some z0)
[228] open  a : st.pc = 7263
[229] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 63128) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[230] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[231] open  hi : sp + 9 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[232] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[233] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some x)
[234] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[235] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkFirst prog = true
[236] open  hi : sp + 8 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[237] open  a : st.pc = 3624
[238] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[239] open  sample : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[240] open  spLo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[241] open  spHi : sp + 6 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[242] open  a : st.pc = Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.start
[243] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[244] open  spHi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[245] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 140000) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[246] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkShape prog = true
[247] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[248] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkVkAuth prog = true
[249] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[250] open  h : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord tape sys pre d m next
[251] open  {w} : UInt64
[252] open  hi : sp + 1 < 42
[253] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 24633 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.sampleBase
[254] open  draw : c.sampleU64 = (next, w)
[255] open  a : st.pc = 24648
[256] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat (sp + 1)) ∧ s.mem sp = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat ret) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.RET0 = Cryptix.CertiWHIR.Exec.Hop3Rom.u64AsWordCell w) st
[257] open  {Inv} : (ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5) → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop
[258] open  {value} : Option Cryptix.CertiFRI.P3.Goldilocks
[259] open  stable : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStable Inv
[260] open  word : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStep prog pubIo memSize tape Inv
[261] open  hi : sp + 8 < 42
[262] open  cap : c.squeezeCtr.toNat + n < Cryptix.CertiFRI.P3.Goldilocks.order
[263] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c = (next, value)
[264] open  a : st.pc = 24633
[265] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.stack✝ s.mem sp ∧ Inv s.mem c ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.handle✝ s.mem + 52 * n) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[266] open  {dst} : ℕ
[267] open  dest : dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.BLK_W + 1 ∨ dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CH_WORDS
[268] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 21561 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.readState
[269] open  a : st.pc = 21561
[270] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ tape.b2Table (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0).c0.toNat = d ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat dst)) st
[271] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[272] open  pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[273] open  d : Cryptix.CertiFRI.P3.Digest64
[274] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[275] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[276] open  p : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First m start key claim fri count h xs n zs user ls last
[277] open  keep : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.frame m u
[278] open  fit : Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5 ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxWidth
[279] open  checks : Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.CheckedColumns u 0 xs.size (Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5)
[280] open  tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[281] open  preset : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[282] open  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[283] open  {D} : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[284] open  {dag4b} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[285] open  {dag4a} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[286] open  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[287] open  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[288] open  {env4b} : ByteArray
[289] open  hStatic4b : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag4b = true
[290] open  hStatic4a : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag4a = true
[291] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4ProdParams preset Cryptix.CertiWHIR.WhirMode.zk) innerVk claim hop3Vk env4b (some hop4aVk) = true
[292] open  hcfgValid : hop3Cfg.isValid = true
[293] open  hSem4b : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag4b (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs
[294] open  hSem4a : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag4a hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[295] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 2 (Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatchInitialClaimM (Cryptix.CertiWHIR.Exec.TraceExtract.macroRowToModel wit.wCur) (Cryptix.CertiWHIR.Exec.TraceExtract.shiftInToModel wit.wShift) wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel wit.gammaSh.toModel) t_i
[296] open (local)  c : Fin 20
[297] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 5 (wit.lamNum.toModel * wit.vNum.toModel + wit.lamDen.toModel * wit.vDen.toModel) t_i
[298] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig
[299] open  {p} : Cryptix.CertiWHIR.WhirParams
[300] open  {env} : ByteArray
[301] open  concrete : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle cfg p innerVk claim hop3Vk env = true
[302] open  rejected : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg p innerVk claim hop3Vk env = false
[303] open  {ctx4b} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[304] open  hctx4b : ctx4b.OK
[305] open  hmLe : ctx4b.p.logNumRows ≤ 27
[306] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx4b.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true
[307] open  hExtract4a : ∀ (hop4aEnv : ByteArray), Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true → Nonempty (Cryptix.CertiWHIR.Exec.TraceExtract.ChronWhirVerAirTrace (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) dag4a)
[308] open  {tier} : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[309] open  {preset} : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[310] open  {dag} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[311] open  {regs} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[312] open  {vk} : Cryptix.CertiFRI.P3.Digest64
[313] open  {h3} : Cryptix.CertiFRI.P3.Digest64
[314] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag = true
[315] open  hs : Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag regs
[316] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) vk claim h3 regs
[317] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift dag = true
[318] open  {ctx} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[319] open  hctx : ctx.OK
[320] open  hmLe : ctx.p.logNumRows ≤ 27
[321] open  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[322] open  hStatic : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[323] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[324] open  hSem : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[325] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[326] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[327] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) vk claim regs
[328] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[329] open  {W_aux} : Type u_1
[330] open  evalPointArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[331] open  targetsArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[332] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[333] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[334] open  hNv : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv
[335] open  hN : Q + Nv ≤ 2 ^ 128
[336] open  proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux → ByteArray
[337] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[338] open (local)  s : Cryptix.CertiFRI.Qrom.COState (Cryptix.CertiFRI.Qrom.VerState Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY W_aux Nv) Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY
[339] open (local)  a : Forge s
[340] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShB8Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[341] open (local)  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[342] open (local)  a : d.isWhir = true
[343] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[344] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[345] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[346] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[347] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[348] open  em : Cryptix.CertiWHIR.ExtraMaskOpening
[349] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[350] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25M24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[351] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[352] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25ZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[353] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[354] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[355] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JM24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[356] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JTransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[357] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4V7JZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[358] open  {RestView} : Type u_1
[359] open  [inst] : Fintype RestView
[360] open  {N_RO} : ℕ
[361] open  {Row} : Type
[362] open  {Digest} : Type
[363] open  [inst] : DecidableEq Row
[364] open  [inst] : DecidableEq Digest
[365] open  [inst] : Fintype Digest
[366] open  [inst] : Nonempty Digest
[367] open  hN : N_RO ≤ 2 ^ 128
[368] open  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[369] open  {xs} : Fin 513 → Cryptix.CertiFRI.P3.GoldilocksField
[370] open  hxs : Function.Injective xs
[371] open  hnz : ∀ (i : Fin 513), xs i ≠ 0
[372] open  {xsHalf} : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[373] open  hxsH : Function.Injective xsHalf
[374] open  hnzH : ∀ (i : Fin 256), xsHalf i ≠ 0
[375] open  hanti : ∀ (i j : Fin 256), xsHalf i ≠ -xsHalf j
[376] open  wTarget : Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[377] open  hwLo : ∀ (j : Fin (2 * 2 ^ 22)), 2 ^ 22 ≤ ↑j → wTarget j = 0
[378] open  tW : Cryptix.CertiFRI.P3.Fp5Model
[379] open  γ : Cryptix.CertiFRI.P3.Fp5Model
[380] open  htW : tW = ∑ c, γ ^ ↑c * ∑ a, wTarget ⟨↑a, ⋯⟩ * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[381] open  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[382] open  hρ : ρ ≠ 0
[383] open  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[384] open  depth : ℕ
[385] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[386] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[387] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[388] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[389] open (local)  evalPoint : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[390] open (local)  targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[391] open (local)  proof : ByteArray
[392] open (local)  a : Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true
[393] open (local)  f : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[394] open (local)  r : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[395] open (local)  z : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[396] open (local)  y : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[397] open  {xs} : Fin 505 → Cryptix.CertiFRI.P3.GoldilocksField
[398] open  hnz : ∀ (i : Fin 505), xs i ≠ 0
[399] open  {xsHalf} : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[400] open  hnzH : ∀ (i : Fin 252), xsHalf i ≠ 0
[401] open  hanti : ∀ (i j : Fin 252), xsHalf i ≠ -xsHalf j
[402] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[403] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[404] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[405] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[406] open (local)  y : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[407] open  {S} : ℕ
[408] open  hSb : S ≤ 2 ^ 11
[409] open  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[410] open  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[411] open  hnz : ∀ (i : Fin 520), xs i ≠ 0
[412] open  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[413] open  hmsb : msbCoord ≠ 0
[414] open  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[415] open  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[416] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[417] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[418] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[419] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[420] open (local)  em : Cryptix.CertiWHIR.ExtraMaskOpening
[421] open (local)  root0 : Cryptix.CertiFRI.P3.Digest64
[422] open (local)  maskTarget : Cryptix.CertiFRI.P3.GoldilocksExt5
[423] open (local)  a : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith Cryptix.CertiWHIR.blake2bWhirOracle p evalPoint targets (some em) proof = some (root0, maskTarget)
[424] open (local)  evalPoint : Fin 23 → Cryptix.CertiFRI.P3.Fp5Model
[425] open (local)  a : Cryptix.CertiWHIR.WhirZkWithWeight.SuffixKerSurj Cryptix.CertiFRI.P3.Fp5Model.embedHom hSN xs (Cryptix.CertiWHIR.WhirZkWithWeight.eqWeights evalPoint)
[426] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[427] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[428] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[429] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[430] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[431] open  {entry} : String
[432] open  {vkA} : ByteArray
[433] open  {vkV} : ByteArray
[434] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[435] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[436] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[437] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[438] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[439] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[440] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[441] open  {idx} : ℕ
[442] open  {rowCap} : ℕ
[443] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[444] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[445] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[446] open  {Qsem} : Ix.Cert.IxVMBridge.Digest16 → Ix.Cert.IxVMBridge.Digest16 → Prop
[447] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest16), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[448] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[449] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[450] open  hsA : kA.toPinnedSystem = some sysA
[451] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[452] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[453] open  hsV : kV.toPinnedSystem = some sysV
[454] open (local)  claimsBytes : ByteArray
[455] open (local)  proofBytes : ByteArray
[456] open (local)  maxLogDeg? : Option ℕ
[457] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[458] open (local)  preparedA : Aiur.Modules.Prepared progA
[459] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[460] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[461] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[462] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[463] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[464] open (local)  κ : ℕ → ℕ → ℝ
[465] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[466] open (local)  A : Type
[467] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[468] open (local)  Q : ℕ
[469] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[470] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[471] open (local)  a : Class A adv root
[472] open (local)  W : Bool → ℕ
[473] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[474] open (local)  d : ℕ
[475] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[476] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[477] open (local)  a : Valid l n
[478] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[479] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[480] open (local)  a : R.Good l n
[481] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[482] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[483] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[484] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[485] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[486] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[487] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[488] open  h : Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true
[489] open  {Msg} : Type u_1
[490] open  {Chal} : ℕ → Type u_2
[491] open  [inst] : (i : ℕ) → Fintype (Chal i)
[492] open  {X} : Type u_3
[493] open  {W} : Type u_4
[494] open  {Y} : Type u_5
[495] open  [inst] : Fintype X
[496] open  [inst] : DecidableEq X
[497] open  [inst] : Fintype W
[498] open  [inst] : Fintype Y
[499] open  [inst] : Nonempty Y
[500] open  {Node} : Type
[501] open  {Witness} : Type
[502] open  {r} : ℕ
[503] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[504] open  {ε} : ℕ → ℝ
[505] open  {ε_rbr} : ℝ
[506] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[507] open  hε : ∀ i < r, ε i ≤ ε_rbr
[508] open  hε0 : 0 ≤ ε_rbr
[509] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[510] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[511] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[512] open  extractChal : (i : ℕ) → Y → Chal i
[513] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[514] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[515] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[516] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[517] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[518] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[519] open  hN : Q + bq.total ≤ 2 ^ 128
[520] open  extractNode : (X → Option Y) → Node → Option Witness
[521] open  childrenOf : (X → Option Y) → Node → List Node
[522] open  queriesOf : Node → List (X × Y)
[523] open  ValidW : Witness → Prop
[524] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[525] open  d : ℕ
[526] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[527] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[528] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[529] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ¬ValidW w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬doomed i t
[530] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[531] open  {expectedInnerVkDigest64} : ByteArray
[532] open  {claimsBytes} : ByteArray
[533] open  {envelope} : ByteArray
[534] open  {hdr} : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[535] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = Except.ok hdr
[536] open  hzkF : hdr.zk = false
[537] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[538] open (local)  hi : i < cfg.phaseTable.size
[539] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[540] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[541] open (local)  D : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[542] open (local)  res : Ix.Cert.Whir.BoundVerifier.VerifiedWhirV2Envelope
[543] open (local)  a : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With (Ix.Cert.Whir.BoundVerifierSound.qromWhirVerHop4Backend D) expectedInnerVkDigest64 claimsBytes envelope = Except.ok res
[544] open (local)  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[545] open (local)  hop3Cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[546] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag
[547] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag 16 349
[548] open (local)  a : cfg.dagLen = dag.size
[549] open (local)  a : cfg.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag
[550] open (local)  hi : i < dag.size
[551] open (local)  a : hop3Cfg.isValid = true
[552] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs
[553] open (local)  a : i < 8
[554] open (local)  j : ℕ
[555] open (local)  a : j < 7
[556] open (local)  viaBridge : Bool
[557] open (local)  t : Ix.Cert.Whir.Hop3Tier
[558] open (local)  p : Ix.Cert.Whir.Hop4Preset
[559] open (local)  hi : i < c.phaseTable.size
[560] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[561] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[562] open  hzkT : hdr.zk = true
[563] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[564] open (local)  a : hdr.viaM24Bridge = false
[565] open (local)  a : hdr.viaM24Bridge = true
[566] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs
[567] open (local)  hi : i < cfg4a.phaseTable.size
[568] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[569] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[570] open (local)  D4a : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[571] open (local)  dag4a : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[572] open (local)  hop4aEnv : ByteArray
[573] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag4a
[574] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag4a 16 349
[575] open (local)  a : cfg4a.dagLen = dag4a.size
[576] open (local)  a : cfg4a.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag4a
[577] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D4a) cfg4a p4a vkC clC h3C hop4aEnv = true
[578] open (local)  hi : i < dag4a.size
[579] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs
[580] open (local)  {W_aux4a} : Type
[581] open (local)  [inst] : Fintype W_aux4a
[582] open (local)  eval4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[583] open (local)  targets4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[584] open (local)  {advU4a} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[585] open (local)  _hAdvU4a : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU4a k)
[586] open (local)  {ψ04a} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[587] open (local)  _hψ04a : Cryptix.CertiFRI.Qrom.IsUnitState ψ04a
[588] open (local)  {Q4a} : ℕ
[589] open (local)  {Nv4a} : ℕ
[590] open (local)  _hNv4a : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv4a
[591] open (local)  _hN4a : Q4a + Nv4a ≤ 2 ^ 128
[592] open (local)  proofOf4a : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a → ByteArray
[593] open (local)  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Aggr.RelativizedQrom.hop4aM24QromCtxForPreset hdr.preset eval4a targets4a) fun s => proofOf4a (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[594] open (local)  {RestView} : Type
[595] open (local)  [inst] : Fintype RestView
[596] open (local)  {S} : ℕ
[597] open (local)  {N_RO} : ℕ
[598] open (local)  {Row} : Type
[599] open (local)  {Digest} : Type
[600] open (local)  [inst] : DecidableEq Row
[601] open (local)  [inst] : DecidableEq Digest
[602] open (local)  [inst] : Fintype Digest
[603] open (local)  [inst] : Nonempty Digest
[604] open (local)  hSb : S ≤ 2 ^ 11
[605] open (local)  _hN_RO : N_RO ≤ 2 ^ 128
[606] open (local)  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[607] open (local)  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[608] open (local)  _hxs : Function.Injective xs
[609] open (local)  _hnz : ∀ (i : Fin 520), xs i ≠ 0
[610] open (local)  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[611] open (local)  _hmsb : msbCoord ≠ 0
[612] open (local)  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[613] open (local)  γ : Cryptix.CertiFRI.P3.Fp5Model
[614] open (local)  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[615] open (local)  _hρ : ρ ≠ 0
[616] open (local)  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[617] open (local)  depth : ℕ
[618] open (local)  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[619] open (local)  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[620] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[621] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[622] open (local)  wEval : Fin (2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model
[623] open (local)  targets : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model
[624] open (local)  _htargets : ∀ (c : Fin 20), targets c = ∑ a, wEval a * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[625] open (local)  d1 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[626] open (local)  d2 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[627] open (local)  a : d1.isV7 = true
[628] open (local)  a : d2.isV7Zk = true
[629] open (local)  {nRo} : ℕ
[630] open (local)  {unopened} : ℕ
[631] open (local)  a : nRo ≤ 2 ^ 128
[632] open (local)  a : unopened ≤ 2 ^ 64
[633] open (local)  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[634] open (local)  {L_total} : ℕ
[635] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[636] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[637] open (local)  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[638] open (local)  _hch : ch.Ok
[639] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[640] open (local)  opened : Finset (Fin L_total)
[641] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[642] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[643] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[644] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[645] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[646] open (local)  logTraceHeight : ℕ
[647] open (local)  _hlogN : 13 ≤ logTraceHeight
[648] open (local)  arities : List ℕ
[649] open (local)  numMainCols : ℕ
[650] open (local)  numLogupCols : ℕ
[651] open (local)  numCircuits : ℕ
[652] open (local)  halfQuotientSlices : ℕ
[653] open (local)  randomizerWidth : ℕ
[654] open (local)  hq1 : 1 ≤ halfQuotientSlices
[655] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[656] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[657] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[658] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[659] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[660] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[661] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[662] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[663] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[664] open (local)  a : N_RO ≤ 2 ^ 128
[665] open (local)  a : L_total ≤ 2 ^ 29
[666] open (local)  _hlogN : 12 ≤ logTraceHeight
[667] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[668] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[669] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[670] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[671] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[672] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[673] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[674] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[675] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[676] open (local)  _hN : N_RO ≤ 2 ^ 128
[677] open (local)  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[678] open (local)  {xs} : Fin 504 → Cryptix.CertiFRI.P3.GoldilocksField
[679] open (local)  _hnz : ∀ (i : Fin 504), xs i ≠ 0
[680] open (local)  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[681] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[682] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[683] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[684] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[685] open (local)  evalPoint : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[686] open (local)  wEval : Fin (2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[687] open (local)  {xs} : Fin 512 → Cryptix.CertiFRI.P3.GoldilocksField
[688] open (local)  _hnz : ∀ (i : Fin 512), xs i ≠ 0
[689] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[690] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[691] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[692] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[693] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[694] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[695] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[696] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[697] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[698] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[699] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[700] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[701] open  {Msg} : Type
[702] open  {Chal} : ℕ → Type
[703] open  {X} : Type
[704] open  {W} : Type
[705] open  {Y} : Type
[706] open  hExtract : ∀ (i : ℕ) (P : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE P e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => P (extractChal i y)) e
[707] open  {VU} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[708] open  hVU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)
[709] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU
[710] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true
[711] open  {vkBytes} : ByteArray
[712] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = Except.ok ()
[713] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7Key
[714] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes = some k
[715] open  {pb} : Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof
[716] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb
[717] open  V : Cryptix.CertiFRI.Exec.Stark.Variant Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64
[718] open  hslots : k.sys.fri.numQueries + 1 ≤ slots
[719] open  r : ℕ
[720] open  {X} : Type u_1
[721] open  {W} : Type u_2
[722] open  {Y} : Type u_3
[723] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[724] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width
[725] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[726] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[727] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[728] open  {V_u} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[729] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V_u x u)
[730] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[731] open  Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[732] open  [inst] : DecidablePred Forge
[733] open  hForge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Forge s → Cryptix.CertiFRI.Qrom.DbHasFlip r (Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨ Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2
[734] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = Except.ok ()
[735] open  {a} : Ix.Cert.Aggr.V7Child.BindingDischarge.Subject
[736] open  {before} : ByteArray
[737] open  {after} : ByteArray
[738] open  matchOk : Ix.Cert.Aggr.V7Child.BindingDischarge.matchesStatements a before after = true
[739] open  {s} : Ix.Cert.Aggr.V7Child.Checked
[740] open  {k} : Ix.Cert.Aggr.V7Child.WrapKeys
[741] open  {zk} : Bool
[742] open  {zkKey} : ByteArray
[743] open  {left} : Ix.Cert.Aggr.V7Child.ReceiptTree
[744] open  {rhs} : ByteArray
[745] open  {r} : Ix.Cert.Aggr.V7Child.EntryReceipt
[746] open  source : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[747] open  entry : r.observed s k
[748] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a left rhs r = true
[749] open (local)  i : Fin 16
[750] open  ok : a.wellFormed = true
[751] open (local)  assumed : Bool
[752] open  {h} : Aiur.Heap MultiStark.F
[753] open  {h'} : Aiur.Heap MultiStark.F
[754] open  {spec} : Ix.Cert.Aggr.V7Child.Val
[755] open  {binding} : Ix.Cert.Aggr.V7Child.Val
[756] open  {ax} : Ix.Cert.Aggr.V7Child.Val
[757] open  {validator} : Ix.Cert.Aggr.V7Child.Val
[758] open  {cls} : Ix.Cert.Aggr.V7Child.Val
[759] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.classOf s (Aiur.Value.tuple [spec, binding, ax, validator]) cls h h'
[760] open  {bytes} : Ix.Cert.Aggr.V7Child.Val
[761] open  {root} : Ix.Cert.Aggr.V7Child.Val
[762] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog s bytes root h h'
[763] open  {axioms} : Ix.Cert.Aggr.V7Child.Val
[764] open  {asm} : Ix.Cert.Aggr.V7Child.Val
[765] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[766] open  {digest} : Ix.Cert.Aggr.V7Child.Val
[767] open  {leaves} : Ix.Cert.Aggr.V7Child.Val
[768] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[769] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.part s digest leaves h h'
[770] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.preimage s digest bytes h h'
[771] open  {os} : Ix.Cert.Aggr.V7Child.Val
[772] open  {ob} : Ix.Cert.Aggr.V7Child.Val
[773] open  {ox} : Ix.Cert.Aggr.V7Child.Val
[774] open  {ov} : Ix.Cert.Aggr.V7Child.Val
[775] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase s (Aiur.Value.tuple [spec, binding, ax, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[776] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.tree s root leaves h h'
[777] open  {l} : Ix.Cert.Aggr.V7Child.PairChild
[778] open  {b} : Ix.Cert.Aggr.V7Child.PairChild
[779] open  {bind} : Ix.Cert.Aggr.ClaimsBindingV7
[780] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[781] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[782] open  {Valid} : Address → (Address → Prop) → Address → Prop
[783] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b true
[784] open  a : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[785] open  d : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[786] open  ha : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) a.statement
[787] open  hd : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) d.statement
[788] open  ta : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim a.statement
[789] open  td : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim d.statement
[790] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.catalogStmt fun m => a.members m ∨ d.members m)
[791] open  rule : Ix.Cert.Aggr.V7Child.CatalogDerivation.LeafStep sem Valid
[792] open (local)  role : Address
[793] open (local)  S : Address → Prop
[794] open (local)  Ax : Address → Prop
[795] open (local)  a : a.members (role, S, Ax) ∨ d.members (role, S, Ax)
[796] open (local)  x : Address
[797] open (local)  a : S x
[798] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b false
[799] open  {modeL} : Aggr.ValidatorMode Address
[800] open  {modeR} : Aggr.ValidatorMode Address
[801] open  {klass} : Address
[802] open  {SL} : Address → Prop
[803] open  {SR} : Address → Prop
[804] open  {AxL} : Address → Prop
[805] open  {AxR} : Address → Prop
[806] open  dl : modeL.isBindingDischarged = true
[807] open  dr : modeR.isBindingDischarged = true
[808] open  cl : modeL = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeL.bindingOf klass
[809] open  cr : modeR = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeR.bindingOf klass
[810] open  hl : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[811] open  hr : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[812] open  tl : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[813] open  tr : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[814] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.literalClass klass) (fun x => SL x ∨ SR x) (fun x => False) (fun x => AxL x ∨ AxR x) (fun x => False) fun x => False)
[815] open (local)  a : SL x ∨ SR x
[816] open  {t} : Ix.Cert.Aggr.V7Child.ReceiptTree
[817] open  checked : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[818] open  {S} : Address → Prop
[819] open  {Ax} : Address → Prop
[820] open  left : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[821] open  right : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k (Ix.Cert.Aggr.V7Child.PairChild.leaf a.role rhs)) (Aggr.AggrNodeStmt.bindingStmt a.binding)
[822] open  child : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[823] open  valid : sem.BindingValid a.binding
[824] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.validated a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[825] open  {catalog} : Bool
[826] open  h : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b catalog
[827] open  dispatch : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[828] open  body : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[829] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k r.calls = true
[830] open  rows : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls l.envelope b.envelope = true
[831] open  left : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k l
[832] open  right : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k b
[833] open  terminal : Ix.Cert.Aggr.V7Child.CatalogReceipt.rootOk k zkKey zk r
[834] open  ok : Ix.Cert.Aggr.V7Child.DischargeChecks.context s (Aiur.Value.tuple [spec, binding, axioms, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[835] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding s bytes spec binding h h'
[836] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[837] open  loaded : Ix.Cert.Aggr.V7Child.DischargeChecks.preimage s digest bytes h h'
[838] open  {vm} : Ix.Cert.Aggr.V7Child.Val
[839] open  {self} : Ix.Cert.Aggr.V7Child.Val
[840] open  {r} : Ix.Cert.Aggr.V7Child.Val
[841] open  {cs} : Ix.Cert.Aggr.V7Child.Calls
[842] open  {out} : Ix.Cert.IxVMBridge.Digest16
[843] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Links.program = true
[844] open  one : Ix.Cert.Aggr.V7Child.linkOne s.src = true
[845] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_dynamic_link" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[846] open  {calls} : Ix.Cert.Aggr.V7Child.Calls
[847] open  helpers : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[848] open  left : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k l) (Ix.Cert.Aggr.V7Child.PairChild.wire k l) l.envelope = Except.ok ()
[849] open  right : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[850] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls l.envelope b.envelope = true
[851] open  sub : List.Sublist cs calls
[852] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_eval" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[853] open  {p} : Ix.Cert.Aggr.V7Child.EntryReceipt
[854] open  dispatchOk : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[855] open  entry : p.observed s k
[856] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dynamicLink
[857] open  terminal : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) p.statement) p.envelope = Except.ok ()
[858] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dischargeEval
[859] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies p.calls l.envelope b.envelope = true
[860] open  {kind} : MultiStark.F
[861] open  {child} : ByteArray
[862] open  {statement} : ByteArray
[863] open  run : Ix.Cert.Aggr.V7Child.ObservedEntry s k kind child statement
[864] open  {c} : Ix.Cert.Aggr.V7Child.PairChild
[865] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[866] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Ranges.program = true
[867] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_join" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[868] open  variant : Ix.Cert.Aggr.V7Child.RangeChecks.Variant s
[869] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_leaf" [vm, self, IxVM.Refinement.digestValue out] h r h' cs
[870] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_output_range_v7" [IxVM.Refinement.digestValue out] h r h' cs
[871] open  checked : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[872] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_root" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[873] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeJoin
[874] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeLeaf
[875] open  valid : Ix.Cert.Aggr.V7Child.canonicalDecoders p.calls = true
[876] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeRoot
[877] open  {A} : Type
[878] open  {Y} : Type u_2
[879] open  [inst] : DecidableEq Y
[880] open  {p} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[881] open  {db} : X → Option Y
[882] open  {n} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A
[883] open  {w} : Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[884] open  read : p.read db n = some w
[885] open  {vm} : ByteArray → Prop
[886] open  {budget} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[887] open  {d} : ℕ
[888] open  {qs} : List (X × Y)
[889] open  {credit} : ℕ
[890] open  passed : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries budget db n d = some (qs, credit)
[891] open  valid : ∀ (m : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children n m → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm m.mode (p.layer m)
[892] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree (Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer)
[893] open  full : Ix.Cert.Aggr.V7Child.ReceiptTree.Full p.children n d
[894] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen p.read p.next db n d = some rose
[895] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Valid s k zkKey vm) rose
[896] open  {run} : ByteArray → Prop
[897] open  {x} : Ix.Cert.Aggr.V7Child.ReceiptTree
[898] open  source : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[899] open  ok : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey zk t = true
[900] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k run t
[901] open  {p} : List ℕ
[902] open  found : t.atPath p = some x
[903] open  t : Ix.Cert.Aggr.V7Child.ReceiptTree
[904] open  {N} : Type
[905] open  {read} : (X → Option Y) → N → Option W
[906] open  {next} : (X → Option Y) → N → List N
[907] open  {valid} : W → Prop
[908] open  {n} : N
[909] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree W
[910] open  key : N → Bool × Ix.Cert.Aggr.V7Child.PairChild
[911] open  project : W → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[912] open  localOk : ∀ (i : N) (w : W), read db i = some w → valid w → (project w).output = (key i).2 ∧ List.map key (next db i) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm (key i).1 (project w)
[913] open  depth : Ix.Cert.Aggr.V7Child.ReceiptTree.Full (next db) n d
[914] open  extracted : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[915] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid valid rose
[916] open  {T} : Type
[917] open  {read} : (X → Option Y) → N → Option T
[918] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree T
[919] open  {valid} : T → Prop
[920] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[921] open  localOk : ∀ (m : N), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached (next db) n m → ∀ (w : T), read db m = some w → valid w
[922] open  next : (X → Option Y) → N → List N
[923] open  queries : N → List (X × Y)
[924] open  budget : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[925] open  db : X → Option Y
[926] open  n : N
[927] open  {mode} : Bool
[928] open  {key} : ByteArray
[929] open  {wire} : ByteArray
[930] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[931] open  {leafEnv} : ByteArray
[932] open  {rootEnv} : ByteArray
[933] open  {claim} : Ix.Claim
[934] open  path : Ix.Cert.Aggr.V7Child.WrapTrace s k leafEnv n statement
[935] open  leafOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false k.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim) leafEnv = Except.ok ()
[936] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[937] open  {k} : Ix.Cert.Aggr.V7Child.Val
[938] open  {vmVk} : Ix.Cert.Aggr.V7Child.Val
[939] open  {selfVk} : Ix.Cert.Aggr.V7Child.Val
[940] open  {slot} : MultiStark.F
[941] open  {vi} : ℕ
[942] open  {ai} : ℕ
[943] open  {allowed} : Ix.Cert.IxVMBridge.Digest16
[944] open  canon : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[945] open  sub : ∀ c ∈ cs, c ∈ calls
[946] open  child : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k, Aiur.Value.field slot, vmVk, selfVk, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h r h' cs
[947] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[948] open  entry : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) MultiStark.aggregateV7Entry [IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 statement))] [] (Aiur.Value.tuple []) h calls
[949] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k calls = true
[950] open  {left} : Ix.Cert.Aggr.V7Child.PairChild
[951] open  {right} : Ix.Cert.Aggr.V7Child.PairChild
[952] open  leftOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left) (Ix.Cert.Aggr.V7Child.PairChild.wire k left) left.envelope = Except.ok ()
[953] open  rightOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right) (Ix.Cert.Aggr.V7Child.PairChild.wire k right) right.envelope = Except.ok ()
[954] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left.envelope right.envelope = true
[955] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.catalogName catalog) [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[956] open  {vk} : ByteArray
[957] open  {key} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[958] open  ok : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some key
[959] open  {xs} : List MultiStark.F
[960] open  {v} : Ix.Cert.Aggr.V7Child.Val
[961] open  ok : Ix.Cert.Aggr.V7Child.decoderWords h v = some xs
[962] open  identity : Ix.Cert.Aggr.V7Child.dischargeIdentity k calls = true
[963] open  {kind} : Aggr.ChildKind
[964] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Discharge.program = true
[965] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_binding" [Ix.Cert.Aggr.V7Child.natV kind.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[966] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk wire env = Except.ok ()
[967] open  {vmAddr} : Ix.Cert.Aggr.V7Child.Val
[968] open  {selfAddr} : Ix.Cert.Aggr.V7Child.Val
[969] open  {vmKey} : ByteArray
[970] open  {selfKey} : ByteArray
[971] open  {childEnv} : ByteArray
[972] open  {vmIdx} : ℕ
[973] open  {aggrIdx} : ℕ
[974] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = Except.ok ()
[975] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = Except.ok ()
[976] open  wire : Ix.Cert.Aggr.V7Child.carriesBody cs childEnv = true
[977] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[978] open  {ctx} : Ix.Cert.Aggr.V7Child.Checked
[979] open  ok : Ix.Cert.Aggr.V7Child.linkOne ctx.src = true
[980] open  {left'} : Ix.Cert.Aggr.V7Child.PairChild
[981] open  {right'} : Ix.Cert.Aggr.V7Child.PairChild
[982] open  leftOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left') (Ix.Cert.Aggr.V7Child.PairChild.wire k left') left'.envelope = Except.ok ()
[983] open  rightOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right') (Ix.Cert.Aggr.V7Child.PairChild.wire k right') right'.envelope = Except.ok ()
[984] open  wire' : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left'.envelope right'.envelope = true
[985] open  identity : Ix.Cert.Aggr.V7Child.pairIdentity k calls = true
[986] open  {lk} : Aggr.ChildKind
[987] open  {rk} : Aggr.ChildKind
[988] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Pair.program = true
[989] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName mode) [Ix.Cert.Aggr.V7Child.natV lk.code, Ix.Cert.Aggr.V7Child.natV rk.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[990] open  {leftKind} : MultiStark.F
[991] open  {rightKind} : MultiStark.F
[992] open  {m} : Aiur.Heap MultiStark.F
[993] open  {d} : Ix.Cert.Aggr.V7Child.Val
[994] open  {e} : Ix.Cert.Aggr.V7Child.Val
[995] open  {left} : List MultiStark.F
[996] open  {right} : List MultiStark.F
[997] open  {cs₀} : Ix.Cert.Aggr.V7Child.Calls
[998] open  {cs₁} : Ix.Cert.Aggr.V7Child.Calls
[999] open  rows : Ix.Cert.Aggr.V7Child.pairRows calls = some (left, right)
[1000] open  sub : List.Sublist (cs₀ ++ cs₁) calls
[1001] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field leftKind, Aiur.Value.field 0, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h d m cs₀
[1002] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field rightKind, Aiur.Value.field 1, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] m e h' cs₁
[1003] open  {structural} : Bool
[1004] open  {lk} : MultiStark.F
[1005] open  {rk} : MultiStark.F
[1006] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName structural) [Aiur.Value.field lk, Aiur.Value.field rk, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1007] open  {a} : Ix.Cert.Aggr.V7Child.PairChild
[1008] open  {d} : Ix.Cert.Aggr.V7Child.PairChild
[1009] open  {a'} : Ix.Cert.Aggr.V7Child.PairChild
[1010] open  {b'} : Ix.Cert.Aggr.V7Child.PairChild
[1011] open  {c'} : Ix.Cert.Aggr.V7Child.PairChild
[1012] open  {d'} : Ix.Cert.Aggr.V7Child.PairChild
[1013] open  okA : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a) (Ix.Cert.Aggr.V7Child.PairChild.wire k a) a.envelope = Except.ok ()
[1014] open  okB : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[1015] open  okC : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[1016] open  okD : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d) (Ix.Cert.Aggr.V7Child.PairChild.wire k d) d.envelope = Except.ok ()
[1017] open  wire : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true
[1018] open  okA' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a') (Ix.Cert.Aggr.V7Child.PairChild.wire k a') a'.envelope = Except.ok ()
[1019] open  okB' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b') (Ix.Cert.Aggr.V7Child.PairChild.wire k b') b'.envelope = Except.ok ()
[1020] open  okC' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c') (Ix.Cert.Aggr.V7Child.PairChild.wire k c') c'.envelope = Except.ok ()
[1021] open  okD' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d') (Ix.Cert.Aggr.V7Child.PairChild.wire k d') d'.envelope = Except.ok ()
[1022] open  wire' : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a'.envelope b'.envelope c'.envelope d'.envelope = true
[1023] open  identity : Ix.Cert.Aggr.V7Child.quadIdentity k calls = true
[1024] open  {cs₂} : Ix.Cert.Aggr.V7Child.Calls
[1025] open  {cs₃} : Ix.Cert.Aggr.V7Child.Calls
[1026] open  {h₀} : Aiur.Heap MultiStark.F
[1027] open  {h₁} : Aiur.Heap MultiStark.F
[1028] open  {h₂} : Aiur.Heap MultiStark.F
[1029] open  {h₃} : Aiur.Heap MultiStark.F
[1030] open  {h₄} : Aiur.Heap MultiStark.F
[1031] open  {k₀} : Ix.Cert.Aggr.V7Child.Val
[1032] open  {k₁} : Ix.Cert.Aggr.V7Child.Val
[1033] open  {k₂} : Ix.Cert.Aggr.V7Child.Val
[1034] open  {k₃} : Ix.Cert.Aggr.V7Child.Val
[1035] open  {d₀} : Ix.Cert.Aggr.V7Child.Val
[1036] open  {d₁} : Ix.Cert.Aggr.V7Child.Val
[1037] open  {d₂} : Ix.Cert.Aggr.V7Child.Val
[1038] open  {d₃} : Ix.Cert.Aggr.V7Child.Val
[1039] open  sub : List.Sublist (cs₀ ++ (cs₁ ++ (cs₂ ++ cs₃))) calls
[1040] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₀, Aiur.Value.field 0, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₀ d₀ h₁ cs₀
[1041] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₁, Aiur.Value.field 1, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₁ d₁ h₂ cs₁
[1042] open  child₂ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₂, Aiur.Value.field 2, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₂ d₂ h₃ cs₂
[1043] open  child₃ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₃, Aiur.Value.field 3, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₃ d₃ h₄ cs₃
[1044] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Quad.program = true
[1045] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.quadName structural) [vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1046] open  {childAllowed} : ByteArray
[1047] open  {childStatement} : ByteArray
[1048] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false selfKey (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement) childEnv = Except.ok ()
[1049] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[1050] open  identity : Ix.Cert.Aggr.V7Child.remainingIdentity k statement calls = true
[1051] open  {tag} : Ix.Cert.Aggr.V7Child.RemainingShape
[1052] open  selected : Ix.Cert.Aggr.V7Child.remainingSelection k statement calls = some tag
[1053] open  {zk'} : Bool
[1054] open  {key'} : ByteArray
[1055] open  {allowed'} : ByteArray
[1056] open  {statement'} : ByteArray
[1057] open  {idx'} : Ix.Cert.Aggr.V7Child.EntryIndex
[1058] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[1059] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk' key' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed' (↑idx') statement') rootEnv = Except.ok ()
[1060] open  dispatchChecked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[1061] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls left.envelope right.envelope = true
[1062] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) r.envelope = Except.ok ()
[1063] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) env = Except.ok ()
[1064] open  controller : List.any calls (Ix.Cert.Aggr.V7Child.matchesQuad k structural statement) = true
[1065] open  identity : Ix.Cert.Aggr.V7Child.wrapIdentity k kind statement calls = true
[1066] open  wire : Ix.Cert.Aggr.V7Child.carriesBody calls child = true
[1067] open  {k} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1068] open  key : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1069] open  check : Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheckAuto Ix.Cli.BatchVerifier.ixvmClaimLength vk = true
[1070] open  agree : Ix.Cert.Aggr.V7DirectKey.checkAgreement vk = true
[1071] open  k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1072] open  a : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1073] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) env = Except.ok ()
[1074] open (local)  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1075] open (local)  hi : i < pb.batch.proofs.size
[1076] open  n : ℕ
[1077] open  {p} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[1078] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) p
[1079] open  {pb} : Ix.Cert.Aggr.V7DirectReceipt.Batch
[1080] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble
[1081] open  count : pb.batch.proofs.size = pb.batch.preamble.headers.size
[1082] open  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1083] open  hi : i < pb.batch.proofs.size
[1084] open  {row} : Array Cryptix.CertiFRI.P3.Goldilocks
[1085] open  capacity : 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1086] open  fold : Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row]
[1087] open  size : row.size = 18
[1088] open  pre : Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true
[1089] open  bounds : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble
[1090] open  vk : ByteArray
[1091] open  idx : ℕ
[1092] open  out : X × W → Ix.Claim × ByteArray
[1093] open  Run : Ix.Claim → ByteArray → Prop
[1094] open  [inst] : DecidablePred (Ix.Cert.Aggr.V7DirectReceipt.Forged vk idx out Run)
[1095] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1096] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → k.sys.fri.numQueries + 1 ≤ slots
[1097] open  {U} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[1098] open  hU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (U x u)
[1099] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle U
[1100] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = Except.ok () → ¬Run (out s.1).1 (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp idx (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[1101] open  {ChildVerify} : ByteArray → ByteArray → Prop
[1102] open  hLeafStep : ∀ (b : Address) (Ax : Address → Prop) (leaf : Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf Address), (∀ (x : Address), leaf.S x → sem.Checked b Ax (fun x => False) (fun x => False) x) → (∀ (x y : Address), leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) → (∀ (a : Address), leaf.A a → Valid b Ax a) → ∀ (s : Address), leaf.S s → Valid b Ax s
[1103] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[1104] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1105] open (local)  b : Address
[1106] open (local)  a : members (b, S, Ax)
[1107] open  {mode} : Aggr.ValidatorMode Address
[1108] open  hDis : mode.isBindingDischarged = true
[1109] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1110] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1111] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt
[1112] open (local)  a : Ix.Cert.Aggr.stmtIsUnlinkedV7 rootStmt
[1113] open (local)  vp : Ix.Cert.Aggr.VerifiedChildProofV7 ChildVerify
[1114] open (local)  a : vp ∈ t.childProofs
[1115] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1116] open  hWf : WellFounded fun y x => sem.Dep x y
[1117] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[1118] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1119] open  b : Address
[1120] open  S : Address → Prop
[1121] open  Ax : Address → Prop
[1122] open  a : members (b, S, Ax)
[1123] open  x : Address
[1124] open  a : S x
[1125] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1126] open  {α} : Type
[1127] open  {β} : Type
[1128] open  {accepts} : Ix.DynamicLink.TraceRelation
[1129] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[1130] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1131] open  {encode} : α → β → Array UInt64
[1132] open  {R} : α → β → Prop
[1133] open  {x} : α
[1134] open  {y} : β
[1135] open  hEnc : encode x y = s.expectedMultiStarkClaim
[1136] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[1137] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[1138] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1139] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[1140] open  {b} : Address
[1141] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[1142] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[1143] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[1144] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[1145] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[1146] open  {cfg} : Aiur.Optimized.Depth.Config
[1147] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[1148] open  bits : cfg.bits ≤ 24
[1149] open  {id} : String → Except String ℕ
[1150] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[1151] open  activated : plan.WellFormedActivation
[1152] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[1153] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[1154] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1155] open  ivlsOf : ℕ → List (ℕ × ℕ)
[1156] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[1157] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[1158] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[1159] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1160] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1161] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[1162] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[1163] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[1164] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1165] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[1166] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1167] open  outside : root.channel ∉ cfg.names
[1168] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[1169] open  hrows_len : rows.length ≤ 2 ^ 39
[1170] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[1171] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[1172] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[1173] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[1174] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[1175] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[1176] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[1177] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[1178] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1179] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[1180] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1181] open (local)  a : c ∈ calls
[1182] open (local)  v : Aiur.SourceValue MultiStark.F
[1183] open (local)  a : v ∈ c.args
[1184] open (local)  n : ℕ
[1185] open (local)  a : 21 ≤ n
[1186] open  {γ} : Type
[1187] open  {δ} : Type
[1188] open  {ε} : Type
[1189] open  {κ} : Type
[1190] open  {ι} : Type
[1191] open  {sem} : Aggr.AggrSemantics α β γ δ ε κ ι
[1192] open  {batchClaim} : ℕ → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop
[1193] open  {mode} : Aggr.ValidatorMode δ
[1194] open  {S0} : α → Prop
[1195] open  {A0} : α → Prop
[1196] open  {Ax0} : β → Prop
[1197] open  {S1} : α → Prop
[1198] open  {A1} : α → Prop
[1199] open  {Ax1} : β → Prop
[1200] open  {S2} : α → Prop
[1201] open  {A2} : α → Prop
[1202] open  {Ax2} : β → Prop
[1203] open  {S3} : α → Prop
[1204] open  {A3} : α → Prop
[1205] open  {Ax3} : β → Prop
[1206] open  {Sout} : α → Prop
[1207] open  {Aout} : α → Prop
[1208] open  {AxOut} : β → Prop
[1209] open  hUnl : mode.isLinked = false
[1210] open  d0 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S0 A0 Ax0 (fun x => False) fun x => False)
[1211] open  d1 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S1 A1 Ax1 (fun x => False) fun x => False)
[1212] open  d2 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S2 A2 Ax2 (fun x => False) fun x => False)
[1213] open  d3 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S3 A3 Ax3 (fun x => False) fun x => False)
[1214] open  hFlat : Ix.Cert.Aggr.QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1215] open  hAx4 : Ix.Cert.Aggr.AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut
[1216] open (local)  a : β
[1217] open (local)  x : α
[1218] open (local)  a : A0 x ∨ A1 x ∨ A2 x ∨ A3 x
[1219] open (local)  a : ¬Aout x
[1220] open (local)  a : Aggr.ValidatorMode.bindingCond sem.BindingValid mode
[1221] open  hStruct : Ix.Cert.Aggr.QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1222] open  {elabClaimBytes} : ByteArray
[1223] open  {targetClaimBytes} : ByteArray
[1224] open  {srcBytes} : ByteArray
[1225] open  {importBundle?} : Option Ix.Frontend.VerifyElabV1.ImportBundleV1
[1226] open  {targetConstName?} : Option Ix.Name
[1227] open  {surfaceMatches} : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)
[1228] open  {adviceMap} : List (Ixon.Univ × Ixon.Univ)
[1229] open  {maxMinor?} : Option UInt8
[1230] open  {expectedBinding?} : Option AddressV1
[1231] open  {expectedSpec?} : Option AddressV1
[1232] open  {allowedAxiomSets} : Array AddressV1
[1233] open  {link} : Ix.Frontend.VerifyElabV1.PairedElabLinkV1
[1234] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? expectedBinding? expectedSpec? allowedAxiomSets = Except.ok link
[1235] open (local)  ax : AddressV1
[1236] open (local)  a : ctx.axioms = some ax
[1237] open (local)  rtDig : AddressV1
[1238] open (local)  a : link.elabResult.roleTableDigest? = some rtDig
[1239] open  {expectedSpec} : AddressV1
[1240] open  {expectedBinding} : AddressV1
[1241] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned elabClaimBytes targetClaimBytes srcBytes expectedSpec expectedBinding importBundle? targetConstName? surfaceMatches adviceMap maxMinor? allowedAxiomSets = Except.ok link
[1242] open  {claimBytes} : ByteArray
[1243] open  {res} : Ix.Frontend.VerifyElabV1.VerifiedElabV1
[1244] open  h : Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1 claimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? = Except.ok res
[1245] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk wire env = Except.ok ()
[1246] open  {a} : Ix.Claim
[1247] open  {b} : Ix.Claim
[1248] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx a) env = Except.ok ()
[1249] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx b) env = Except.ok ()
[1250] open  {vk'} : ByteArray
[1251] open  {a} : ByteArray
[1252] open  {x} : ByteArray
[1253] open  {i} : ℕ
[1254] open  {c} : Ix.Claim
[1255] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes i c) env = Except.ok ()
[1256] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a j x) env = Except.ok ()
[1257] open  hLeaf : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) leafEnv = Except.ok ()
[1258] open  hRoot : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx claim.ser) rootEnv = Except.ok ()
[1259] open  {b} : ByteArray
[1260] open  {y} : ByteArray
[1261] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a idx x) env = Except.ok ()
[1262] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes b idx y) env = Except.ok ()
[1263] open  {allowed} : ByteArray
[1264] open  {narrow} : ByteArray
[1265] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) = Except.ok narrow
[1266] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk narrow env = Except.ok hdr
[1267] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) env = Except.ok hdr
[1268] open  {ys} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1269] open  hx : Cryptix.CertiFRI.P3.Wire.decodeClaims x = some xs
[1270] open  hy : Cryptix.CertiFRI.P3.Wire.decodeClaims y = some ys
[1271] open  h1 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 x = Except.ok narrow
[1272] open  h2 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 y = Except.ok narrow
[1273] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1274] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[1275] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[1276] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[1277] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1278] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[1279] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[1280] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1281] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1282] open  key : Cryptix.CertiFRI.P3.Wire.Key
[1283] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[1284] open  hsys : key.toPinnedSystem = some sys
[1285] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[1286] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[1287] open  {proofBytes} : ByteArray
[1288] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[1289] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1290] open (local)  a : hdr ∈ pb.batch.preamble.headers
[1291] open (local)  pos : ℕ
[1292] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[1293] open (local)  a : k ∈ hdr.logDegrees
[1294] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[1295] open (local)  a : p ∈ pb.batch.proofs
[1296] open (local)  a : k ∈ p.logDegrees
[1297] open  {profile} : String
[1298] open  {claims} : ByteArray
[1299] open  {proof} : ByteArray
[1300] open  {fixed} : ByteArray
[1301] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[1302] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[1303] open (local)  {A} : Type
[1304] open (local)  {Att} : Type
[1305] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1306] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1307] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[1308] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[1309] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[1310] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[1311] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[1312] open (local)  compactBytes : ByteArray
[1313] open (local)  W : ℕ
[1314] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[1315] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[1316] open (local)  output : A → ByteArray × ByteArray
[1317] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[1318] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[1319] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[1320] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[1321] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[1322] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1323] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1324] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[1325] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[1326] open  hsys : k.toSystem = some sys
[1327] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[1328] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[1329] open  bs : ByteArray
[1330] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[1331] open (local)  fixed : ByteArray
[1332] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[1333] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[1334] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[1335] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[1336] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[1337] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[1338] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[1339] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[1340] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1341] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1342] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[1343] open (local)  a : k.toSystem = some sys
[1344] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1345] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1346] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[1347] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[1348] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[1349] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[1350] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[1351] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[1352] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[1353] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[1354] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1355] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[1356] open  hbl : key.params.logBlowup = 2
[1357] open  hqn : 128 ≤ key.params.numQueries
[1358] open  hqpow : key.params.queryPowBits = 20
[1359] open (local)  d : Cryptix.CertiFRI.P3.Digest
[1360] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[1361] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[1362] open (local)  output : A → ByteArray × ByteArray × ByteArray
[1363] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true
[1364] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes proofBytes = some pb
[1365] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[1366] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true
[1367] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[1368] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey vkBytes = some k
[1369] open  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[1370] open  {L_total} : ℕ
[1371] open  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[1372] open  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[1373] open  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[1374] open  hch : ch.Ok
[1375] open  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[1376] open  opened : Finset (Fin L_total)
[1377] open  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[1378] open  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[1379] open  hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[1380] open  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[1381] open  hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[1382] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[1383] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[1384] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[1385] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[1386] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[1387] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[1388] open  hsys : key.toSystem = some sys
[1389] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[1390] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1391] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1392] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[1393] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[1394] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[1395] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[1396] open  env : Ix.Environment
[1397] open  roots : List Ix.Name
[1398] open  sub : Ix.Environment
[1399] open  ixe : Ixon.Env
[1400] open  failures : Ix.Cert.Failures
[1401] open  t : Ix.Kernel.RoleTable
[1402] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[1403] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[1404] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[1405] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[1406] open  a : Ix.Cert.NoFailure failures sub
[1407] open  a : Ix.Cert.PublishedRolesBound t ixe
[1408] open  a : Ix.Cert.PublishedAgree ixe
[1409] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[1410] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[1411] open (local)  n : Ix.Name
[1412] open (local)  ci : Ix.ConstantInfo
[1413] open (local)  a : sub.consts.get? n = some ci
[1414] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[1415] open (local)  a : c ∈ envQ.consts
[1416] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1417] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[1418] open (local)  V : Type w
[1419] open (local)  [inst] : Ix.Kernel.SetTheory V
[1420] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[1421] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1422] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[1423] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[1424] open (local)  ρ : Ix.Kernel.BVarIdx → V
[1425] open (local)  a : (n, ci) ∈ sub.consts.toList
[1426] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[1427] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[1428] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[1429] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[1430] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[1431] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[1432] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[1433] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[1434] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[1435] open  {Pub} : Type
[1436] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[1437] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[1438] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[1439] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1440] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1441] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[1442] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[1443] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1444] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[1445] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1446] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1447] open  viaBridge : Bool
[1448] open  t : Ix.Cert.Whir.Hop3Tier
[1449] open  p : Ix.Cert.Whir.Hop4Preset
[1450] open (local)  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[1451] open (local)  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[1452] open (local)  {claim} : Cryptix.CertiFRI.P3.Digest64
[1453] open (local)  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[1454] open (local)  {tape} : Cryptix.CertiWHIR.Hop4Air.FsmTape
[1455] open (local)  {maxSteps} : ℕ
[1456] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t)) innerVk claim tape.dagRegs
[1457] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1458] open (local)  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[1459] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs
[1460] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1461] open  {busCode} : UInt64
[1462] open  {innerClaimsBytes} : ByteArray
[1463] open  {narrowClaimsBytes} : ByteArray
[1464] open  hHop25 : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode innerClaimsBytes = Except.ok narrowClaimsBytes
[1465] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = Except.ok hdr
[1466] open (local)  a : prog.isHop25 = true
[1467] open (local)  c2 : ByteArray
[1468] open (local)  a : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode c2 = Except.ok narrowClaimsBytes
[1469] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody = true
[1470] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs
[1471] open  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[1472] open  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[1473] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[1474] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[1475] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody h4aC? = true
[1476] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs
[1477] open  {s} : Aiur.Generic.Source MultiStark.F
[1478] open  {a} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1479] open  {b} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1480] open  {calls} : Ix.Cert.Whir.FixedHopV7FullSound.Calls
[1481] open  checked : Ix.Cert.Aggr.V7Child.checkFns s Ix.Cert.Whir.FixedHopV7FullSound.Decls.program = true
[1482] open  body : Ix.Cert.Whir.FixedHopV7Claims.checkEq s = true
[1483] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "UInt64::eq" [a, b] h (Aiur.Value.field 1) h' calls
[1484] open  {innerVk} : ByteArray
[1485] open  {d} : ByteArray
[1486] open  {outer} : Array Cryptix.CertiFRI.P3.Goldilocks
[1487] open  prepared : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1488] open  row : Cryptix.CertiFRI.P3.Wire.decodeClaims narrow = some #[outer]
[1489] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [Ix.Cert.Whir.FixedHopV7FullSound.payload outer] [] (Aiur.Value.tuple []) h' calls
[1490] open  observed : Ix.Cert.Whir.FixedHopV7FullSound.recorded calls d = true
[1491] open (local)  v : Ix.Cert.Aggr.V7Child.Val
[1492] open (local)  a : Ix.Cert.Aggr.V7Child.SoleRow h₂ claims v
[1493] open (local)  a : Ix.Cert.Aggr.V7Child.checkRow h₂ (List.map Ix.Cert.MultiStark.baseToFp claim.toList) v = true
[1494] open  {input} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1495] open  {hash} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1496] open  path : Ix.Cert.Whir.FixedHopV7FullSound.RootChecks s input h calls hash
[1497] open (local)  v : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1498] open (local)  xs : List MultiStark.F
[1499] open (local)  a : Ix.Cert.Aggr.V7Child.Row h₂ xs v
[1500] open  {r} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1501] open  {v} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1502] open  single : Ix.Cert.Aggr.V7Child.SoleRow h b v
[1503] open  expected : Ix.Cert.Aggr.V7Child.Row h xs v
[1504] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_claims" [a, b] h r h' calls
[1505] open  expected : Ix.Cert.Aggr.V7Child.Row h xs b
[1506] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_limbs" [a, b] h r h' calls
[1507] open  ok : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1508] open  d : ByteArray
[1509] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "FixedHopV7Full::pack_digest64" [Ix.Cert.Whir.FixedHopV7FullSound.digest64 d] h r h' calls
[1510] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [v] h r h' calls
[1511] open  {pb} : Ix.Cert.Whir.V7ClaimLink.Batch
[1512] open  {body} : ByteArray
[1513] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes body = some pb
[1514] open  accepted : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes key wire body = true
[1515] open  {actual} : Array Cryptix.CertiFRI.P3.Goldilocks
[1516] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[actual]
[1517] open  bad : Ix.Cert.Whir.V7ClaimLink.ClaimMismatch (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb) row
[1518] open  single : Ix.Cert.MultiStark.V7PureVerifier.bodyClaims false body = some #[actual]
[1519] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) env = Except.ok hdr
[1520] open  core : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys key (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1521] open  tree : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey false t = true
[1522] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes (t.output.envelope.extract 141 t.output.envelope.size) = some pb
[1523] open  {observed} : ByteArray
[1524] open  {narrowKey} : ByteArray
[1525] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) = Except.ok narrow
[1526] open  ho : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) = Except.ok observed
[1527] open  raw : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes narrowKey observed body = true
[1528] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1529] open  wrong : (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb).size ≠ 1
[1530] open  {hop3Env} : ByteArray
[1531] open  ok : Ix.Cert.Whir.V7Circuit.check prog = true
[1532] open  installed : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1533] open  hrow : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1534] open  accept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1535] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1536] open (local)  w : ℕ
[1537] open (local)  a : w < 8
[1538] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog key claim
[1539] open  t : Cryptix.CertiWHIR.Hop4Air.VmTape
[1540] open  fri : Cryptix.CertiFRI.FriParams
[1541] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem Ix.Cert.Whir.V7Rom.startHandle key claim fri) st
[1542] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t fuel st = some true
[1543] open  accepted : Ix.Cert.Whir.V7Circuit.Scanned prog key claim
[1544] open  input : Ix.Cert.Whir.V7Rom.Started prog key claim
[1545] open  fixed : ∀ (outer : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = #[outer] → ∃ wire body digest, Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes innerVk wire body = true ∧ Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes wire = Except.ok digest ∧ List.map Ix.Cert.MultiStark.baseToFp (List.take 16 (List.drop 1 outer.toList)) = List.ofFn (IxVM.Refinement.packDigest { hash := digest })
[1546] open  {expected} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1547] open  {rows} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1548] open  read : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some expected
[1549] open  eq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 expected
[1550] open  prog : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[1551] open  hprog : Cryptix.CertiWHIR.Exec.TraceExtract.coreProgOk prog
[1552] open  hlen : cfg.romLen = prog.size
[1553] open  hdig : cfg.progRomDigest64 = Cryptix.CertiWHIR.Hop4Air.progRomDigest64 prog
[1554] open  haccept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1555] open  hrom : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.VmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)) cfg.memSize maxSteps tape = some true → ∃ sys vkMeta pb, Cryptix.CertiWHIR.Hop3Air.v7VkAuthDigest64 sys vkMeta = Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64 ∧ Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1556] open  heq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1557] open  ok : Ix.Cert.Whir.V7FirstDraw.check prog = true
[1558] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1559] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog key claim
[1560] open  pc : s.pc = 7263
[1561] open  stack : s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1562] open  tables : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables s.mem sys vkMeta pre
[1563] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta)).inner.pending.data.toList
[1564] open  bound : (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat ≤ Ix.Cert.Whir.V7Rom.startHandle + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size
[1565] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[1566] open  input : Ix.Cert.Whir.V7Rom.Observed prog key claim wire row
[1567] open  ok : Ix.Cert.Whir.V7Pinned.check prog = true
[1568] open  ok : Ix.Cert.Whir.V7Rom.check prog = true
[1569] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1570] open (local)  a : prog[i].op = 6
[1571] open (local)  a : prog[i].op = 25
[1572] open (local)  hk : k < Ix.Cert.Whir.V7Rom.startup.length
[1573] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog key claim
[1574] open  startOk : Ix.Cert.Whir.V7Rom.Started prog key claim
[1575] open  claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1576] open  a : st.pc = 0
[1577] open  a : (fun x => True) st
[1578] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[1579] open  ok : Ix.Cert.Whir.V7System.check prog = true
[1580] open  V : Type w
[1581] open  [inst] : Ix.Kernel.SetTheory V
[1582] open  {source} : Environment
[1583] open  {constants} : List (Name × ConstantInfo)
[1584] open  {workers} : ℕ
[1585] open  {log} : String → IO Unit
[1586] open  {certSource} : IO Environment
[1587] open  {strip} : Ixon.Env → Ixon.Env
[1588] open  {prefetch} : Bool
[1589] open  {onBinders} : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit
[1590] open  {modeCheck} : Ix.CompileM.ModeChecker
[1591] open  {limits} : Ix.Kernel.Admission.Limits
[1592] open  {circuitMeta} : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)
[1593] open  {allowedAliases} : Option (List (Ix.Name × Ix.Name))
[1594] open  {rw} : ST.Internal.Void IO.RealWorld
[1595] open  {rw'} : ST.Internal.Void IO.RealWorld
[1596] open  {out} : Ix.CompileM.CertifiedOut
[1597] open  {artifact} : Ixon.Env
[1598] open  {bytes} : ByteArray
[1599] open  hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource strip true prefetch Ix.CompileM.BinderDataMode.inline onBinders modeCheck limits circuitMeta allowedAliases rw = EST.Out.ok (Except.ok (out, Ix.CompileM.Finalization.done artifact bytes)) rw'
[1600] open (local)  allowed : List (Ix.Name × Ix.Name)
[1601] open (local)  a : allowedAliases = some allowed
[1602] open (local)  n₁ : Ix.Name
[1603] open (local)  n₂ : Ix.Name
[1604] open (local)  a : Ix.Cert.AliasFiberCollapsed preStrip sub n₁ n₂
[1605] open (local)  p : Ix.Name × Ix.Name
[1606] open (local)  a : p ∈ allowed
[1607] open (local)  a : Ix.Cert.readingAt preStrip t cx c = some e
[1608] open (local)  a : Ix.Cert.readingAt preStrip t✝ cx c = some t
[1609] open (local)  a : Ix.Cert.quotientKey preStrip t n ≠ Ix.Kernel.sorryAxName
[1610] open (local)  a : (Ix.Cert.quotientKey preStrip t n).isCompilerTrust = false
[1611] open (local)  a : Address
[1612] open (local)  a : a ∈ order
[1613] open (local)  b : ByteArray
[1614] open (local)  a : (a, b) ∈ Ix.Cert.blobsOf out.env order
[1615] open (local)  a : Ix.Cert.readingAt out.env t cx c = some e
[1616] open (local)  a : Ix.Cert.readingAt out.env t✝ cx c = some t
[1617] open (local)  a : Ix.Cert.quotientKey out.env t n ≠ Ix.Kernel.sorryAxName
[1618] open (local)  a : (Ix.Cert.quotientKey out.env t n).isCompilerTrust = false
[1619] open (local)  members : List (Ix.Name × Ix.ConstantInfo)
[1620] open (local)  p : Ix.Name × Ix.ConstantInfo
[1621] open (local)  a : p ∈ members
[1622] open (local)  a : p ∈ sub.consts.toList
[1623] open (local)  a : Ix.Cert.quotientKey preStrip t p.1 ≠ Ix.Kernel.sorryAxName
[1624] open (local)  a : (Ix.Cert.quotientKey preStrip t p.1).isCompilerTrust = false
[1625] open (local)  a : out.annotated = true
[1626] open  V : Type u
[1627] open  {statement} : Ix.HostAdmission.Statement
[1628] open  checked : Ix.HostAdmission.Checked statement artifact limits
[1629] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1630] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[1631] open (local)  T : V
[1632] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[1633] open  checker : Address
[1634] open  expected : Address
[1635] open  raw : ByteArray
[1636] open  artifact : Ixon.Env
[1637] open  limits : Ix.Kernel.Admission.Limits
[1638] open  statement : Ix.HostAdmission.Statement
[1639] open  h : Ix.HostAdmission.V2.verifyAddressed checker expected raw artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1640] open (local)  entry : Address × ByteArray
[1641] open (local)  a : entry ∈ checked.run.prepared.records
[1642] open (local)  a : entry ∈ checked.run.prepared.blobs
[1643] open (local)  r : Ix.Kernel.Role
[1644] open (local)  a : r ∈ Ix.Kernel.Role.trustAnchorsPinned
[1645] open (local)  a : r ∈ Ix.Kernel.preludeShape.flatten
[1646] open  address : Address
[1647] open  bytes : ByteArray
[1648] open  settings : Ix.Kernel.Host.Resolved
[1649] open  allowCustom : Bool
[1650] open  checker? : Option Address
[1651] open  h : (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0
[1652] open  {checked} : Ix.HostAdmission.Checked statement artifact limits
[1653] open  h : Ix.HostAdmission.certify artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1654] open  V : Type v
[1655] open  {pins} : Ix.Kernel.Admission.RolePins
[1656] open  {hash} : ByteArray → Address
[1657] open  {binding} : Ix.Kernel.Admission.Binding
[1658] open  {records} : Ix.Kernel.Admission.Records
[1659] open  {blobs} : Ix.Kernel.Ingress.Blobs
[1660] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[1661] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[1662] open  h : Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env
[1663] open (local)  a : ci ∈ env.consts
[1664] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[1665] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[1666] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[1667] open  {md} : Ix.Kernel.Mode
[1668] open  ev : Ix.Kernel.Evidences md
[1669] open  ds : Array (Ix.Kernel.Declaration md)
[1670] open  env : Ix.Kernel.Env md
[1671] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[1672] open  cfg : Ix.Kernel.Cached.FoldConfig
[1673] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[1674] open  {cfg} : IxCC.Recheck.Config
[1675] open  {c} : IxCC.Recheck.Cert
[1676] open  {f} : IxCC.Recheck.FrontFir
[1677] open  {g} : IxCC.Fir.FunId
[1678] open  {view} : IxCC.Correct.View
[1679] open  {target} : IxCC.Ixon.Address
[1680] open  {rootC} : IxCC.Src.CId
[1681] open  {abi} : IxCC.Correct.Abi
[1682] open  {shapes} : IxCC.SrcShape.Cert
[1683] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[1684] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[1685] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[1686] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[1687] open  {prepared} : Aiur.Modules.Prepared modProg
[1688] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[1689] open  {ns} : List ℕ
[1690] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[1691] open  {env} : IxCC.Ixon.V3.Env
[1692] open  {inp} : IxCC.Recheck.Input
[1693] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[1694] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[1695] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[1696] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[1697] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[1698] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[1699] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[1700] open  hlen : ns.length = abi.arity
[1701] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[1702] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[1703] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[1704] open  {profileRows} : Std.HashMap String ℕ
[1705] open  {equations} : Json
[1706] open  {roots} : List String
[1707] open  {noInlineAddrs} : List IxCC.Ixon.Address
[1708] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[1709] open  {fr} : IxCC.AiurBackend.Driver.Front
[1710] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[1711] open  {env?} : Option IxCC.Ixon.V3.Env
[1712] open  {rootIdx} : ℕ
[1713] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[1714] open  {fuelErase} : Bool
[1715] open  {deadFieldErase} : Bool
[1716] open  {partialEvalTargeted} : Bool
[1717] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[1718] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1719] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1720] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[1721] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[1722] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[1723] open  {manifestRoot} : IxCC.Src.CId
[1724] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[1725] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[1726] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[1727] open  {compCfg} : Aiur.Optimized.Config
[1728] open  {perChipDegreeBudget} : Bool
[1729] open  {logBlowup} : ℕ
[1730] open  {extDegree} : ℕ
[1731] open  {isZk} : Bool
[1732] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[1733] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1706
[1734] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[1735] open  {finalGroups} : List (String × List String)
[1736] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[1737] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[1738] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[1739] open  {trace} : ByteArray
[1740] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[1741] open  {bindings} : List (IxCC.Fir.FunId × String)
[1742] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[1743] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[1744] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[1745] open  valid : rom.Valid
[1746] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29279994647674880
[1747] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[1748] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[1749] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[1750] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[1751] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[1752] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[1753] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[1754] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[1755] open  {d8} : IxCC.AiurBackend.BoundHookBelow.GF
[1756] open  {d9} : IxCC.AiurBackend.BoundHookBelow.GF
[1757] open  {d10} : IxCC.AiurBackend.BoundHookBelow.GF
[1758] open  {d11} : IxCC.AiurBackend.BoundHookBelow.GF
[1759] open  {d12} : IxCC.AiurBackend.BoundHookBelow.GF
[1760] open  {d13} : IxCC.AiurBackend.BoundHookBelow.GF
[1761] open  {d14} : IxCC.AiurBackend.BoundHookBelow.GF
[1762] open  {d15} : IxCC.AiurBackend.BoundHookBelow.GF
[1763] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[1764] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[1765] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[1766] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[1767] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1768] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1769] open  {refClaim} : ByteArray
[1770] open  {refRoleBytes} : ByteArray
[1771] open  {refConstBytes} : ByteArray
[1772] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[1773] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[1774] open  hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
[1775] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1776] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[1777] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[1778] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[1779] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[1780] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[1781] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1782] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1783] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[1784] open  {K} : Type
[1785] open  [inst] : Field K
[1786] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[1787] open  β : K
[1788] open  γ : K
[1789] open  {P0} : IxCC.Fir.Program
[1790] open  {P1} : IxCC.Fir.Program
[1791] open  {P2} : IxCC.Fir.Program
[1792] open  {P3} : IxCC.Fir.Program
[1793] open  {P4} : IxCC.Fir.Program
[1794] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[1795] open  {minFuel} : ℕ
[1796] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[1797] open  {origOf} : Array IxCC.Fir.FunId
[1798] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[1799] open  {cert} : IxCC.Fir.Shape.ShapeCert
[1800] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1801] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[1802] open  prepared : Aiur.Modules.Prepared moduleProg
[1803] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[1804] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[1805] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[1806] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[1807] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[1808] open  {external} : String
[1809] open  {entryNm} : String
[1810] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[1811] open  selected : prepared.find? external = some entry
[1812] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[1813] open  {root} : IxCC.Fir.FunId
[1814] open  {fd} : IxCC.Fir.Fun
[1815] open  hfun : P4.fun? root = some fd
[1816] open  hsz : root < P4.size
[1817] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[1818] open  hexp0 : root ∈ P0.exports
[1819] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1820] open  hdesc : desc.matches P4 cert root = true
[1821] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[1822] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[1823] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[1824] open  {recheckCfg} : IxCC.Recheck.Config
[1825] open  {Psrc} : IxCC.Src.Program
[1826] open  {recheckCert} : IxCC.Recheck.Cert
[1827] open  {front} : IxCC.Recheck.FrontFir
[1828] open  {rootAddr} : IxCC.Ixon.Address
[1829] open  {srcRoot} : IxCC.Src.CId
[1830] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[1831] open  hP0 : front.fir = P0
[1832] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[1833] open  hexpFront : front.fir.exports[rootIdx]? = some root
[1834] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[1835] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[1836] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1837] open  outside : rootMsg.channel ∉ cfg.names
[1838] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1839] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1840] open  callableId : String → ℕ
[1841] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[1842] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[1843] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[1844] open  romWidths : List ℕ
[1845] open  hndRom : romWidths.Nodup
[1846] open  logBlowup : ℕ
[1847] open  extDegree : ℕ
[1848] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[1849] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[1850] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[1851] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[1852] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[1853] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[1854] open  acc : ℕ → ℕ → ℕ → K
[1855] open  accInitial : ℕ → K
[1856] open  accFinal : ℕ → K
[1857] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[1858] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[1859] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[1860] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[1861] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[1862] open  {bindSlope} : ℕ
[1863] open  {bindSlack} : ℕ
[1864] open  {ptrSlope} : ℕ
[1865] open  {ptrSlack} : ℕ
[1866] open  {romDepth} : ℕ
[1867] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[1868] open  hRowCap : rowCap ≤ 2 ^ 39
[1869] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[1870] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[1871] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[1872] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[1873] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[1874] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[1875] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[1876] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[1877] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[1878] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[1879] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[1880] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[1881] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[1882] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1883] open (local)  a : a ∈ rom.entries
[1884] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1885] open (local)  a : b ∈ rom.entries
[1886] open (local)  a : a.1 = b.1
[1887] open (local)  a : a.2.length = b.2.length
[1888] open  {pB} : IxCCAiur.IxVM.VerifyParams
[1889] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[1890] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[1891] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[1892] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[1893] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[1894] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[1895] open  preB : Bool
[1896] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[1897] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[1898] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[1899] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[1900] open  {F} : Type
[1901] open  [inst] : Field F
[1902] open  [inst] : DecidableEq F
[1903] open  {encoder} : IxCC.Fir.FunId
[1904] open  {P} : IxCC.Fir.Program
[1905] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1906] open  {s} : Aiur.Generic.Source F
[1907] open  {skip} : List String
[1908] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[1909] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[1910] open  {ids} : List IxCC.Fir.FunId
[1911] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[1912] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1913] open  {closed} : List String
[1914] open  {extSet} : List String
[1915] open  {sub} : List String
[1916] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[1917] open  {slope} : ℕ
[1918] open  {slack} : ℕ
[1919] open  {cap} : ℕ
[1920] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[1921] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[1922] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[1923] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[1924] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[1925] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[1926] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[1927] open  hs : 63 ≤ slope
[1928] open  ht : 139 ≤ slack
[1929] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[1930] open  g : IxCC.Fir.FunId
[1931] open  a : g ∈ ids
[1932] open  fd : IxCC.Fir.Fun
[1933] open  a : P.fun? g = some fd
[1934] open  a : g < P.size
[1935] open  a : n < cap
[1936] open  vs : List IxCC.Fir.Val
[1937] open  ws : List (Aiur.SourceValue F)
[1938] open  h : Aiur.Heap F
[1939] open  r : Aiur.SourceValue F
[1940] open  h' : Aiur.Heap F
[1941] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[1942] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[1943] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[1944] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[1945] open  {front} : Option IxCC.AiurBackend.Driver.Front
[1946] open  {fold} : Bool
[1947] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[1948] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[1949] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1950] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1951] open  a : l.loweredRaw? = some lp
[1952] open  a : l.loweredPreFuse? = some run
[1953] open  a : l.paramsDesc? = some desc
[1954] open  a : l.bigNatPlan.isEmpty = false
[1955] open (local)  f : IxCC.Fir.FunId
[1956] open (local)  a : f ∉ l.boundFunIds
[1957] open (local)  vs : List IxCC.Fir.Val
[1958] open (local)  a : f ∈ l.boundFunIds
[1959] open (local)  fd : IxCC.Fir.Fun
[1960] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1961] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[1962] open (local)  d' : ℕ
[1963] open (local)  a : d' < cap
[1964] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[1965] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[1966] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[1967] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[1968] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[1969] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[1970] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1971] open (local)  a : guard.allowed f vs
[1972] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[1973] open  f : IxCC.Fir.FunId
[1974] open  a : f ∈ ids
[1975] open  a : P.fun? f = some fd
[1976] open  a : f < P.size
[1977] open  d' : ℕ
[1978] open  a : d' < cap
[1979] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[1980] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[1981] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1982] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[1983] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1984] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1985] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1986] open (local)  a : l.loweredRaw? = some lp
[1987] open (local)  a : l.loweredPreFuse? = some run
[1988] open (local)  a : l.paramsDesc? = some desc
[1989] open (local)  a : l.bigNatPlan.isEmpty = false
[1990] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1991] open (local)  a : sp ∈ w.2.2.2.2.2
[1992] open (local)  g : IxCC.Fir.FunId
[1993] open (local)  a : g ∈ l.boundFunIds
[1994] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[1995] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[1996] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[1997] open  a : f ∈ l.boundFunIds
[1998] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1999] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[2000] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[2001] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[2002] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[2003] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[2004] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[2005] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[2006] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2007] open  {w} : Aiur.Generic.SourceSemantics.World F
[2008] open  {vs} : List IxCC.Fir.Val
[2009] open  {ws} : List (Aiur.SourceValue F)
[2010] open  {h} : Aiur.Heap F
[2011] open  {h'} : Aiur.Heap F
[2012] open  {r} : Aiur.SourceValue F
[2013] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[2014] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[2015] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[2016] open  hf : P.fun? g = some fd
[2017] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[2018] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[2019] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[2020] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2021] open  V₀ : Type w
[2022] open  [inst] : Ix.Kernel.SetTheory V₀
[2023] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[2024] open  {exe} : ByteArray
[2025] open  {bin} : ByteArray
[2026] open  {thm} : ByteArray
[2027] open  {eqs} : Option ByteArray
[2028] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[2029] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[2030] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[2031] open (local)  args : List (List ℕ)
[2032] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[2033] open (local)  s₀ : IxCC.X86.ByteEval.State
[2034] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[2035] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[2036] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[2037] open (local)  e : IxCC.X86.Exe.Process.Sys
[2038] open (local)  a : e ∈ σ
[2039] open (local)  s : IxCC.X86.ByteEval.State
[2040] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[2041] open (local)  a : IxCC.X86.Word
[2042] open (local)  a : ¬IxCC.Correct.Writable exe a
[2043] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[2044] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[2045] open (local)  fd : IxCC.X86.Word
[2046] open (local)  b : List UInt8
[2047] open (local)  r : IxCC.X86.Word
[2048] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[2049] open (local)  N : Ix.Kernel.Model V out.t.kenv
[2050] open  {externTable} : IxCC.X86.ExternTable
[2051] open  {extractAddrNames} : IxCC.Ixon.V3.Env → Std.HashMap IxCC.Ixon.Address (List String)
[2052] open  {extEnv?} : Option ByteArray
[2053] open  {extEq?} : Option ByteArray
[2054] open  {ll} : IxCC.Rt.Rc.Array.ListLayout
[2055] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedV4
[2056] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames exe extEnv? extEq? limits ll = Except.ok vg
[2057] open (local)  a : extEnv? = some b
[2058] open (local)  V : Type u
[2059] open (local)  a : 64 ≤ i
[2060] open (local)  a : i < ce.checked.bytes.size
[2061] open (local)  a : IxCC.Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore
[2062] open (local)  M : Ix.Kernel.Model V (IxCC.Correct.EnvReading.ofAccepted acc).kenv
[2063] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = Except.ok vg
[2064] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGrounded
[2065] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = Except.ok vg
[2066] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
[2067] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = Except.ok vg
[2068] open (local)  M : Ix.Kernel.Model V r.kenv
[2069] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
[2070] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = Except.ok vg
[2071] open  {front} : IxCC.AiurBackend.Driver.Front
[2072] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[2073] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[2074] open  {groups} : List (String × List String)
[2075] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[2076] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2077] open  {entryIdx} : ℕ
[2078] open  {packageBytes} : ByteArray
[2079] open  {sourceBytes} : ByteArray
[2080] open  {pinnedPkgDigest} : ByteArray
[2081] open  {pinnedVkDigest} : ByteArray
[2082] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[2083] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[2084] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[2085] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[2086] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[2087] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2088] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[2089] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2090] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[2091] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[2092] open (local)  out : A → ByteArray × ByteArray × ByteArray
[2093] open (local)  a : work ≤ 2 ^ 60
[2094] open (local)  a : work ≤ 2 ^ 80
[2095] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2096] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[2097] open  {frontF} : IxCC.AiurBackend.Driver.Front
[2098] open  {idxF} : ℕ
[2099] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[2100] open  {ptrSlopeF} : ℕ
[2101] open  {ptrSlackF} : ℕ
[2102] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[2103] open  {groupsF} : List (String × List String)
[2104] open  {idF} : String → Except String ℕ
[2105] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[2106] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2107] open  {entryIdxF} : ℕ
[2108] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[2109] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2110] open  {packageBytesF} : ByteArray
[2111] open  {vkBytesF} : ByteArray
[2112] open  {sourceBytesF} : ByteArray
[2113] open  {pinnedPkgDigestF} : ByteArray
[2114] open  {pinnedVkDigestF} : ByteArray
[2115] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[2116] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[2117] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[2118] open  hsysF : keyF.toPinnedSystem = some sysF
[2119] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[2120] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[2121] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[2122] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[2123] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[2124] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[2125] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[2126] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2127] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2128] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[2129] open  hblF : keyF.params.logBlowup = 2
[2130] open  hqnF : 128 ≤ keyF.params.numQueries
[2131] open  hqpowF : keyF.params.queryPowBits = 20
[2132] open  {frontV} : IxCC.AiurBackend.Driver.Front
[2133] open  {idxV} : ℕ
[2134] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[2135] open  {ptrSlopeV} : ℕ
[2136] open  {ptrSlackV} : ℕ
[2137] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[2138] open  {groupsV} : List (String × List String)
[2139] open  {idV} : String → Except String ℕ
[2140] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[2141] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2142] open  {entryIdxV} : ℕ
[2143] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[2144] open  {packageBytesV} : ByteArray
[2145] open  {vkBytesV} : ByteArray
[2146] open  {sourceBytesV} : ByteArray
[2147] open  {pinnedPkgDigestV} : ByteArray
[2148] open  {pinnedVkDigestV} : ByteArray
[2149] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[2150] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[2151] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[2152] open  hsysV : keyV.toPinnedSystem = some sysV
[2153] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[2154] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[2155] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[2156] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[2157] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[2158] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[2159] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2160] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[2161] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2162] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[2163] open  hblV : keyV.params.logBlowup = 2
[2164] open  hqnV : 128 ≤ keyV.params.numQueries
[2165] open  hqpowV : keyV.params.queryPowBits = 20
[2166] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2167] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[2168] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[2169] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[2170] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[2171] open (local)  a : work2 ≤ 2 ^ 60
[2172] open (local)  a : work2 ≤ 2 ^ 80
[2173] open  {rowCapF} : ℕ
[2174] open  {rowCapV} : ℕ
[2175] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2176] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[2177] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2178] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[2179] open  {fuelEraseMin} : ℕ
[2180] open  {constFold} : Bool
[2181] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[2182] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[2183] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2184] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[2185] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[2186] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[2187] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[2188] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[2189] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[2190] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2191] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[2192] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1706
[2193] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[2194] open  hFuel : fuelEraseMin = 4611686018427387903
[2195] open  hFold : constFold = true
[2196] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[2197] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[2198] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[2199] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[2200] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[2201] open  {u32D} : ℕ
[2202] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[2203] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[2204] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[2205] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[2206] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[2207] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[2208] open  {vcert} : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2209] open  {callableId} : String → ℕ
[2210] open  h : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[2211] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId idx = true
[2212] open  limit : cap ≤ 2 ^ 39
[2213] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2214] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2215] open (local)  a : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2216] open (local)  a : a ∈ (vcert.base.compiled.traceROM rom).entries
[2217] open (local)  b : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2218] open (local)  a : b ∈ (vcert.base.compiled.traceROM rom).entries
[2219] open (local)  a : a.2.type = b.2.type
[2220] open  {row} : List Ix.Cert.MultiStark.Fp
[2221] open  verified : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2222] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑k.vmIdx = true
[2223] open  vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2224] open  {args} : List Ix.Cert.MultiStark.Fp
[2225] open  {vrows} : List (Aiur.Optimized.Vectorize.VecPlanRow Ix.Cert.MultiStark.Fp)
[2226] open  romBound : rom.entries.length ≤ cap
[2227] open  signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2228] open  rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root = Aiur.Circuit.Erasure.message vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2229] open  outside : root.channel ∉ vcert.base.cfg.names
[2230] open  rowBound : vcert.vplan.weightedRowCount vrows ≤ cap
[2231] open  capBound : cap ≤ 2 ^ 39
[2232] open  checked : vcert.vplan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root vrows = Except.ok ()
[2233] open  arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field args))
[2234] open  decoded : Aiur.WireValue.decode vcert.base.specialized.program.enums output = some (Aiur.Value.tuple Ix.Cert.MultiStark.Fp [])
[2235] open  names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup
[2236] open  widths : List ℕ
[2237] open  nodup : widths.Nodup
[2238] open  layout : Aiur.MultiStarkSpec.RomLayout
[2239] open  isZk : Bool
[2240] open  numQueries : ℕ
[2241] open  intervals : ℕ → List (ℕ × ℕ)
[2242] open  disjoint : ∀ w ∈ widths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (intervals w)
[2243] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace Ix.Cert.MultiStark.Fp)
[2244] open  satisfied : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries Aiur.MultiStarkSpec.LookupGroupPolicy.friAware root (Aiur.MultiStarkBridge.memsegPreambleLedger widths intervals) traces
[2245] open  rowBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ cap
[2246] open  romBound : (Aiur.MultiStarkBridge.extractWidthROM widths layout (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ cap
[2247] open  budget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries) traces < Aiur.Library.U32.Goldilocks.modulus
[2248] open  romCount : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w layout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) widths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
[2249] open  widthBound : ∀ w ∈ widths, w < Aiur.Library.U32.Goldilocks.modulus
[2250] open  memBound : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[2251] open  shaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system) (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true
[2252] open  initial : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) root = Except.ok ()
[2253] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf source entry id
[2254] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert
[2255] open  {rows} : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[2256] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2257] open  rowBound : rows.length ≤ cap
[2258] open  cells : Aiur.HeapInROM (cert.compiled.traceROM rom) heap
[2259] open  trace : (cert.compiled.traceROM rom).Valid
[2260] open  vm : Aiur.Generic.OpenSource.EvalFnBounded source.world (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) entry (List.map Aiur.Value.field (List.ofFn (IxVM.Refinement.packDigest (Address.b2m16 claim.ser)))) [] (Aiur.Value.tuple []) heap
[2261] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[2262] open (local)  a : kv ∈ p.consts
[2263] open (local)  a : kv ∈ p.blobs
[2264] open (local)  a : kv ∈ p.roles
[2265] open (local)  a : kv ∈ p.trees
[2266] open (local)  a : kv ∈ p.advice
[2267] open (local)  z : Bool
[2268] open (local)  key : ByteArray
[2269] open (local)  allowed : ByteArray
[2270] open (local)  other : ByteArray
[2271] open (local)  idx : Ix.Cert.Aggr.V7Child.EntryIndex
[2272] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope z key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) rootEnv = Except.ok ()
[2273] open  ok : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2274] open (local)  old : Ix.Cert.IxVMBridge.Digest8
[2275] open  execution : IxCCAiur.IxVM.V7VerifiedLeaf.Applied cap cert env
[2276] open  {idx} : Ix.Cert.Aggr.V7Child.EntryIndex
[2277] open  {d} : Ix.Cert.IxVMBridge.Digest16
[2278] open  h : Ix.Cert.IxVMBridge.ClaimsFor (↑idx) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[2279] open  {h} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2280] open  {h'} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2281] open  wrap : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[2282] open  a : Address
[2283] open  size : a.hash.size = 64
[2284] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[2285] open  compiled : Aiur.Optimized.GenericArtifact specialized
[2286] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[2287] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[2288] open  a : cfg.bits ≤ 24
[2289] open  a : plan.WellFormedActivation
[2290] open  {rom} : Aiur.WidthROM IxVM_A.F
[2291] open  a : rom.Valid
[2292] open  a : rom.entries.length ≤ 2 ^ 39
[2293] open  d : IxVM.Refinement.Digest
[2294] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[2295] open  {output} : Aiur.WireValue IxVM_A.F
[2296] open  {result} : Aiur.Value IxVM_A.F
[2297] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2298] open  {root} : Aiur.Circuit.Message IxVM_A.F
[2299] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2300] open  a : root.channel ∉ cfg.names
[2301] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[2302] open  a : rows.length ≤ 2 ^ 39
[2303] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[2304] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[2305] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[2306] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[2307] open (local)  v : Aiur.SourceValue IxVM_A.F
[2308] open  {G} : CompressWrapPureG.ByteOracleFn
[2309] open  {idxA} : ℕ
[2310] open  {k} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest
[2311] open  {kb} : ByteArray
[2312] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2313] open  {ad} : StarkWire.Digest32Words
[2314] open  {od} : StarkWire.Digest32Words
[2315] open  {r} : Aiur.SourceValue MultiStark.F
[2316] open  {t} : Aiur.Heap MultiStark.F
[2317] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2318] open  {log} : List Oracle.ObsFnGBridge.V6Entry
[2319] open  hShapes : Refine.Aggr.FixedParent.check s = true
[2320] open  hChecks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2321] open  hPolFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true
[2322] open  hChFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true
[2323] open  hShardFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true
[2324] open  hValid : WireBridge.FixedChild.checkKey kb = true
[2325] open  hTable : WireBridge.FixedChild.tableFor kb = some tbl
[2326] open  hKlen : kb.size < 2 ^ 40
[2327] open  hkbV : kb = Oracle.RelativizedAggrCore.setupVkV kV k
[2328] open  hAuth : Refine.Aggr.WordsCanon ad
[2329] open  hOut : Refine.Aggr.WordsCanon od
[2330] open  hOb : Oracle.ObsFnGBridge.ObsFnV6 s.world G "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] r t cs log
[2331] open  hBound : Refine.FieldArgsBounded cs Refine.callBound
[2332] open  hSamp : RefineG.Transcript.SampleBoundG G 64 cs
[2333] open  checks : Oracle.FixedExecDischarge.FrameChecks s G kb ad od r t cs log kA kV idxA k
[2334] open (local)  sl : Bool × StarkWire.Digest32Words
[2335] open (local)  a : sl ∈ slots
[2336] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[2337] open (local)  a : c ∈ children
[2338] open  {children} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[2339] open  {calls} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2340] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2341] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2342] open  h : Oracle.RelativizedAggr.FixedParentObservedG kA kV idxA children calls k l n
[2343] open (local)  site : Oracle.RelativizedAggr.ChildSite
[2344] open (local)  a : site ∈ sites
[2345] open (local)  a : c ∈ recovered
[2346] open (local)  a : c ∈ children k l n
[2347] open (local)  x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput
[2348] open (local)  y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x
[2349] open (local)  a : List.dlookup x (calls k l n c) = some y
[2350] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog log) = some y
[2351] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[2352] open  a : c ∈ children k l n
[2353] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog childTr) = some y
[2354] open  {blob} : List UInt8
[2355] open  {shape} : ℕ
[2356] open  {slots} : List (Bool × StarkWire.Digest32Words)
[2357] open  {nodes} : List Ix.Cert.Aggr.Recursion.ByteNode
[2358] open  frame : Oracle.FixedExecDischarge.Frame s G kb ad od r t cs log blob shape slots
[2359] open  reads : List.Forall₂ (Oracle.FixedExecDischarge.SlotRead G kb (Refine.Aggr.FixedAllowed.params blob) ad log) slots nodes
[2360] open (local)  a : shape = 0 ∨ shape = 1 ∨ shape = 12
[2361] open (local)  a : 2 ≤ shape
[2362] open (local)  a : shape ≤ 9
[2363] open (local)  a : nodes = []
[2364] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[2365] open (local)  c : StarkWire.U64List
[2366] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2367] open (local)  a : StarkWire.u64ListLen c ≤ 18
[2368] open  {C} : StarkWire.SysCircuitList
[2369] open  {I} : StarkWire.OptIdxList
[2370] open  {A} : StarkWire.NatList
[2371] open  {av} : Aiur.SourceValue MultiStark.F
[2372] open  {idv} : Aiur.SourceValue MultiStark.F
[2373] open  {prv} : Aiur.SourceValue MultiStark.F
[2374] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[2375] open  ha : Refine.RepNatList h A av
[2376] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[2377] open  {vi} : Aiur.SourceValue MultiStark.F
[2378] open  {ai} : Aiur.SourceValue MultiStark.F
[2379] open  {aidx} : Aiur.SourceValue MultiStark.F
[2380] open  {vb} : Aiur.SourceValue MultiStark.F
[2381] open  {dh} : Aiur.SourceValue MultiStark.F
[2382] open  {vpd} : Aiur.SourceValue MultiStark.F
[2383] open  {addr1} : Aiur.SourceValue MultiStark.F
[2384] open  {as1} : Aiur.SourceValue MultiStark.F
[2385] open  {w1} : Aiur.SourceValue MultiStark.F
[2386] open  {as2} : Aiur.SourceValue MultiStark.F
[2387] open  {addr2} : Aiur.SourceValue MultiStark.F
[2388] open  {as3} : Aiur.SourceValue MultiStark.F
[2389] open  {w2} : Aiur.SourceValue MultiStark.F
[2390] open  {astop} : Aiur.SourceValue MultiStark.F
[2391] open  {mV} : Aiur.Heap MultiStark.F
[2392] open  {mA} : Aiur.Heap MultiStark.F
[2393] open  {m1} : Aiur.Heap MultiStark.F
[2394] open  {mh} : Aiur.Heap MultiStark.F
[2395] open  {mpd} : Aiur.Heap MultiStark.F
[2396] open  {m2} : Aiur.Heap MultiStark.F
[2397] open  {m3} : Aiur.Heap MultiStark.F
[2398] open  {m4} : Aiur.Heap MultiStark.F
[2399] open  {m5} : Aiur.Heap MultiStark.F
[2400] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2401] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2402] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2403] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2404] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2405] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2406] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2407] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2408] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2409] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[2410] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[2411] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[2412] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[2413] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[2414] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[2415] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[2416] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[2417] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[2418] open  {B} : StarkWire.BatchProof
[2419] open  {bv} : Aiur.SourceValue MultiStark.F
[2420] open  {found} : Aiur.SourceValue MultiStark.F
[2421] open  checked : Refine.Aggr.FixedBatch.check s = true
[2422] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[2423] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[2424] open  rep : Refine.RepBatch h B bv
[2425] open  ok : Refine.ProofDes.BatchProofOk 1 B
[2426] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[2427] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[2428] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[2429] open  {cb} : ByteArray
[2430] open  key : WireBridge.FixedChild.checkKey kb = true
[2431] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2432] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[2433] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[2434] open  {pb} : ByteArray
[2435] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[2436] open  {dv} : Aiur.SourceValue MultiStark.F
[2437] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[2438] open (local)  name : String
[2439] open (local)  a : name ∈ Refine.retainedNames
[2440] open (local)  X : StarkWire.U64ListList
[2441] open (local)  a : Refine.RepU64ListList t X found
[2442] open  {d} : Refine.Aggr.B2M16.Addr64
[2443] open  {key} : Aiur.SourceValue MultiStark.F
[2444] open  {da} : Aiur.SourceValue MultiStark.F
[2445] open  {ad} : Aiur.SourceValue MultiStark.F
[2446] open  {out} : Aiur.SourceValue MultiStark.F
[2447] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[2448] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[2449] open  index : Refine.Canon idx
[2450] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[2451] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[2452] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[2453] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2454] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[2455] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[2456] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[2457] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[2458] open (local)  a : kb.size < 2 ^ 40
[2459] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[2460] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[2461] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[2462] open  klen : kb.size < 2 ^ 40
[2463] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[2464] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[2465] open  {spec} : Aiur.SourceValue MultiStark.F
[2466] open  {binding} : Aiur.SourceValue MultiStark.F
[2467] open  {cert} : Aiur.SourceValue MultiStark.F
[2468] open  ok : Refine.Aggr.FixedBinding.check s = true
[2469] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[2470] open  {od} : Aiur.SourceValue MultiStark.F
[2471] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[2472] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[2473] open  {kind} : Aiur.SourceValue MultiStark.F
[2474] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[2475] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[2476] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[2477] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[2478] open  valid : WireBridge.FixedChild.checkKey kb = true
[2479] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[2480] open  {hv} : Aiur.SourceValue MultiStark.F
[2481] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[2482] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[2483] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2484] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[2485] open  hh : Refine.RepShardHeaderList h B.headers hv
[2486] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[2487] open  ok : Refine.Aggr.FixedChallenge.check s = true
[2488] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[2489] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[2490] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[2491] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[2492] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[2493] open  {mv} : Aiur.SourceValue MultiStark.F
[2494] open  {nv} : Aiur.SourceValue MultiStark.F
[2495] open  {z} : Aiur.SourceValue MultiStark.F
[2496] open  {l} : Aiur.SourceValue MultiStark.F
[2497] open  {f} : Aiur.SourceValue MultiStark.F
[2498] open  {input} : Aiur.SourceValue MultiStark.F
[2499] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2500] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[2501] open  sample : Refine.Lenient.SampleBound 64 calls
[2502] open  hm : Refine.RepBatchMessageList h B.messages mv
[2503] open  hn : Refine.RepOpenedRound h B.pinned nv
[2504] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[2505] open  {NA} : ℕ
[2506] open  {NV} : ℕ
[2507] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2508] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2509] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[2510] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[2511] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[2512] open  {dA} : Cryptix.CertiFRI.P3.Digest
[2513] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[2514] open  hrA : kA.preprocessedCommit = some #[d₀]
[2515] open  hwA : kA.wireOk = true
[2516] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[2517] open  hkey : node.1 = vkA
[2518] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[2519] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[2520] open  hne : dA ≠ d₀
[2521] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[2522] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[2523] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[2524] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[2525] open  hrV : kV.preprocessedCommit = some #[rootV]
[2526] open  hidxV : ap.verifyIdx = idxV
[2527] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[2528] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2529] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[2530] open  hrA : kA.preprocessedCommit = some #[rootA]
[2531] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[2532] open  hidxA : ap.aggrIdx = idxA
[2533] open  hkSize : vkA.size < 2 ^ 40
[2534] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[2535] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[2536] open (local)  a : node.2.2.size < 2 ^ 40
[2537] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2538] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[2539] open  hsize : node.2.2.size < 2 ^ 40
[2540] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[2541] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[2542] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[2543] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[2544] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[2545] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[2546] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2547] open  {n} : Aiur.Heap MultiStark.F
[2548] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2549] open  {v} : Aiur.SourceValue MultiStark.F
[2550] open  {a} : Aiur.Heap MultiStark.F
[2551] open  {b} : Aiur.Heap MultiStark.F
[2552] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2553] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2554] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2555] open  claims : Refine.Aggr.FixedClaims.check s = true
[2556] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[2557] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[2558] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[2559] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[2560] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[2561] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[2562] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[2563] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[2564] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[2565] open  {sys} : Aiur.SourceValue MultiStark.F
[2566] open  {allowed} : Aiur.SourceValue MultiStark.F
[2567] open  {unit} : Aiur.SourceValue MultiStark.F
[2568] open  {mid} : Aiur.Heap MultiStark.F
[2569] open  {child} : Aiur.Heap MultiStark.F
[2570] open  {d} : Aiur.Heap MultiStark.F
[2571] open  {e} : Aiur.Heap MultiStark.F
[2572] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2573] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2574] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2575] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2576] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[2577] open  idx : Refine.Canon ap.aggrIdx
[2578] open  adOk : Refine.Aggr.WordsCanon ad
[2579] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[2580] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[2581] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[2582] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[2583] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[2584] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[2585] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[2586] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[2587] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[2588] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[2589] open  sample : Refine.Lenient.SampleBound 64 childCalls
[2590] open (local)  a : pb.size < 2 ^ 40
[2591] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[2592] open  ok : Refine.Aggr.FixedComp.check s = true
[2593] open  steps : Refine.Aggr.FixedComp.Steps s
[2594] open  {c} : StarkWire.SysCircuit
[2595] open  {row} : Array ℕ
[2596] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[2597] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[2598] open  hw : Refine.StarkVerifier.CircuitWf c
[2599] open  {ctx} : CompressWrapPure.EvalCtx
[2600] open  {lch} : StarkWire.ExtGl
[2601] open  {fch} : StarkWire.ExtGl
[2602] open  {accp} : StarkWire.ExtGl
[2603] open  {naccp} : StarkWire.ExtGl
[2604] open  {alpha} : StarkWire.ExtGl
[2605] open  {inorm} : ℕ
[2606] open  {vm} : Aiur.SourceValue MultiStark.F
[2607] open  {vmn} : Aiur.SourceValue MultiStark.F
[2608] open  {vp} : Aiur.SourceValue MultiStark.F
[2609] open  {vpn} : Aiur.SourceValue MultiStark.F
[2610] open  {vs2} : Aiur.SourceValue MultiStark.F
[2611] open  {vs2n} : Aiur.SourceValue MultiStark.F
[2612] open  {vpub} : Aiur.SourceValue MultiStark.F
[2613] open  {vf} : Aiur.SourceValue MultiStark.F
[2614] open  {vl} : Aiur.SourceValue MultiStark.F
[2615] open  {vt} : Aiur.SourceValue MultiStark.F
[2616] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[2617] open  hfch : Refine.ExtOk fch
[2618] open  halpha : Refine.ExtOk alpha
[2619] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[2620] open  code : Refine.Aggr.FixedDispatch.check s = true
[2621] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[2622] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[2623] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[2624] open  args : Refine.FieldArgsBounded cs Refine.callBound
[2625] open  sample : Refine.Lenient.SampleBound 64 cs
[2626] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[2627] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[2628] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[2629] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2630] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2631] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[2632] open  hfalse : ¬ExtStmt od
[2633] open (local)  kind : Bool
[2634] open (local)  d : StarkWire.Digest32Words
[2635] open  hlo : 2 ≤ shape
[2636] open  hhi : shape ≤ 9
[2637] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[2638] open  ok : Refine.Aggr.FixedEntry.check s = true
[2639] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[2640] open  {ns} : StarkWire.SysNodeList
[2641] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[2642] open  ok : Refine.Aggr.FixedEval.check s = true
[2643] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[2644] open  {f} : ℕ
[2645] open  hi : i < StarkWire.sysNodeListLen ns
[2646] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[2647] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[2648] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[2649] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2650] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[2651] open  samples : Refine.Lenient.SampleBound 64 cs
[2652] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[2653] open (local)  a : Refine.Lenient.SampleBound 64 vc
[2654] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[2655] open  {args} : StarkWire.NatList
[2656] open  {gv} : CompressWrapPure.ExtTriple
[2657] open  {vg0} : Aiur.SourceValue MultiStark.F
[2658] open  {vg1} : Aiur.SourceValue MultiStark.F
[2659] open  {vg2} : Aiur.SourceValue MultiStark.F
[2660] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[2661] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[2662] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[2663] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[2664] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[2665] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[2666] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[2667] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[2668] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[2669] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[2670] open  hb : base < 2 ^ 32
[2671] open  hi : Refine.Canon i
[2672] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2673] open  {a} : Refine.Aggr.B2M16.Addr64
[2674] open  {expected} : Refine.Aggr.B2M16.Addr64
[2675] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[2676] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[2677] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[2678] open  {tl} : StarkWire.U64List
[2679] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[2680] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[2681] open  {kindV} : Aiur.SourceValue MultiStark.F
[2682] open  {aV} : Refine.Aggr.B2M16.Addr64
[2683] open  {aA} : Refine.Aggr.B2M16.Addr64
[2684] open  hdv : kindV = Aiur.Value.field 0 → Refine.Aggr.B2M16.RepAddr64 h aV dv
[2685] open  hda : kindV ≠ Aiur.Value.field 0 → Refine.Aggr.B2M16.RepAddr64 h aA da
[2686] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs
[2687] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[2688] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[2689] open  {lcount} : ℕ
[2690] open  {k} : ℕ
[2691] open  {inj} : CompressWrapPure.ExtTriple
[2692] open  {bv} : CompressWrapPure.ExtTriple
[2693] open  ok : Refine.Aggr.FixedLogup.check s = true
[2694] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[2695] open  hlc : lcount < 2 ^ 16
[2696] open  hk1 : 1 ≤ k
[2697] open  hk : k ≤ 8
[2698] open  hgv : Refine.StarkVerifier.TripOk gv
[2699] open  lks : StarkWire.SysLookupList
[2700] open  {acc} : StarkWire.ExtGl
[2701] open  {g} : ℕ
[2702] open  {rem} : ℕ
[2703] open  {p0} : StarkWire.ExtGl
[2704] open  {p1} : StarkWire.ExtGl
[2705] open  {p2} : StarkWire.ExtGl
[2706] open  {r0} : StarkWire.ExtGl
[2707] open  {r1} : StarkWire.ExtGl
[2708] open  {r2} : StarkWire.ExtGl
[2709] open  hacc : Refine.ExtOk acc
[2710] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[2711] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[2712] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[2713] open  hg : g ≤ j
[2714] open  hr1 : 1 ≤ rem
[2715] open  hrk : rem ≤ k
[2716] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[2717] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[2718] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2719] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[2720] open  hi : i < tbl.circuits.size
[2721] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[2722] open  {base} : Aiur.SourceValue MultiStark.F
[2723] open  {zeros} : Aiur.SourceValue MultiStark.F
[2724] open  {nzeros} : Aiur.SourceValue MultiStark.F
[2725] open  {md} : Aiur.SourceValue MultiStark.F
[2726] open  {lookup} : Aiur.SourceValue MultiStark.F
[2727] open  {nlk} : Aiur.SourceValue MultiStark.F
[2728] open  {k} : Aiur.SourceValue MultiStark.F
[2729] open  {mw} : Aiur.SourceValue MultiStark.F
[2730] open  {pw} : Aiur.SourceValue MultiStark.F
[2731] open  {ph} : Aiur.SourceValue MultiStark.F
[2732] open  {s2w} : Aiur.SourceValue MultiStark.F
[2733] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[2734] open  atCircuit : C.toL[i]? = some c
[2735] open  p0 : Aiur.projectValue out 0 = Except.ok base
[2736] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[2737] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[2738] open  p4 : Aiur.projectValue out 4 = Except.ok md
[2739] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[2740] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[2741] open  p7 : Aiur.projectValue out 7 = Except.ok k
[2742] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[2743] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[2744] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[2745] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[2746] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[2747] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[2748] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[2749] open  a : i < StarkWire.sysNodeListLen ns
[2750] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[2751] open  {S} : StarkWire.SysKey
[2752] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[2753] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[2754] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[2755] open  {ids} : StarkWire.NatList
[2756] open  {circs} : StarkWire.SysCircuitList
[2757] open  {pis} : StarkWire.OptIdxList
[2758] open  {lds} : StarkWire.NatList
[2759] open  {accs} : StarkWire.ExtGlList
[2760] open  {s1} : StarkWire.OpenedRound
[2761] open  {s2} : StarkWire.OpenedRound
[2762] open  {q} : StarkWire.OpenedRound
[2763] open  {po} : StarkWire.PreprocessedOpt
[2764] open  {zeta} : StarkWire.ExtGl
[2765] open  {vc} : Aiur.SourceValue MultiStark.F
[2766] open  {va} : Aiur.SourceValue MultiStark.F
[2767] open  {v1} : Aiur.SourceValue MultiStark.F
[2768] open  {v2} : Aiur.SourceValue MultiStark.F
[2769] open  {vpo} : Aiur.SourceValue MultiStark.F
[2770] open  {vq} : Aiur.SourceValue MultiStark.F
[2771] open  {vaccp} : Aiur.SourceValue MultiStark.F
[2772] open  {vlch} : Aiur.SourceValue MultiStark.F
[2773] open  {vfch} : Aiur.SourceValue MultiStark.F
[2774] open  {valpha} : Aiur.SourceValue MultiStark.F
[2775] open  {vzeta} : Aiur.SourceValue MultiStark.F
[2776] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[2777] open  _hc : Refine.RepNatList h ids vc
[2778] open  _hp : Refine.RepOptIdxList h pis vp
[2779] open  _hl : Refine.RepNatList h lds vl
[2780] open  _ha : Refine.RepExtList h accs va
[2781] open  _h1 : Refine.RepOpenedRound h s1 v1
[2782] open  _h2 : Refine.RepOpenedRound h s2 v2
[2783] open  _hpo : Refine.RepPrepOpt h po vpo
[2784] open  _hq : Refine.RepOpenedRound h q vq
[2785] open  _haccp : Refine.RepExt h accp vaccp
[2786] open  _hlch : Refine.RepExt h lch vlch
[2787] open  _hfch : Refine.RepExt h fch vfch
[2788] open  _halpha : Refine.RepExt h alpha valpha
[2789] open  _hzeta : Refine.RepExt h zeta vzeta
[2790] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[2791] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[2792] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[2793] open  {lk} : Aiur.SourceValue MultiStark.F
[2794] open  {rk} : Aiur.SourceValue MultiStark.F
[2795] open  ok : Refine.Aggr.FixedPair.check s = true
[2796] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2797] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2798] open  {out} : StarkWire.Digest32Words
[2799] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[2800] open (local)  a : child = Refine.Aggr.wordsV d
[2801] open (local)  a : Refine.Aggr.WordsCanon d
[2802] open (local)  a : Refine.Aggr.WordsCanon out
[2803] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2804] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[2805] open  vi : Refine.Canon ap.verifyIdx
[2806] open  ai : Refine.Canon ap.aggrIdx
[2807] open  auth : Refine.Aggr.WordsCanon ad
[2808] open  recursive : Bool
[2809] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[2810] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[2811] open  hc : c.QueryBound Q
[2812] open  code : Refine.Aggr.FixedParent.check s = true
[2813] open  output : Refine.Aggr.WordsCanon od
[2814] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[2815] open (local)  a : shape < 10
[2816] open (local)  a : 10 ≤ shape
[2817] open (local)  a : shape ≤ 12
[2818] open (local)  a : 13 ≤ shape
[2819] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[2820] open  samples : Refine.Aggr.FixedSamples.check cs = true
[2821] open  {H} : StarkWire.ShardHeaderList
[2822] open  {P} : StarkWire.OpenedRound
[2823] open  {pv} : Aiur.SourceValue MultiStark.F
[2824] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[2825] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[2826] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[2827] open  hP : Refine.StarkVerifier.RepRound h P pv
[2828] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[2829] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[2830] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[2831] open  {pins} : StarkWire.ExtGlListList
[2832] open  a : Refine.RepNatList h A av
[2833] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[2834] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2835] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[2836] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[2837] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[2838] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[2839] open  valid : Refine.ProofDes.BatchProofOk 1 B
[2840] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[2841] open  {c} : StarkWire.DigestBytesList
[2842] open  ok : Refine.Aggr.FixedPrep.check s c = true
[2843] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[2844] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[2845] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[2846] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2847] open  {vk} : Refine.Aggr.B2M16.Addr64
[2848] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[2849] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[2850] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[2851] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[2852] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2853] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[2854] open  {out} : StarkWire.ByteList
[2855] open  {pb} : StarkWire.ByteList
[2856] open  {pre} : Refine.Range.Preamble
[2857] open  {c} : Aiur.Heap MultiStark.F
[2858] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[2859] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2860] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[2861] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2862] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[2863] open  hh : Refine.RepShardHeaderList b pre.headers hv
[2864] open  hm : Refine.RepBatchMessageList b pre.messages mv
[2865] open  hp : Refine.RepOpenedRound b pre.pinned pv
[2866] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[2867] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[2868] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[2869] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[2870] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[2871] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[2872] open (local)  {l} : StarkWire.ByteList
[2873] open (local)  {r} : StarkWire.ByteList
[2874] open (local)  {ls} : List StarkWire.ByteList
[2875] open (local)  {rs} : List StarkWire.ByteList
[2876] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[2877] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[2878] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[2879] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[2880] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[2881] open  {bytes} : List StarkWire.ByteList
[2882] open  {xs} : List StarkWire.ByteList
[2883] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2884] open  nc : ¬Refine.Range.Collision64 xs
[2885] open  sub : bytes ⊆ xs
[2886] open (local)  {pb} : StarkWire.ByteList
[2887] open (local)  {pre} : Refine.Range.Preamble
[2888] open (local)  a : pb ∈ xs
[2889] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2890] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[2891] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[2892] open (local)  {out} : StarkWire.ByteList
[2893] open (local)  {bytes} : List StarkWire.ByteList
[2894] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[2895] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2896] open  {c} : StarkWire.U64List
[2897] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[2898] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[2899] open  width : StarkWire.u64ListLen c = 18
[2900] open  channel : AggregatePure.aggrClaimField c 0 = 1
[2901] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[2902] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[2903] open  ok : Refine.Aggr.FixedRomPull.check s = true
[2904] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[2905] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[2906] open  baseOk : base < 2 ^ 32
[2907] open  canon : Refine.Canon i
[2908] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2909] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[2910] open  hit : tbl.circuits[i]? = some row
[2911] open  {zs} : StarkWire.NatList
[2912] open  ok : Refine.Aggr.FixedRoots.check s = true
[2913] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[2914] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[2915] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[2916] open  hacc : Refine.RepExt h acc va
[2917] open  halpha : Refine.RepExt h alpha valpha
[2918] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[2919] open  ok : Refine.Aggr.FixedSamples.check cs = true
[2920] open  {st} : CompressWrapPure.ChallengerState
[2921] open  {ip} : Aiur.SourceValue MultiStark.F
[2922] open  {op} : Aiur.SourceValue MultiStark.F
[2923] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2924] open  a : ∀ c ∈ cs', c ∈ cs
[2925] open  a : Refine.Transcript.ChRep h st ip op
[2926] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[2927] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[2928] open (local)  a : j < k
[2929] open (local)  a : j ≤ k
[2930] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[2931] open  {hd} : StarkWire.ShardHeader
[2932] open  {shard} : ℕ
[2933] open  {q} : StarkWire.ShardProof
[2934] open  {inp} : StarkWire.ByteList
[2935] open  {z0} : StarkWire.ExtGl
[2936] open  {qv} : Aiur.SourceValue MultiStark.F
[2937] open  {iv} : Aiur.SourceValue MultiStark.F
[2938] open  {lv} : Aiur.SourceValue MultiStark.F
[2939] open  {fv} : Aiur.SourceValue MultiStark.F
[2940] open  {zv} : Aiur.SourceValue MultiStark.F
[2941] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[2942] open  ood : Refine.Aggr.FixedShard.Ood s S
[2943] open  hSok : Refine.StarkVerifier.SysOk S
[2944] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[2945] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[2946] open  hHd : Refine.RepShardHeader h hd hv
[2947] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[2948] open  hShard : shard < 2 ^ 32
[2949] open  hQ : Refine.RepProof h q qv
[2950] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[2951] open  hInp : Refine.RepBytes h inp iv
[2952] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[2953] open  hLch : Refine.RepExt h lch lv
[2954] open  hFch : Refine.RepExt h fch fv
[2955] open  hZ0 : Refine.RepExt h z0 zv
[2956] open  hPins : Refine.RepExtListList h pins nv
[2957] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2958] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[2959] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[2960] open  hb : Refine.StarkVerifier.Bounded cs
[2961] open  hsamp : Refine.Lenient.SampleBound fuel cs
[2962] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[2963] open  {acc} : Aiur.SourceValue MultiStark.F
[2964] open  a : calls ⊆ cs
[2965] open  a : Refine.RepShardHeaderList h B.headers hv
[2966] open  a : Refine.RepProofList h B.proofs pv
[2967] open  a : Refine.RepOpenedRound h B.pinned nv
[2968] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[2969] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[2970] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[2971] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[2972] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[2973] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[2974] open  {active} : StarkWire.SysCircuitList
[2975] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[2976] open  ha : Refine.RepNatList h ids idv
[2977] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[2978] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[2979] open  hp : Refine.RepExtListList h pins pv
[2980] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2981] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[2982] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[2983] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[2984] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[2985] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2986] open (local)  a : cs ∈ traces
[2987] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[2988] open (local)  a : rn ∈ recNodes
[2989] open (local)  a : rn.2.2.size < 2 ^ 40
[2990] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[2991] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2992] open (local)  a : cs ∈ sum.traces
[2993] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[2994] open (local)  a : lf ∈ sum.leaves
[2995] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[2996] open (local)  a : rn ∈ sum.recNodes
[2997] open (local)  ex : StarkWire.Digest32Words
[2998] open (local)  a : ex ∈ sum.externals
[2999] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[3000] open  hsome : read n = some step
[3001] open  hne : step.od ≠ od
[3002] open  hnone : read n = none
[3003] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[3004] open  vkA : ByteArray
[3005] open  blob : List UInt8
[3006] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[3007] open  od : StarkWire.Digest32Words
[3008] open  hread : read n = some step
[3009] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[3010] open  hod : step.od = od
[3011] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[3012] open (local)  a : blob' = blob
[3013] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[3014] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[3015] open (local)  a : nL.1 = vkA
[3016] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[3017] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[3018] open (local)  a : nR.1 = vkA
[3019] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[3020] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3021] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[3022] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[3023] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[3024] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3025] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[3026] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[3027] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[3028] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[3029] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[3030] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[3031] open  {d} : Ix.Cert.IxVMBridge.Digest8
[3032] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor8 idxV d node.2.1
[3033] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[3034] open  {cd} : StarkWire.Digest32Words
[3035] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[3036] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[3037] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3038] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[3039] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[3040] open  hs : kA.toPinnedSystem = some sysA
[3041] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[3042] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3043] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[3044] open (local)  a : c ∈ cs
[3045] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[3046] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[3047] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[3048] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[3049] open  {P} : Cryptix.CertiFRI.Stark.Profile
[3050] open  {balance} : Bool
[3051] open  {plain} : Bool
[3052] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[3053] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[3054] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[3055] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[3056] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[3057] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[3058] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[3059] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[3060] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[3061] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[3062] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[3063] open  a : i < 65536
[3064] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[3065] open  a : Refine.RepShardHeader h hd hv
[3066] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[3067] open  a : Refine.RepProof h q pv
[3068] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[3069] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[3070] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[3071] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[3072] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[3073] open  a : Refine.RepExtListList h pins nv
[3074] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[3075] open  ok : Refine.Aggr.FixedWeights.check s = true
[3076] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[3077] open  count : Refine.Canon tbl.circuits.size
[3078] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[3079] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[3080] open  {vm} : ByteArray
[3081] open  {aggr} : ByteArray
[3082] open  {n} : ByteArray × ByteArray × ByteArray
[3083] open  ok : Refine.Aggr.PinnedChild64 (Refine.Aggr.B2M16.allowedV64 (Aggr.allowedBlob vm vi aggr ai).data.toList) (Refine.Aggr.B2M16.allowedA64 (Aggr.allowedBlob vm vi aggr ai).data.toList) n
[3084] open  vm : ByteArray
[3085] open  aggr : ByteArray
[3086] open  vi : ℕ
[3087] open  ai : ℕ
[3088] open  {R} : Refine.Aggr.RepIface
[3089] open  L : Refine.Aggr.SliceLeaves R
[3090] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" [ad, od] [] r h cs
[3091] open (local)  a : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length
[3092] open  W' : Refine.Aggr.WeakLeaf R
[3093] open  a : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length
[3094] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey (Refine.Aggr.childDec R cs i).1 = some k
[3095] open (local)  a : Ix.Cert.MultiStark.Pinned.keyOk k = true
[3096] open (local)  a : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[3097] open (local)  a : WireBridge.keyRowWeightsMirrorOk k = true
[3098] open (local)  a : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (Refine.Aggr.childDec R cs i).1 = true
[3099] open (local)  a : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
[3100] open  {l} : Refine.Aggr.B2M16.Addr64
[3101] open  {r} : Refine.Aggr.B2M16.Addr64
[3102] open  {L} : List Refine.Aggr.B2M16.Addr64
[3103] open  {M} : List Refine.Aggr.B2M16.Addr64
[3104] open  {O} : List Refine.Aggr.B2M16.Addr64
[3105] open  run : Refine.Aggregation.StructuralMerge64 l r L M O
[3106] open  x : Refine.Aggr.B2M16.Addr64
[3107] open (local)  a : x ∈ L
[3108] open (local)  a : x ∈ M
[3109] open (local)  a : x ∈ O
[3110] open  {x} : Aiur.SourceValue MultiStark.F
[3111] open  {y} : Aiur.SourceValue MultiStark.F
[3112] open  {b} : Refine.Aggr.B2M16.Addr64
[3113] open  hx : Refine.Aggr.B2M16.RepAddr64 h a x
[3114] open  hy : Refine.Aggr.B2M16.RepAddr64 h b y
[3115] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_address_order" [x, y] h r h' cs
[3116] open  a : Refine.Aggr.B2M16.Addr64
[3117] open  b : Refine.Aggr.B2M16.Addr64
[3118] open  {l} : Option Refine.Aggr.B2M16.Addr64
[3119] open  {m} : Option Refine.Aggr.B2M16.Addr64
[3120] open  {o} : Option Refine.Aggr.B2M16.Addr64
[3121] open  hx : Refine.Aggr.B2M16.RepOptAddr64 h l x
[3122] open  hy : Refine.Aggr.B2M16.RepOptAddr64 h m y
[3123] open  hz : Refine.Aggr.B2M16.RepOptAddr64 h o z
[3124] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs
[3125] open  hne : L ≠ []
[3126] open  hx : Refine.Aggregation.RepAL64 h L x
[3127] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_canonical_root" [x] h r h' cs
[3128] open  hx : Refine.Aggr.B2M16.RepAddr64 h d x
[3129] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs
[3130] open  {addr} : Aiur.SourceValue MultiStark.F
[3131] open  ha : Refine.Aggr.B2M16.RepAddr64 h a addr
[3132] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_load_preimage_addr" [addr] h r h' cs
[3133] open  {l} : List UInt8
[3134] open  {s} : Aiur.SourceValue MultiStark.F
[3135] open  hs : MultiStarkSource.Aggregate.Leaf.Stream h l s
[3136] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_parse_check_env" [s] h r h' cs
[3137] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.Obs.W "Aggregation::aggr_read_address" [s] h r h' cs
[3138] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[3139] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[3140] open  {maxDepth} : ℕ
[3141] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[3142] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[3143] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[3144] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[3145] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3146] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3147] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3148] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3149] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[3150] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3151] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3152] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3153] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3154] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[3155] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[3156] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3157] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3158] open (local)  {ap} : AggregatePure.AllowedParams
[3159] open (local)  {w} : AggregatePure.ChildProofWitness
[3160] open (local)  {dig} : StarkWire.Digest32Words
[3161] open (local)  a : AggregateSpec.TreeUsesChild t w
[3162] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[3163] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3164] open  {blob} : ByteArray
[3165] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[3166] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3167] open  {allow} : StarkWire.ByteList
[3168] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[3169] open  canonical : CompressWrapSpec.ValidBytes allow
[3170] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[3171] open  {LeafConcl} : Ix.Cert.IxVMBridge.Digest8 → Prop
[3172] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3173] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[3174] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3175] open  {ko} : Cryptix.CertiFRI.P3.Digest
[3176] open  {cp} : ByteArray × ByteArray
[3177] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3178] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[3179] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[3180] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[3181] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[3182] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[3183] open (local)  a : cb.size < 2 ^ 35
[3184] open (local)  a : n.2.1.size < 2 ^ 35
[3185] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3186] open  {entryA} : String
[3187] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[3188] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3189] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[3190] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[3191] open  {pkgBytesV} : ByteArray
[3192] open  {srcBytesV} : ByteArray
[3193] open  {pinnedPkgV} : ByteArray
[3194] open  {pinnedVkV} : ByteArray
[3195] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[3196] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[3197] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[3198] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[3199] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[3200] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3201] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3202] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3203] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[3204] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[3205] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[3206] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[3207] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[3208] open (local)  {tbl} : List ByteArray
[3209] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3210] open (local)  t : AggregatePure.AggrTreeWitness
[3211] open (local)  a : t.rootStep = w
[3212] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[3213] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[3214] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[3215] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3216] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[3217] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3218] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3219] open (local)  dd : Ix.Cert.IxVMBridge.Digest16
[3220] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[3221] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3222] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3223] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3224] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[3225] open (local)  tbl : List ByteArray
[3226] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[3227] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[3228] open (local)  refClaim : ByteArray
[3229] open (local)  refRoleBytes : ByteArray
[3230] open (local)  refConstBytes : ByteArray
[3231] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[3232] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[3233] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[3234] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3235] open  view : IxVM.Refinement.View
[3236] open  hashedBlobs : List ByteArray
[3237] open  refs : List ByteArray
[3238] open  b₀ : Address
[3239] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3240] open  Dep : Address → Address → Prop
[3241] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3242] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3243] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[3244] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[3245] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[3246] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3247] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3248] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[3249] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[3250] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[3251] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3252] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3253] open  {ap} : AggregatePure.AllowedParams
[3254] open  {root} : Cryptix.CertiFRI.P3.Digest
[3255] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[3256] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[3257] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[3258] open  hr : k.preprocessedCommit = some #[root]
[3259] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3260] open (local)  a : kind = 1
[3261] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[3262] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3263] open  {s} : AggregatePure.AggrStepWitness
[3264] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[3265] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3266] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3267] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3268] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[3269] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3270] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[3271] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3272] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3273] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[3274] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[3275] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3276] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[3277] open (local)  s : AggregatePure.AggrStepWitness
[3278] open (local)  a : raw m = some s
[3279] open (local)  idxV : ℕ
[3280] open (local)  blob : ByteArray
[3281] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[3282] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[3283] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[3284] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[3285] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[3286] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[3287] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[3288] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[3289] open  LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop
[3290] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d pre → LeafConcl d
[3291] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[3292] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[3293] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[3294] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[3295] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[3296] open  {κ} : ℕ → ℕ → ℝ
[3297] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[3298] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[3299] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3300] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[3301] open  {W} : ι → ℕ
[3302] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[3303] open  hcl : Class A adv root
[3304] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[3305] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3306] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[3307] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[3308] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[3309] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3310] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3311] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3312] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3313] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3314] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[3315] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[3316] open  {pkgBytesF} : ByteArray
[3317] open  {srcBytesF} : ByteArray
[3318] open  {pinnedPkgF} : ByteArray
[3319] open  {pinnedVkF} : ByteArray
[3320] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[3321] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[3322] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[3323] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3324] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3325] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3326] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3327] open  hsysO : keyO.toSystem = some sysO
[3328] open  hckO : keyO.check = true
[3329] open  hwO : keyO.wireOk = true
[3330] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3331] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[3332] open  {vkBytesO} : ByteArray
[3333] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3334] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3335] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[3336] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[3337] open  hsrcO : LO.base.source = prepO.environment.source
[3338] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[3339] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[3340] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[3341] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[3342] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[3343] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[3344] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[3345] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[3346] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3347] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3348] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[3349] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[3350] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3351] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3352] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[3353] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3354] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3355] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3356] open (local)  WI : Bool → ℕ
[3357] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3358] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3359] open  vkDigest : Address
[3360] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3361] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3362] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[3363] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3364] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[3365] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3366] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[3367] open (local)  i : Fin 7
[3368] open (local)  i : Fin (7 + 1)
[3369] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3370] open (local)  WO : ℕ
[3371] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3372] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3373] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3374] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3375] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3376] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3377] open  {NS} : ℕ
[3378] open  hS : setup.QueryBound NS
[3379] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[3380] open  root : K × A → Node
[3381] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[3382] open  hcol : Refine.Range.Collision64 xs
[3383] open (local)  a : lf.2.2.2.size < 2 ^ 40
[3384] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV lf.2
[3385] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[3386] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[3387] open  hlen : cb.size < 2 ^ 35
[3388] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3389] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[3390] open  {leafOd} : StarkWire.Digest32Words
[3391] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[3392] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[3393] open  hfit : leafNode.2.2.size < 2 ^ 40
[3394] open  hknow : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV leafNode
[3395] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[3396] open (local)  a : (read m).isSome = true
[3397] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[3398] open (local)  {d} : ℕ
[3399] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[3400] open (local)  {od} : StarkWire.Digest32Words
[3401] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3402] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[3403] open  {bytesV} : ByteArray
[3404] open  {equationsV} : Json
[3405] open  {rootsV} : List String
[3406] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[3407] open  {limitsV} : Ix.Kernel.Admission.Limits
[3408] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[3409] open  {frV} : IxCC.AiurBackend.Driver.Front
[3410] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[3411] open  {envV?} : Option IxCC.Ixon.V3.Env
[3412] open  {rootIdxV} : ℕ
[3413] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[3414] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[3415] open  {fuelEraseV} : Bool
[3416] open  {fuelEraseMinV} : ℕ
[3417] open  {deadFieldEraseV} : Bool
[3418] open  {constFoldV} : Bool
[3419] open  {partialEvalTargetedV} : Bool
[3420] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[3421] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[3422] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[3423] open  {manifestRootV} : IxCC.Src.CId
[3424] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[3425] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[3426] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[3427] open  {bindSlopeV} : ℕ
[3428] open  {bindSlackV} : ℕ
[3429] open  {maxDepthV} : ℕ
[3430] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[3431] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[3432] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[3433] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[3434] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[3435] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3436] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[3437] open  hsysA : kA.toPinnedSystem = some sysA
[3438] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[3439] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[3440] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[3441] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[3442] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[3443] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[3444] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[3445] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[3446] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[3447] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[3448] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3449] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[3450] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[3451] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[3452] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[3453] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[3454] open (local)  {fslots} : ℕ
[3455] open (local)  {slots} : ℕ
[3456] open (local)  {width} : ℕ
[3457] open (local)  _hfslots : 32 ≤ fslots
[3458] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[3459] open (local)  _hwidth : 32 ≤ width
[3460] open (local)  {W_aux} : Type
[3461] open (local)  [inst] : Fintype W_aux
[3462] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3463] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3464] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3465] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[3466] open (local)  {Q} : ℕ
[3467] open (local)  {NvF} : ℕ
[3468] open (local)  {NvV} : ℕ
[3469] open (local)  {NvA} : ℕ
[3470] open (local)  {NvO} : ℕ
[3471] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3472] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3473] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3474] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[3475] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[3476] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[3477] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[3478] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[3479] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3480] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3481] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3482] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3483] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3484] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3485] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3486] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[3487] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3488] open (local)  m : ℕ
[3489] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3490] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3491] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3492] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3493] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3494] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3495] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[3496] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[3497] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[3498] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[3499] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[3500] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[3501] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[3502] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[3503] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3504] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3505] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3506] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[3507] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[3508] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3509] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[3510] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3511] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3512] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3513] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3514] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3515] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3516] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3517] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3518] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3519] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3520] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3521] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3522] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3523] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3524] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3525] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3526] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3527] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3528] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3529] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3530] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3531] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3532] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3533] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3534] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3535] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3536] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3537] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[3538] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[3539] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[3540] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[3541] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[3542] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[3543] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[3544] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[3545] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[3546] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[3547] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[3548] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[3549] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[3550] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[3551] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3552] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[3553] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3554] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3555] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3556] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3557] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[3558] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[3559] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3560] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3561] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3562] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3563] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3564] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3565] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3566] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3567] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3568] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[3569] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[3570] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3571] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3572] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3573] open  {rA} : Cryptix.CertiFRI.P3.Digest
[3574] open  hkey : kA.preprocessedCommit = some #[rA]
[3575] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3576] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[3577] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[3578] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[3579] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[3580] open  {a} : Ix.Cert.IxVMBridge.Digest8
[3581] open  {b} : Ix.Cert.IxVMBridge.Digest8
[3582] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[3583] open  hLeaf8 : ∀ {preV : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d preV → LeafConcl d
[3584] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3585] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3586] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3587] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.OuterExtractHolds8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[3588] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[3589] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[3590] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3591] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3592] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3593] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[3594] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[3595] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[3596] open  hwO : keyO.key.wireOk = true
[3597] open  hrwO : keyO.randomizerWidth < 65536
[3598] open  hmlO : keyO.minLogDegree < 65536
[3599] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3600] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[3601] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[3602] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[3603] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3604] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3605] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3606] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[3607] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[3608] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3609] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3610] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[3611] open (local)  a : keyO.toSystem = some sysO
[3612] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3613] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3614] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3615] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3616] open  Vview : IxVM.Refinement.View
[3617] open  seeds : List Address
[3618] open  AxHolds : Address → Address → Prop
[3619] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[3620] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3621] open  LiteralClassOf : Address → Address → Prop
[3622] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[3623] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3624] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[3625] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[3626] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[3627] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[3628] open  shardCount : ℕ → ℕ
[3629] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[3630] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[3631] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[3632] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3633] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[3634] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[3635] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[3636] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3637] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[3638] open  {rejectInactive} : Bool
[3639] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[3640] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[3641] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[3642] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[3643] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[3644] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3645] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[3646] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3647] open  {view} : IxVM.Refinement.View
[3648] open  {hashedBlobs} : List ByteArray
[3649] open  {refs} : List ByteArray
[3650] open  {b₀} : Address
[3651] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3652] open  {Dep} : Address → Address → Prop
[3653] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[3654] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[3655] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3656] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3657] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[3658] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3659] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3660] open  {m} : ℕ
[3661] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3662] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3663] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[3664] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3665] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3666] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3667] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3668] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[3669] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3670] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3671] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3672] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[3673] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[3674] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[3675] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[3676] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3677] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[3678] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3679] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3680] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3681] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3682] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3683] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3684] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3685] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3686] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3687] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[3688] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3689] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3690] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3691] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3692] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3693] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3694] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[3695] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3696] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3697] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3698] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3699] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[3700] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3701] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[3702] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[3703] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3704] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3705] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3706] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3707] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3708] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3709] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3710] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3711] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3712] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3713] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3714] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3715] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3716] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3717] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3718] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3719] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3720] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3721] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[3722] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3723] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3724] open (local)  {Nv} : ℕ
[3725] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[3726] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[3727] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3728] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[3729] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[3730] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[3731] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[3732] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3733] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3734] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3735] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3736] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3737] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[3738] open  {q} : ℕ
[3739] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3740] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3741] open  {δ} : ℝ
[3742] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[3743] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[3744] open  {q'} : ℕ
[3745] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[3746] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3747] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[3748] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3749] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3750] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3751] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3752] open  {budget} : ℕ
[3753] open  {κ} : ℝ
[3754] open  {ε} : ℝ
[3755] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3756] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3757] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[3758] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[3759] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3760] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[3761] open  cost : c.total q ≤ n
[3762] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[3763] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[3764] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[3765] open  loss : δ + ε ≤ κ
[3766] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[3767] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3768] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[3769] open (local)  q' : ℕ
[3770] open (local)  δ : ℝ
[3771] open (local)  a : δ < 1
[3772] open  m : ℕ
[3773] open  hm2 : 2 ≤ m
[3774] open  hdvd : m ∣ 2 ^ 32
[3775] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3776] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[3777] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3778] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[3779] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3780] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[3781] open  queries : n ^ 2 ≤ 2 ^ 125
[3782] open  err : δ < 1 / 512
[3783] open (local)  q : ℕ
[3784] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3785] open  V : Type u_1
[3786] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[3787] open  {args} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[3788] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3789] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[3790] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[3791] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3792] open  fixed : cL.sys.FixedOk
[3793] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[3794] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[3795] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[3796] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[3797] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3798] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[3799] open  cap : n ≤ 2 ^ 64
[3800] open  costL : cL.total Q ≤ n
[3801] open  costO : cO.total Q ≤ n
[3802] open  d : Ix.Cert.IxVMBridge.Digest16
[3803] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3804] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3805] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[3806] open  queries : n ^ 2 ≤ 2 ^ 127
[3807] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[3808] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[3809] open  hsysL : keyL.toPinnedSystem = some cL.sys
[3810] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[3811] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[3812] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[3813] open  cap : n ^ 2 ≤ 2 ^ 123
[3814] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[3815] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[3816] open  queries : n ≤ 2 ^ 61
[3817] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[3818] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3819] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[3820] open  fixed : c.sys.FixedOk
[3821] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[3822] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[3823] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[3824] open  commit : c.sys.fri.commitPowBits ≤ G.width
[3825] open  fit : c.Fits budget
[3826] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3827] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[3828] open  cost : c.total budget ≤ n
[3829] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3830] open  err : κ < 1 / 512
[3831] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3832] open  cost : c.total Q ≤ n
[3833] open  {tot} : ℝ
[3834] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[3835] open  hsys : key.toPinnedSystem = some c.sys
[3836] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[3837] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[3838] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[3839] open  queries : n ≤ 2 ^ 60
[3840] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[3841] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[3842] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3843] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3844] open  PO : Cryptix.CertiFRI.Stark.Profile
[3845] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[3846] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[3847] open  hwO : kO.wireOk = true
[3848] open  hckO : kO.check = true
[3849] open  hksO : kO.toSystem = some sysO
[3850] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[3851] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[3852] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[3853] open  prepO : Aiur.Modules.Prepared outerProg.prog
[3854] open  hmO : outerProg.Matches prepO
[3855] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[3856] open  hfindO : prepO.find? outerProg.entry = some selO
[3857] open  hresO : selO.resolved.name = outerProg.entry
[3858] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[3859] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[3860] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[3861] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3862] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3863] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3864] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3865] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[3866] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3867] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3868] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3869] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3870] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3871] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3872] open  hwO : kO.key.wireOk = true
[3873] open  hrwO : kO.randomizerWidth < 65536
[3874] open  hmlO : kO.minLogDegree < 65536
[3875] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[3876] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[3877] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[3878] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3879] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3880] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3881] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3882] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3883] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3884] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3885] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3886] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3887] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3888] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[3889] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[3890] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[3891] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3892] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3893] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3894] open (local)  {NvO} : Fin (7 + 1) → ℕ
[3895] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[3896] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[3897] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[3898] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3899] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3900] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[3901] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[3902] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[3903] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[3904] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3905] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3906] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[3907] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[3908] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3909] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3910] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[3911] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[3912] open  preO : Cryptix.CertiFRI.Stark.Preset
[3913] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[3914] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[3915] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[3916] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[3917] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3918] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3919] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3920] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3921] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3922] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3923] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3924] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3925] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[3926] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[3927] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[3928] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3929] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3930] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3931] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3932] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3933] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3934] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3935] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3936] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3937] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3938] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3939] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3940] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3941] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3942] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3943] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) t
[3944] open  {path} : List ℕ
[3945] open  found : t.atPath path = some (Ix.Cert.Aggr.V7Child.ReceiptTree.leaf claim env)
[3946] open (local)  a : a ∈ o.rom.entries
[3947] open (local)  a : b ∈ o.rom.entries
[3948] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base
[3949] open  mem : (claim, env) ∈ t.leaves
[3950] open (local)  i : Ix.Cert.Aggr.V7Child.EntryIndex
[3951] open (local)  d : Ix.Cert.IxVMBridge.Digest16
[3952] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[3953] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest claim) refClaim refRoleBytes refConstBytes rt falseAddr
[3954] open  checked : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[3955] open (local)  p : List ℕ
[3956] open (local)  x : Ix.Cert.Aggr.V7Child.ReceiptTree
[3957] open (local)  a : t.atPath p = some x
[3958] open (local)  mode : Bool
[3959] open (local)  wire : ByteArray
[3960] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[3961] open (local)  c : Ix.Claim
[3962] open (local)  e : ByteArray
[3963] open (local)  a : (c, e) ∈ t.leaves
[3964] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) c)
[3965] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaim refRoleBytes refConstBytes rt falseAddr
[3966] open (local)  b : Ix.Claim
[3967] open (local)  eb : ByteArray
[3968] open (local)  a : Ix.Claim
[3969] open (local)  ea : ByteArray
[3970] open (local)  a : (b, eb) ∈ t.leaves
[3971] open (local)  a : (a, ea) ∈ t.leaves
[3972] open (local)  pB : IxCCAiur.IxVM.VerifyParams
[3973] open (local)  pA : IxCCAiur.IxVM.VerifyParams
[3974] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB
[3975] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pA
[3976] open (local)  a : IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1
[3977] open (local)  a : IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1
[3978] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[3979] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[3980] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pA.claim
[3981] open (local)  a : (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).rest).rest).addr = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).rest).bindingAddr
[3982] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pB.claim
[3983] open (local)  a : Ix.Kernel.Binding.roleSpecKindNat r = 5
[3984] open (local)  k : Ix.Kernel.Key Ix.Kernel.Mode.anon
[3985] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[3986] open (local)  a : c ∈ env.consts
[3987] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[3988] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[3989] open (local)  hint : Ix.Kernel.ReducibilityHint
[3990] open (local)  a : c = Ix.Kernel.ConstantInfo.defnInfo cv value hint
[3991] open (local)  mI : ℕ
[3992] open (local)  rP : ℕ
[3993] open (local)  rules : List (Ix.Kernel.RecRule Ix.Kernel.Mode.anon)
[3994] open (local)  a : c = Ix.Kernel.ConstantInfo.recInfo cv mI rP rules
[3995] open (local)  r : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[3996] open (local)  a : r ∈ rules
[3997] open (local)  lvls : List Ix.Kernel.Level
[3998] open (local)  pins : List (Ix.Kernel.Expr Ix.Kernel.Mode.anon)
[3999] open (local)  a : r.fire = Ix.Kernel.RecRuleFire.nested lvls pins
[4000] open (local)  l : Ix.Kernel.Level
[4001] open (local)  a : l ∈ lvls
[4002] open (local)  pin : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4003] open (local)  a : pin ∈ pins
[4004] open (local)  tbl : Ix.Kernel.ProjTable Ix.Kernel.Mode.anon
[4005] open (local)  a : c = Ix.Kernel.ConstantInfo.projInfo tbl
[4006] open (local)  b : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4007] open (local)  a : tbl.bodies[i]? = some b
[4008] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[4009] open (local)  a : c = Ix.Kernel.ConstantInfo.indInfo cv caps
[4010] open (local)  a : caps.unitlike = true
[4011] open (local)  a : caps.eta = true
[4012] open (local)  rl : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[4013] open (local)  a : rl ∈ rules
[4014] open (local)  c : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4015] open (local)  a : c ∈ Ix.Kernel.natOpNames ∨ c ∈ Ix.Kernel.natDivModNames
[4016] open (local)  a : Ix.Kernel.natOpStored env c = true
[4017] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4018] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[4019] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[4020] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[4021] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[4022] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[4023] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4024] open (local)  a : env.find? n = some ci
[4025] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[4026] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[4027] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[4028] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4029] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[4030] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4031] open (local)  b : IxCCAiur.IxVM.IxonWire.WRoleBinding
[4032] open (local)  a : b ∈ rt.bound
[4033] open (local)  a : IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled b.roleIdx = false
[4034] open (local)  pe : Ix.Kernel.PrimEnable
[4035] open (local)  a : pe.int = true
[4036] open (local)  a : pe.bitVec = true
[4037] open (local)  a : pe.str = true
[4038] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[4039] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[4040] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[4041] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[4042] open (local)  a : c₀ ∈ block
[4043] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pA.claim
[4044] open (local)  a : hdr.validator = 3 ∨ hdr.validator = 4
[4045] open (local)  a : pCtx.hasAxioms = true
[4046] open (local)  X : Ix.Kernel.Env Ix.Kernel.Mode.anon
[4047] open (local)  a : Ix.Kernel.EnvExt envB X
[4048] open (local)  a : ci ∈ envB.consts
[4049] open (local)  a : ci ∈ envT.consts
[4050] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[4051] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[4052] open (local)  a : a ∈ seeds
[4053] open (local)  a : Ix.Kernel.EnvExtThmBlind envB X
[4054] open (local)  refClaimB : ByteArray
[4055] open (local)  refClaimT : ByteArray
[4056] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4057] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4058] open (local)  statement : ByteArray
[4059] open (local)  a : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive statement proof
[4060] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) proof = Except.ok ()
[4061] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[4062] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[4063] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[4064] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[4065] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4066] open  {extNames} : Fin (m + 1) → String
[4067] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4068] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4069] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[4070] open  vkDig : Fin (m + 1) → ByteArray
[4071] open  cb : Fin (m + 1) → ByteArray
[4072] open  hvk0 : (vkDig 0).size = 32
[4073] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[4074] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[4075] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[4076] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[4077] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4078] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[4079] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4080] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4081] open (local)  i : Fin (m + 1)
[4082] open  {fuels} : Fin k → ℕ
[4083] open  {extNames} : Fin k → String
[4084] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4085] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4086] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[4087] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[4088] open  vkDig : Fin k → ByteArray
[4089] open  cb : Fin k → ByteArray
[4090] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[4091] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[4092] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4093] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[4094] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4095] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4096] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[4097] open (local)  i : Fin k
[4098] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4099] open (local)  i : Fin 3
[4100] open (local)  i : Fin (3 + 1)
[4101] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4102] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[4103] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4104] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4105] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4106] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4107] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4108] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[4109] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[4110] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[4111] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[4112] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[4113] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[4114] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4115] open (local)  i : Fin m
[4116] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4117] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4118] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4119] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4120] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4121] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4122] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4123] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4124] open (local)  WF : ℕ
[4125] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[4126] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4127] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4128] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[4129] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4130] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4131] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4132] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[4133] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[4134] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[4135] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4136] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[4137] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4138] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[4139] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[4140] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[4141] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4142] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[4143] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[4144] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4145] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4146] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4147] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[4148] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4149] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[4150] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[4151] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4152] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4153] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4154] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4155] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4156] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4157] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4158] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[4159] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4160] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4161] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4162] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4163] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[4164] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4165] open  cps : Fin (m + 1) → ByteArray × ByteArray
[4166] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[4167] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4168] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[4169] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[4170] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap (2 ^ 39) kV sysV TV idxV d pre → LeafConcl d
[4171] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1706
[4172] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[4173] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[4174] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap (2 ^ 39) kA kV sysV TV idxV lf.2
[4175] open  sourceOk : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[4176] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[4177] open  entryRun : r.observed s k
[4178] open  bindingRun : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap rhs
[4179] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) a.role)
[4180] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) refClaim refRoleBytes refConstBytes rt falseAddr
[4181] open (local)  child : Ix.Cert.Aggr.V7Child.ReceiptTree
[4182] open (local)  a : t.atPath p = some child
[4183] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4184] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4185] open  only : t.leaves = [(claim, env)]
[4186] open  layers : ∀ (p : List ℕ) (x : Ix.Cert.Aggr.V7Child.ReceiptTree), t.atPath p = some x → Ix.Cert.Aggr.V7Child.ReceiptTree.Bound s k false x
[4187] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4188] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4189] open  {W} : Type u_3
[4190] open  {Msg} : Type u_4
[4191] open  {Chal} : ℕ → Type u_5
[4192] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V
[4193] open  p : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[4194] open  context : X × W → A
[4195] open  out : X × W → ByteArray × ByteArray
[4196] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → ∀ (qs : List (X × Y)) (credit : ℕ), Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq i.2 (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) d = some (qs, credit) → ∀ (n : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) n → Refine.EndToEnd.V7CheckedCoverage.InvalidAt s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) p n → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4197] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → (inspect i).isSome = true
[4198] open  {a} : A
[4199] open  {out} : ByteArray × ByteArray
[4200] open  {bq} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[4201] open  pass : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq db (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root a zk out) d = some (qs, credit)
[4202] open  missing : ¬Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4203] open  {keys} : Ix.Cert.Aggr.V7Child.WrapKeys
[4204] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑keys.vmIdx = true
[4205] open  pass : Refine.EndToEnd.V7CheckedDirect.ready keys.vmKey = true
[4206] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[4207] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32
[4208] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32 → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[4209] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage k.sys pb.batch.preamble) = some pb.batch.preamble → 1 ≤ pb.batch.proofs.size → pb.batch.proofs.size = pb.batch.preamble.headers.size → (∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (hi : i < pb.batch.proofs.size), (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).shard (Cryptix.CertiFRI.Observation.ext γ :: Cryptix.CertiFRI.Stark.observeNat i :: Cryptix.CertiFRI.Stark.secondMessage pb.batch.proofs[i]) = i) → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey) (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4210] open  pass : Refine.EndToEnd.V7CheckedDirect.ready vk = true
[4211] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[4212] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → k.sys.fri.numQueries + 1 ≤ slots
[4213] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4214] open  accepted : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted keys claim env
[4215] open  opened : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[4216] open  read : (X → Option Y) → N → Option T
[4217] open  valid : T → Prop
[4218] open  project : T → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[4219] open  rootOf : X × W → N
[4220] open  labels : ∀ (a : X × W), key (rootOf a) = (zk, Ix.Cert.Aggr.V7Child.PairChild.recursive (out a).1 (out a).2)
[4221] open  readable : ∀ (db : X → Option Y) (n : N), (∀ p ∈ queries n, db p.1 = some p.2) → (read db n).isSome = true
[4222] open  localOk : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → valid w → (project w).output = (key n).2 ∧ List.map key (next i.2 n) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) (key n).1 (project w)
[4223] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → ¬valid w → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4224] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i
[4225] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[4226] open  h : Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4227] open  same : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive out.1 out.2
[4228] open  hsz : key.size < 2 ^ 64
[4229] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[4230] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[4231] open  key : ByteArray
[4232] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4233] open  hm : Refine.Outer.NarrowCW.Matches prep
[4234] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[4235] open  hsrc : LO.base.source = prep.environment.source
[4236] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[4237] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[4238] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4239] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[4240] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4241] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[4242] open  reserved : Ix.Cert.IxVMBridge.Digest8
[4243] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[4244] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[4245] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4246] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[4247] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[4248] open (local)  i : Fin 8
[4249] open  {predKey} : ByteArray
[4250] open  hsz : predKey.size < 2 ^ 64
[4251] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4252] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[4253] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4254] open  hsrc : L.base.source = prep.environment.source
[4255] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[4256] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[4257] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[4258] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[4259] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4260] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[4261] open  hname : R.name = sel.resolved.name
[4262] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[4263] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[4264] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[4265] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[4266] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[4267] open  hm : Refine.Outer.NarrowRec.Matches prepared
[4268] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[4269] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[4270] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[4271] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[4272] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[4273] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4274] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[4275] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[4276] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[4277] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[4278] open  h64 : Refine.Lenient.SampleBound 64 calls
[4279] open  cb₀ : ByteArray
[4280] open  hcb₀ : cb₀.size < 2 ^ 35
[4281] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[4282] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4283] open  hm : Refine.Outer.NarrowCW.Matches prepared
[4284] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4285] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[4286] open  vkDig₀ : ByteArray
[4287] open  hvk32 : vkDig₀.size = 32
[4288] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[4289] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4290] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[4291] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[4292] open  {x} : MultiStark.F
[4293] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[4294] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[4295] open  {ms} : StarkWire.BatchMessageList
[4296] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[4297] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[4298] open  {ws} : StarkWire.NatList
[4299] open  {wv} : Aiur.SourceValue MultiStark.F
[4300] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[4301] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[4302] open  weights : Refine.RepNatList h ws wv
[4303] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[4304] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[4305] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[4306] open  {name} : String
[4307] open  {args} : List (Aiur.SourceValue MultiStark.F)
[4308] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[4309] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[4310] open  ob : Oracle.ObsFnGBridge.ObsFnV6 MultiStarkSource.Aggregate.W G "MultiStark::ix_aggr" [ad, od] [] r h cs log
[4311] open  hs : RefineG.Transcript.SampleBoundG G 64 cs
[4312] open (local)  e : Cryptix.CertiFRI.P3.DomainSep.KeyedInput × Cryptix.CertiFRI.P3.Digest
[4313] open (local)  a : e ∈ (CallsLogBase.verifyBatchBytesCoreGWithLog G 1 (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4314] open (local)  kind' : ℕ
[4315] open (local)  dV : StarkWire.Digest32Words
[4316] open (local)  dA : StarkWire.Digest32Words
[4317] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind' dV dA (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4318] open (local)  kind : ℕ
[4319] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List n.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.1.data.toList) (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2
[4320] open  hChildWeak : RefineG.AggrSlice.ChildWeakBridgeG G
[4321] open  W' : RefineG.AggrSlice.WeakLeafG RefineG.Combine.aggrRepIface G
[4322] open  a : Refine.Aggr.ExternalCheck cs i → c.2.1.size < 2 ^ 35
[4323] open (local)  a : e ∈ (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List c.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2
[4324] open (local)  a : List.dlookup x (CallsLogBase.oracleTraceToLog (CallsLogBase.aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List c.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.1.data.toList) (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2) = some y
[4325] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k
[4326] open (local)  a : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true
[4327] open  ob : Oracle.ObsFnGBridge.ObsFnV6 s.world G "MultiStark::ix_aggr" [ad, od] h r t cs log
[4328] open  policyFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true
[4329] open  chFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true
[4330] open  shardFree : Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true
[4331] open  hfuel : fuel ≤ 64
[4332] open  ob : Oracle.ObsFnGBridge.ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs log
[4333] open  hsamp : RefineG.Transcript.SampleBoundG G fuel cs
[4334] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[4335] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[4336] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[4337] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[4338] open  {kb'} : ByteArray
[4339] open  {cb'} : ByteArray
[4340] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[4341] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[4342] open  {r0} : ℕ
[4343] open  {r1} : ℕ
[4344] open  {r2} : ℕ
[4345] open  {r3} : ℕ
[4346] open  {r4} : ℕ
[4347] open  {r5} : ℕ
[4348] open  {r6} : ℕ
[4349] open  {r7} : ℕ
[4350] open  {s0} : ℕ
[4351] open  {s1} : ℕ
[4352] open  {s2} : ℕ
[4353] open  {s3} : ℕ
[4354] open  {s4} : ℕ
[4355] open  {s5} : ℕ
[4356] open  {s6} : ℕ
[4357] open  {s7} : ℕ
[4358] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[4359] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[4360] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[4361] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[4362] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[4363] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[4364] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4365] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[4366] open (local)  a : k.toPinnedSystem = some S
[4367] open  {dV} : StarkWire.Digest32Words
[4368] open  {dA} : StarkWire.Digest32Words
[4369] open  {rowsK} : ℕ
[4370] open  {rowsP} : ℕ
[4371] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[4372] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4373] open  hkb : kb.size ≤ 8 * rowsK + 7
[4374] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4375] open  hpb : pb.size ≤ 8 * rowsP + 7
[4376] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[4377] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[4378] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[4379] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[4380] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
