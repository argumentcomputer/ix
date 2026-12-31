# Claim binder inventory

759 theorems, 38330 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer` — 43–54
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks` — 55–59
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls` — 55, 60–61, 58, 62
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff` — 55, 63–64
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked` — 55, 65–67, 58–59, 58, 62
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header` — 55, 68–69, 47, 70–86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit` — 55, 68–69, 47, 74–78, 82–83, 87–88, 86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail` — 55, 68, 47, 89, 44, 46, 48, 90–93, 82–83, 94–96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows` — 55, 68–69, 47, 89, 97–98, 75, 99–102, 91–92, 103–105, 82–83, 106–107, 86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block` — 55, 68, 47, 89, 48, 44, 46, 108, 91, 109, 82–83, 110–111, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first` — 55, 68, 47, 89, 44, 46, 48, 112–113, 108, 114–116, 82–83, 110, 117, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first` — 55, 68, 47, 89, 44–45, 76–77, 118, 91, 119, 82–83, 120–121, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush` — 55, 68, 47, 89, 44–45, 76–77, 118, 122, 91, 109, 82–83, 120–121, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init` — 55, 68, 47, 89, 44–45, 77, 65, 123–124, 82–83, 125–126, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed` — 55, 68, 47, 89, 44–45, 77, 65, 123, 127, 82–83, 125, 128, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables` — 55, 68, 47, 89, 44–45, 77, 76, 129, 91, 119, 82–83, 120, 130, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables` — 55, 68, 47, 89, 44–45, 77, 76, 131, 91, 119, 82–83, 120, 132, 96
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled` — 47, 44, 46, 48, 43, 112–113, 133, 116
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt` — 55, 68–69, 47, 89, 134–136, 112, 114, 137–140, 82–83, 141–142, 86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded` — 55, 68–69, 47, 89, 134, 143–144, 136, 112, 145–147, 114, 148, 138–139, 149–150, 82–83, 151–152, 86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState` — 55, 68–69, 47, 89, 134, 153, 48, 114, 137–138, 154–155, 82–83, 156–157, 86
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases` — 158–160
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom` — 161–166, 76, 167–178, 178, 178–179
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection` — 164, 180–181, 76, 167–168, 182–184
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts` — 162
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom` — 161–163, 185–187, 164–166, 76, 167–172, 188, 174, 189, 175–176
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec` — 190–194, 167, 195–198
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound` — 192–193, 199, 197
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom` — 161–163, 200–202, 164, 76, 167–168, 182, 203–205, 174, 206, 177–178, 178, 178–179
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec` — 190–193, 207, 194, 167, 208, 197, 209
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom` — 161–163, 200–202, 164, 76, 167–168, 182, 203–204, 210, 174, 206
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128` — 211, 5, 212–214, 23, 215, 25–27, 216–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 222–224, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 225, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 226, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 227, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 228, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 229, 223–224, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128` — 211, 5, 212–213, 230, 214, 23, 215, 25–27, 216–218, 231, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 232, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 233, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 234, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 235, 223–224, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128` — 211, 5, 212–213, 230, 214, 23, 215, 25–27, 216–218, 236, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 237, 223–224, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 238, 223–224, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128` — 211, 5, 212–214, 23, 215, 25–27, 216–218, 239, 220–221
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25` — 240–277, 178, 278
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J` — 240–250, 279, 252, 280–281, 255, 282–283, 258–266, 284–287, 271–277, 178, 288
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23` — 240–241, 289, 242–248, 290, 249, 291–292, 252, 293–296, 261, 263–264, 297, 266, 298–301, 271–272, 302, 273, 303–307
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23` — 240–241, 289, 242–248, 290, 249, 291–292, 252, 293–296, 261, 263–264, 297, 266, 308–311, 271–272, 302, 273, 303–307
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 312–335, 6, 336–360, 357–358, 361–362, 360, 357–358, 363
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 312–335, 6, 336–337, 364, 340–360, 357–358, 361–362, 360, 357–358, 363
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 312–317, 319–325, 327–335, 6, 336–337, 364–365, 341–346, 366, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 314–317, 319–323, 330–335, 367, 6, 336–339, 365, 341, 368, 343–346, 369, 348–353, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs` — 370
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 371–399, 26, 400–412
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone` — 413–418, 211, 5, 212–214, 23, 215, 25–27, 216–218, 419, 66, 420–431, 177–178, 178, 178–179, 66, 432–434, 66, 435–437, 66, 435, 438–440, 66, 441–443
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone` — 413–417, 444, 211, 5, 212–213, 230, 214, 23, 215, 25–27, 216–218, 445, 66, 420–426, 428–431, 66, 432, 446, 427, 433–434, 66, 435–437, 66, 435, 447–448, 66, 435–437, 66, 435, 447, 66, 449–453, 427, 454–459, 177–178, 178, 178–179, 66, 460, 433, 461, 66, 435–437, 66, 435, 462–503, 306–307, 476–491, 504, 494, 505–506, 495–503, 507–516, 479–480, 482, 517–521, 499, 522–536, 516, 479–480, 482, 537–539, 520, 540, 499, 522, 541–547, 528, 548, 530–536, 516, 479–480, 482, 549–551, 520, 552, 499, 522, 553–557, 546–547, 476–486, 558–560, 490, 561, 492–497, 562, 499, 563–567, 307, 476–486, 558–560, 490, 561, 568, 494, 505–506, 495–497, 562, 499, 563–566, 476–486, 558–559, 569, 490, 570, 492–497, 562, 499, 571–574, 567, 307, 476–486, 558–559, 569, 490, 570, 568, 494, 505–506, 495–497, 562, 499, 571–574, 476–486, 558, 488–499, 575–578, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 575–578, 476–486, 558, 488–499, 579–582, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 579–582
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` — 583–584, 373, 585–587, 377–394, 588–590, 398, 591, 26, 400–409, 592, 411–412
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone` — 593, 414–415, 594–598, 1–3, 599, 19, 600, 21, 601–604, 377–381, 605–611, 398, 612, 26–27, 217, 613–615
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone` — 593, 414–415, 616, 507–516, 479–480, 482, 517–521, 499, 522–536, 516, 479–480, 482, 537–539, 520, 540, 499, 522, 541–547, 528, 548, 530–536, 516, 479–480, 482, 549–551, 520, 552, 499, 522, 553–557, 546–547, 476–486, 558–560, 490, 561, 492–497, 562, 499, 563–567, 307, 476–486, 558–560, 490, 561, 568, 494, 505–506, 495–497, 562, 499, 563–566, 476–486, 558–559, 569, 490, 570, 492–497, 562, 499, 571–574, 567, 307, 476–486, 558–559, 569, 490, 570, 568, 494, 505–506, 495–497, 562, 499, 571–574, 476–486, 558, 488–499, 575–578, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 575–578, 476–486, 558, 488–499, 579–582, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 579–582
* `Ix.Cert.Aggr.V7Child.BindingDischarge.canonical` — 617–620
* `Ix.Cert.Aggr.V7Child.BindingDischarge.observed` — 617, 621–631, 631
* `Ix.Cert.Aggr.V7Child.BindingDischarge.verified` — 617, 622–627, 630
* `Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed` — 617, 632–633
* `Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields` — 621, 634–641
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields` — 621, 634–635, 642–644
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields` — 621, 634–635, 642, 636–637, 645, 639, 643, 646–647
* `Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields` — 621, 648–649, 634–635, 650–651
* `Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream` — 621, 634–635, 642, 648, 652
* `Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields` — 621, 634–639, 653–657
* `Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields` — 621, 634–635, 643, 649, 658
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog` — 621–622, 624, 623, 627, 659–679
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.cross` — 621–622, 624, 623, 627, 659–664, 680–696, 673, 678, 697
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge` — 621–622, 624, 623, 627, 661–664, 617, 698, 626, 628, 699, 629, 700–706, 673, 631, 631, 678–679
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires` — 621–622, 624, 623, 707, 627, 659–660, 708
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.selected` — 621–622, 624, 623, 627, 659–660, 709–710, 629, 711–715
* `Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields` — 621, 634–637, 645, 639, 653–656, 716
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields` — 621, 634–635, 642, 636–637, 717
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields` — 621, 634–635, 642, 636–637, 645, 639, 643, 646, 718
* `Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream` — 621, 634–635, 642, 648, 719
* `Ix.Cert.Aggr.V7Child.LinkChecks.dynamic` — 621–622, 720–722, 634–635, 723–727
* `Ix.Cert.Aggr.V7Child.LinkChecks.evaluation` — 621–622, 720–722, 634–635, 723, 728, 724, 659–660, 725–726, 729–734, 631, 631
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic` — 621–622, 735, 623–624, 736, 725–726, 737–739
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation` — 621–622, 735, 659–660, 623–624, 736, 725–726, 729, 737, 740–741, 730–731, 739, 631, 631
* `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap` — 621–622, 742–745
* `Ix.Cert.Aggr.V7Child.PairChild.accepted_frame` — 746, 622, 747
* `Ix.Cert.Aggr.V7Child.RangeChecks.join` — 621–622, 720–722, 634–635, 723, 728, 724, 659–660, 748, 729–733, 749, 631, 631
* `Ix.Cert.Aggr.V7Child.RangeChecks.leaf` — 621, 720–722, 634–635, 723–724, 748, 750–751
* `Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs` — 621, 722, 634–635, 723–724, 748, 752
* `Ix.Cert.Aggr.V7Child.RangeChecks.root` — 621–622, 720–722, 634–635, 723, 728, 724, 750, 753, 733, 754, 631
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_join` — 621–622, 735, 659–660, 623–624, 736, 748, 729, 737, 755, 741, 730–731, 739, 631, 631
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf` — 621–622, 735, 623–624, 736, 748, 750, 737, 756, 739
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_root` — 621–622, 735, 623–624, 736, 750, 737, 757–758, 739, 631
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link` — 759, 602, 760–766
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk` — 759, 602, 760–761, 621–622, 624, 767, 762–764, 768–773
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff` — 759, 602, 760–765
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed` — 759, 602, 760–761, 621–622, 624, 767, 762–764, 769, 774–777
* `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt` — 621–622, 624, 623, 778, 698, 779–784
* `Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff` — 621–622, 624, 767, 623, 785
* `Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction` — 786, 586, 621–622, 624, 767, 602, 760, 787–788, 763, 789–790, 769, 791–797
* `Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached` — 602, 760, 786, 798–799, 788, 763, 790, 769, 800–803
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff` — 602, 760, 786, 761, 804–808, 407
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff` — 602, 760, 786, 761, 804–808, 407, 770–771
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff` — 602, 760, 786, 761, 804–808, 407
* `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at` — 622, 624, 623, 698, 779, 783, 781, 784, 809–812
* `Ix.Cert.Aggr.V7Child.WrapTrace.binding` — 621–622, 144, 623, 813–814, 624, 744, 815–818
* `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation` — 621–622, 144, 813, 744, 816
* `Ix.Cert.Aggr.V7Child.boundSlot` — 621, 634–635, 722–723, 819–825, 728, 826–828, 631
* `Ix.Cert.Aggr.V7Child.catalogDispatch` — 621–622, 744, 634, 728, 829–831
* `Ix.Cert.Aggr.V7Child.catalogInputs` — 621–622, 720–722, 634–635, 723, 728, 707, 832–833, 724, 650, 834–836, 733, 837, 631, 631
* `Ix.Cert.Aggr.V7Child.decoded_header` — 838–840
* `Ix.Cert.Aggr.V7Child.decoderWords_sound` — 634, 841–843
* `Ix.Cert.Aggr.V7Child.dischargeDispatch` — 621–622, 744, 634, 728, 829–830, 844
* `Ix.Cert.Aggr.V7Child.dischargeInputs` — 621–622, 720–722, 634–635, 723, 728, 845, 832–833, 724, 846, 834–836, 733, 847, 631, 631
* `Ix.Cert.Aggr.V7Child.installed_header` — 838, 811, 182, 848
* `Ix.Cert.Aggr.V7Child.leafWrap` — 621, 634–635, 723, 722, 849–850, 623, 851–852, 624, 853, 814, 744, 854–855, 815, 856–859
* `Ix.Cert.Aggr.V7Child.linkOne_eq` — 860–861
* `Ix.Cert.Aggr.V7Child.pairChildrenBinding` — 622, 832–833, 862–863, 728, 834–836, 864–866
* `Ix.Cert.Aggr.V7Child.pairDispatch` — 621–622, 744, 634, 728, 829–830, 867
* `Ix.Cert.Aggr.V7Child.pairInputs` — 621–622, 720–722, 634–635, 723, 728, 809, 868–869, 832–833, 724, 870, 834–836, 733, 871, 631, 631
* `Ix.Cert.Aggr.V7Child.pairSlotRows` — 621, 849–850, 823–825, 872–873, 634, 874, 635, 875–880, 728, 881–884, 631, 631
* `Ix.Cert.Aggr.V7Child.pairSlots` — 621, 849–850, 722, 823–825, 724, 634–635, 723, 728, 885–887, 877–878, 870, 881, 733, 888, 631, 631
* `Ix.Cert.Aggr.V7Child.quadChildrenBinding` — 622, 728, 889, 660, 746, 890–904
* `Ix.Cert.Aggr.V7Child.quadDispatch` — 621–622, 744, 634, 728, 829–830, 905
* `Ix.Cert.Aggr.V7Child.quadSlotRows` — 621–622, 720–721, 728, 879–880, 906–920, 889, 660, 746, 890, 895–899, 921–925, 631, 631, 631, 631
* `Ix.Cert.Aggr.V7Child.quadSlots` — 621, 849–850, 722, 823–825, 724, 634–635, 723, 728, 885, 926, 826–827, 927, 631, 631, 631, 631
* `Ix.Cert.Aggr.V7Child.recursiveWrap` — 621, 634–635, 723, 722, 849–850, 623, 851–852, 624, 853, 814, 744, 854–855, 928–930, 857–858, 931
* `Ix.Cert.Aggr.V7Child.remainingDispatch` — 621–622, 744, 634, 728, 829–830, 932
* `Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected` — 621–622, 744, 634, 728, 933, 829–830, 934
* `Ix.Cert.Aggr.V7Child.terminalBinding` — 622–623, 814, 624, 744, 935–941
* `Ix.Cert.Aggr.V7Child.verifiedCatalogInputs` — 621–622, 627, 832–833, 623–624, 942, 650, 629, 711, 943, 834–835, 944, 631, 631
* `Ix.Cert.Aggr.V7Child.verifiedPair` — 621–622, 832–833, 623–624, 744, 182, 634, 728, 942, 870, 830, 867, 836, 834–835, 945, 631, 631
* `Ix.Cert.Aggr.V7Child.verifiedQuad` — 621–623, 885, 624, 744, 182, 634, 728, 926, 830, 946, 826, 945, 631, 631, 631, 631
* `Ix.Cert.Aggr.V7Child.verifiedQuadChildren` — 621–622, 889, 660, 746, 890, 623–624, 744, 182, 634, 728, 942, 926, 830, 905, 899, 895–898, 945, 631, 631, 631, 631
* `Ix.Cert.Aggr.V7Child.wrapDispatch` — 621–622, 742–744, 634, 728, 942, 830, 947–948
* `Ix.Cert.Aggr.V7DirectKey.canonical_sizes` — 838, 949–950
* `Ix.Cert.Aggr.V7DirectKey.capacity` — 838, 951–954
* `Ix.Cert.Aggr.V7DirectKey.covered` — 838, 182, 323, 815, 951–952, 955–956, 66, 957
* `Ix.Cert.Aggr.V7DirectKey.dispatch` — 838, 949–950, 958
* `Ix.Cert.Aggr.V7DirectKey.first_message` — 838, 949, 959, 950, 960
* `Ix.Cert.Aggr.V7DirectKey.installed` — none
* `Ix.Cert.Aggr.V7DirectKey.shard_message` — 838, 949, 961, 950, 962–966
* `Ix.Cert.Aggr.V7DirectReceipt.accepted` — 838, 182, 323, 815, 955
* `Ix.Cert.Aggr.V7DirectReceipt.canonical` — 949, 961, 967–972
* `Ix.Cert.Aggr.V7DirectReceipt.qrom_bound` — 602–604, 377–381, 973–977, 1–3, 599, 978, 19, 979, 21, 601, 605–609, 980–981, 398, 982, 26–27, 217, 983
* `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound` — 984, 661–664, 985–988, 675–676, 989, 678–679
* `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound` — 984, 661–664, 985, 990, 700–701, 991–992, 678–679
* `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` — 984, 661–663, 993–997
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 998, 663–664, 999–1000, 986, 1001–1007
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 998, 663–664, 999–1000, 990, 700–701, 991, 1008, 678–679
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 1009–1011, 998, 663, 1012–1020
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 998, 663, 1021, 999, 1022–1023, 700–701, 1024–1025, 1006–1007
* `Ix.Cert.Aggr.aggregated_root_sound` — 1026–1060, 998, 663, 1061–1066
* `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok` — 1067–1068
* `Ix.Cert.Aggr.quadJoin_sound_19` — 1009–1010, 1069–1099, 1099, 1099, 1099, 1099, 1099–1103, 1100
* `Ix.Cert.Aggr.quadJoin_sound_20` — 1009–1010, 1069–1096, 1104, 1098–1099, 1099, 1099, 1099, 1099, 1099–1103
* `Ix.Cert.Frontend.verifyElabProof_e2e_sound` — 1105–1121, 1118–1121
* `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` — 1105–1107, 1122–1123, 1108–1112, 1115–1116, 1124, 1118–1121, 1118–1121
* `Ix.Cert.Frontend.verifyStandaloneElabV1_sound` — 1125, 1107–1112, 1126–1127
* `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts` — 623, 838, 811, 182, 1128
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding` — 623, 838, 182, 323, 1129–1132
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root` — 623, 838, 1133, 182, 1134–1136, 101, 1137–1139
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree` — 623, 851–852, 624, 813–814, 854–855, 815, 1140–1141
* `Ix.Cert.IxVMBridge.V7Envelope.root_binding` — 623, 838, 182, 1134, 1142, 1135, 1143, 323, 1144–1145
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root` — 838, 182, 1146, 744, 1147, 323, 416, 1148–1149
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root` — 838, 182, 1146, 744, 323, 416, 1150
* `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq` — 1135, 1143, 1147, 100, 1151–1155
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 1156, 8, 1157–1159, 19, 39–41, 21, 1160–1161, 24–27, 1162, 29, 1163–1164
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 1165, 7, 1156, 8, 1166–1168, 1159, 19, 39, 21, 1160–1161, 24–27, 1162, 29, 1163, 1169
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 593, 414, 1170–1175, 1172–1173, 58, 1176–1178, 58, 1179
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 1180, 810, 1181–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 1180, 810, 1181–1183, 1200–1201, 1186–1191, 357, 1202–1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 1180, 810, 1181–1182, 1204–1206, 1200, 1207–1211, 1186–1191, 357, 1202–1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 1212–1215, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 1212, 1216, 1214–1215, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 1212, 1217, 1214–1215, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 1212, 1218, 1214, 1219, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 1212, 1220–1228, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1214, 1229, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 1212, 1230–1231, 1222–1228, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1214, 1232, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 1212, 1233, 1214, 1219, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 1194, 336, 1195, 348, 1189, 350, 1196–1199
* `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds` — 507–516, 479–480, 482, 517–521, 499, 522–536, 516, 479–480, 482, 537–539, 520, 540, 499, 522, 541–547, 528, 548, 530–536, 516, 479–480, 482, 549–551, 520, 552, 499, 522, 553–557, 546–547, 476–486, 558–560, 490, 561, 492–497, 562, 499, 563–567, 307, 476–486, 558–560, 490, 561, 568, 494, 505–506, 495–497, 562, 499, 563–566, 476–486, 558–559, 569, 490, 570, 492–497, 562, 499, 571–574, 567, 307, 476–486, 558–559, 569, 490, 570, 568, 494, 505–506, 495–497, 562, 499, 571–574, 476–486, 558, 488–499, 575–578, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 575–578, 476–486, 558, 488–499, 579–582, 306–307, 476–486, 558, 488–491, 504, 494, 505–506, 495–499, 579–582
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 1234, 1205–1206, 1166, 1235–1238, 1159, 1239–1241, 6, 1242, 336–338, 1243, 348, 1189, 350, 1196–1197, 1244–1245
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — 593, 414, 1170, 1246, 595–597, 1247, 1–3, 599, 19, 600, 21, 601–604, 377–381, 605–611, 398, 1248, 26–27, 217, 613–615
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64` — 593, 414, 1170, 1249–1253, 242–243, 245, 1254–1258, 266, 1259–1264, 546–547
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 1180, 1265–1268, 593, 1234, 1205–1206, 1269–1274, 348, 1189, 350, 1196–1199
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 1180, 593, 1181–1183, 1234, 1205–1206, 1275–1277, 1270–1271, 1278, 348, 1189, 350, 1196–1199
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 1279–1303, 1297–1298, 1304–1307, 1294–1295, 1308–1310
* `Ix.Cert.Security.guardedArity_soundness_133` — 838, 1311, 1205–1206, 1312–1317, 1159, 6, 348, 1189, 350, 1197, 1245
* `Ix.Cert.Security.guardedField_soundness_133` — 838, 1311, 1205–1206, 1312–1316, 1159, 6, 348, 1189, 350, 1197, 1245
* `Ix.Cert.Security.guardedMemo_soundness_133` — 838, 1311, 1205–1206, 312–313, 323, 1318–1321, 1312–1316, 1159, 6, 348, 1189, 350, 1197, 1245
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 838, 1311, 1205–1206, 1312–1317, 1159, 6, 348, 1189, 350, 1197, 1245
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 838, 1311, 1205–1206, 1312–1317, 1159, 6, 348, 1189, 350, 1197, 1245
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 1165, 7, 1166–1167, 19, 39, 21, 1322, 23, 1323, 25–27, 1324–1327
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 1156, 8, 1157–1159, 19, 39–41, 21, 1160–1161, 24–27, 1162, 29, 1163, 1328
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch` — 838, 811, 182, 416, 1329
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe` — 1330–1332
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound` — 438–440, 66, 420–422, 439–440, 1333–1338, 433, 1339–1340, 66, 435–437, 66, 435, 439–440, 1334–1336, 1341, 1337–1338, 1342–1343, 66, 435–437, 66, 435
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` — 1344, 413, 1345–1346, 415–416, 1347–1349, 631, 1350–1351
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound` — 413–418, 211, 5, 212–214, 23, 215, 25–27, 216–218, 419, 66, 420–423, 426–431, 1352, 177–178, 178, 178–179, 66, 432–433, 1353, 66, 435–437, 66, 435
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` — 413–417, 444, 240–241, 289, 242–248, 290, 249, 291–292, 252, 293–296, 261, 263–264, 297, 266, 1354–1357, 306–307
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound` — 413–417, 444, 211, 5, 212–213, 230, 214, 23, 215, 25–27, 216–218, 445, 66, 420–423, 426, 428–431, 1358, 66, 432, 446, 427, 433, 1353, 66, 435–437, 66, 435, 447, 1359, 66, 435–437, 66, 435
* `Ix.Cert.Whir.FixedHopV7Claims.eq_word` — 1360, 634–635, 1361–1366
* `Ix.Cert.Whir.FixedHopV7Claims.root_aggregate` — 1360, 635, 1363, 838, 182, 1146, 744, 1147, 1367–1368, 323, 416, 1369–1370, 1365, 1148–1149, 1371–1376
* `Ix.Cert.Whir.FixedHopV7Claims.root_transfer` — 1360, 634, 1363, 1377–1378, 1364–1365, 1379–1381, 1375, 1382
* `Ix.Cert.Whir.FixedHopV7Claims.same_claims` — 1360, 634–635, 1361–1362, 1383, 1363, 841, 1384, 1364–1365, 1385–1387
* `Ix.Cert.Whir.FixedHopV7Claims.same_limbs` — 1360, 634–635, 1361–1362, 1383, 1363, 841, 1364–1365, 1388–1389
* `Ix.Cert.Whir.FixedHopV7Claims.source_checked` — 1360, 1367, 1390
* `Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64` — 1360, 634–635, 1383, 1363, 1391, 1364, 1392
* `Ix.Cert.Whir.FixedHopV7FullSound.root_checks` — 1360, 634–635, 1384, 1383, 1363–1364, 1393
* `Ix.Cert.Whir.FixedHopV7FullSound.root_wire` — 1360, 635, 1363, 838, 182, 1146, 744, 1147, 1367–1368, 323, 416, 1369–1370, 1148–1149, 1371–1373
* `Ix.Cert.Whir.V7BatchFraming.checked_batch` — 1394, 810, 1395, 811, 1396–1397
* `Ix.Cert.Whir.V7BatchFraming.checked_mismatch` — 1394, 810, 1395, 811, 967, 1398, 1396–1397, 1399–1400
* `Ix.Cert.Whir.V7BatchFraming.decoded_mismatch` — 1394–1395, 967, 1398, 1396, 1401, 1400
* `Ix.Cert.Whir.V7BatchFraming.direct_receipt` — 838, 182, 1146, 744, 624, 622, 698, 416, 44, 1402, 1394, 1403–1406
* `Ix.Cert.Whir.V7BatchFraming.fixed_receipt` — 838, 182, 1146, 744, 624, 1147, 1407–1408, 1395, 622, 698, 416, 44, 1402, 1394, 1409, 1149, 1404–1405, 1410, 1396, 1411
* `Ix.Cert.Whir.V7BatchFraming.reject_wrong_count` — 1394, 810, 1395, 811, 967, 1396, 1412–1413
* `Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin` — 838, 811, 182, 416, 1329
* `Ix.Cert.Whir.V7ClaimLink.direct_batch` — 838, 182, 1146, 744, 323, 416, 44, 1402, 1394, 1150, 1404
* `Ix.Cert.Whir.V7ClaimLink.fixed_batch` — 838, 182, 1146, 744, 1147, 1367, 323, 416, 44, 1402, 1394, 1148–1149, 1404, 1414
* `Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire` — 838, 811, 182, 1415, 416, 967, 1329, 1416, 164, 207, 1417–1422, 177–178, 178, 178–179
* `Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch` — 811, 967, 1423, 1416, 1424
* `Ix.Cert.Whir.V7FirstDraw.accepted_draw` — 55, 838, 811, 182, 1415, 416, 967, 164, 1425–1426, 1416, 1427–1428, 177–178, 178, 178–179, 1429–1430, 1429–1430, 1429–1430
* `Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit` — 55, 838, 811, 182, 1415, 416, 164, 1425–1427, 177–178, 178, 178–179
* `Ix.Cert.Whir.V7FirstDraw.decoder` — 55, 1402, 167, 1425, 1431–1433, 82–83, 87, 1434–1435
* `Ix.Cert.Whir.V7FirstDraw.draw` — 55, 1402, 167, 47, 44–46, 1436–1437, 1425, 1438–1443
* `Ix.Cert.Whir.V7FirstDraw.first_circuit` — 55, 1402, 167, 1425, 1444
* `Ix.Cert.Whir.V7FirstDraw.reached` — 55, 1402, 167, 811, 967, 1425, 1445, 1429–1430, 1429–1430, 1429–1430
* `Ix.Cert.Whir.V7Rom.accepted_first` — 55, 838, 811, 182, 1415, 416, 967, 164, 1446, 1426, 1416, 1427, 1447, 177–178, 178, 178–179, 1429–1430, 1429–1430, 1429–1430
* `Ix.Cert.Whir.V7Rom.accepted_start` — 55, 838, 811, 182, 1415, 416, 164, 1446, 1426–1427, 177–178, 178, 178–179
* `Ix.Cert.Whir.V7Rom.checked` — 55, 1446, 66–67, 66–67, 1448, 66–67, 1449, 58, 1450
* `Ix.Cert.Whir.V7Rom.observe` — 55, 1402, 167, 811, 967, 1446, 1451–1452, 1416, 1453, 1429–1430, 1429–1430, 1429–1430
* `Ix.Cert.Whir.V7Rom.start` — 55, 1402, 167, 47, 1446, 82–83, 1454–1456
* `Ix.Cert.compileWritten_sound_live` — 1457–1483, 1294–1299, 1484, 1301–1303, 1297–1298, 1304, 1485, 1306–1307, 1294–1295, 1308, 1486–1487, 1294–1296, 1488–1489, 1488, 1490–1491, 1297–1299, 1492, 1301–1303, 1297–1298, 1304, 1493, 1306–1307, 1294–1295, 1308, 1494–1495, 1294–1295, 1308, 1494–1495, 1294–1296, 1488–1489, 1488, 1490–1491, 1297–1299, 1492, 1301–1303, 1297–1298, 1304, 1493, 1306–1307, 1294–1295, 1308, 1494–1495, 1294–1295, 1308, 1494–1502
* `Ix.HostAdmission.Checked.no_empty_type` — 1503, 1458, 1504, 1474, 1468, 1505–1507, 1306–1307, 1508–1509
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 1503, 1458, 1504, 1474, 1468, 1505
* `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound` — 1503, 1458, 1510–1515, 1505, 1516–1518, 1517, 1519–1521, 1520, 1522, 1506–1507, 1306–1307, 1508–1509
* `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` — 1503, 1458, 1523–1524, 1512, 1525–1528, 1517–1518, 1517, 1519–1520, 1522, 1506–1507, 1306–1307, 1508–1509
* `Ix.HostAdmission.certify_pinned_trustAnchors` — 1474, 1468, 1504, 1529–1530, 1520–1521
* `Ix.Kernel.Admission.checkBytesStrict_no_empty_type` — 1531, 1458, 1532–1534, 1468, 1535–1539, 1506, 1540, 1306–1307, 1508, 1541
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 1531, 1458, 1533–1534, 1542, 1468, 1535–1538, 1543, 1506, 1540, 1306–1307, 1508, 1541
* `Ix.Kernel.model_exists` — 1544, 1457–1458, 1545–1548
* `Ix.Kernel.model_exists_cfg` — 1544, 1457–1458, 1545–1546, 1549, 1547, 1550
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 1551–1566, 144, 1567–1568, 1468, 1569–1580
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1657
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1594, 1658–1659, 1597–1619, 1660, 1621–1657
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 1567, 1661–1676, 1561–1562, 1677, 1618, 1678, 1032, 1679–1682, 1027–1029, 1033, 1683–1704, 1589, 1705–1711, 1624–1641, 1047, 1712–1725, 1038, 1726–1742, 324, 1743–1758, 1646–1657, 1759–1764
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 1457–1458, 1765, 1023, 1766–1776
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 1777–1781, 1676, 1782–1784, 1562, 1785–1811, 958, 1812–1821
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 1594, 1436, 323, 1794–1796, 1822–1825, 1804–1806, 1826–1827, 1696, 1828–1834, 1832, 1835–1840, 1834, 1841–1848
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 1777–1779, 1781, 1676, 1782–1784, 1562, 1785–1796, 1849, 1798–1806, 1850–1851, 1809, 1852–1855, 1813–1817, 1856–1858
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 1594, 1859–1871, 1869–1870, 1872–1873, 1860–1871, 1869–1870, 1872–1873
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 1594, 1436, 323, 1794–1796, 1822–1823, 1859, 1825, 1804–1806, 1826–1827, 1696, 1828–1831, 1850, 1874, 1809, 1875–1876, 1854–1855, 1813, 1877–1883
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 1777–1779, 1781, 1676, 1782, 1884, 1554, 1691, 144, 1794–1795, 1885–1896
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 1594, 1897, 1860–1871, 1869–1870, 1872–1873, 1860–1871, 1869–1870, 1872–1873
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 1898–1904, 1468, 1905–1915, 1912, 1916–1919, 1301–1302, 1908–1913, 1920–1925, 1301–1302, 1926, 1306–1307
* `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional` — 1503, 1458, 1927–1928, 1901, 1929–1930, 1468, 1931–1933, 1490, 1934–1935, 1302, 66, 1936–1938, 1908–1915, 1912, 1916–1917, 1908–1913, 1935, 1302, 1939, 1306–1307, 1920, 1935, 1302, 1939, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional` — 1503, 1458, 1901, 1929–1930, 1468, 1931–1932, 1940, 1490, 1934–1935, 1302, 66, 1936–1938, 1908–1915, 1912, 1916–1917, 1908–1913, 1935, 1302, 1939, 1306–1307, 1920, 1935, 1302, 1939, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` — 1503, 1458, 1901, 1929–1930, 1468, 1931, 1941–1942, 1935, 1302, 1935, 1302, 66, 1936–1938, 1908–1915, 1912, 1916–1917, 1908–1913, 1935, 1302, 1939, 1306–1307, 1920, 1935, 1302, 1939, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv` — 1503, 1458, 1901, 1929–1930, 1468, 1931, 1941–1942, 1490, 1934–1935, 1302, 1935, 1302, 66, 1936–1938, 1908–1915, 1912, 1916–1917, 1908–1913, 1935, 1302, 1939, 1306–1307, 1920, 1935, 1302, 1939, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional` — 1503, 1458, 1901, 1929–1930, 1468, 1931, 1943–1944, 1490, 1934–1935, 1302, 1908–1913, 1922–1925, 1935, 1302, 1945, 1306–1307, 1920, 1922–1925, 1935, 1302, 1945, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional` — 1503, 1458, 1901, 1929–1930, 1468, 1931, 1946–1947, 1490, 1934–1935, 1302, 1908–1913, 1922–1925, 1935, 1302, 1945, 1306–1307, 1920, 1922–1925, 1935, 1302, 1945, 1306–1307, 1908–1915, 1912, 1916–1919
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 1948, 323, 1949, 1741–1742, 1950–1951, 1032, 1952–1954, 1234, 1205, 1955, 593, 1956–1961, 1167, 1270, 1166, 1235–1236, 1962–1967, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 324, 1948, 323, 1949, 1741–1742, 1950–1951, 1032, 1952–1954, 1234, 1205, 1955, 593, 1956–1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 1972–1973, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 1567, 1974–2020, 322, 2021–2042, 6, 348, 2043, 350, 1196, 2044–2049
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 1567, 2050–2051, 1974–2003, 2052–2053, 2006–2020, 322, 2021–2037, 2054–2055, 2040–2042, 6, 348, 2043, 350, 1196, 2044–2049
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1969
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1824, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 1457–1458, 324, 2078, 1948, 323, 2079–2080, 1741–1742, 1950–1951, 1953, 2061, 1032, 2081, 1954, 1234, 1205, 1955, 593, 1956–1958, 2082, 2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2068, 2083–2084, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077
* `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied` — 312–313, 1032, 2085–2086, 1796, 323, 182, 2087–2090, 1760, 2091, 1762–1764, 2092–2095, 1763, 2096
* `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff` — 312–313, 1032, 2085–2086, 2097
* `IxCCAiur.IxVM.V7LeafMemo.replayed_iff` — 312–313, 1032, 2085–2086, 1796, 182, 622, 815, 2098–2099
* `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo` — 312–313, 1032, 1796, 2100–2101, 1037, 2102, 1045–1046, 1048, 1622, 2103–2111, 2090, 1760, 2091, 1762–1764, 2092–2095, 1763, 2096
* `IxCCAiur.IxVM.V7VectorRun.run_of_lowered` — 312–313, 1032, 1796, 2100–2101, 1045–1046, 1048, 2108, 2104–2106, 2110–2111, 1717–1718, 2112, 1720, 2113–2129, 2090, 1760, 2091, 1762–1764, 2092–2095, 1763, 2096
* `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain` — 1457–1458, 312–313, 1032, 2130, 1796, 2131, 1037, 2132–2133, 1622, 2103, 2134–2136, 815, 2137, 621–622, 144, 623–624, 813–814, 744, 816–818, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143–2149
* `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row` — 622, 815, 182, 2150, 66, 2151
* `IxCCAiur.IxVM.V7VerifiedLeaf.compiled` — 312–313, 1032, 1796, 2130, 622, 815, 182, 1503, 1458, 2131, 2150, 2152, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143
* `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique` — 622, 815, 2153–2155
* `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap` — 1457–1458, 312–313, 1032, 2130, 1796, 2131, 1037, 2132–2133, 1622, 2103, 2134–2136, 815, 2137, 851–852, 624, 853, 814, 744, 623, 854–857, 621, 2156–2157, 723, 722, 849–850, 858, 2158, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143
* `IxCCAiur.IxVM.V7VerifiedWrap.unpack` — 2159–2160
* `IxVM.Refinement.Endpoint.circuitComposed` — none
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 1032, 2161–2163, 1029, 2164–2165, 1033, 2166–2183, 1064, 2184, 1066
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — none
* `Refine.Aggr.ChildObserved.single` — 2185–2186, 634, 1436, 2187–2190
* `Refine.Aggr.FixedActive.result` — 1360, 2191–2197, 634, 2198–2202
* `Refine.Aggr.FixedAllowed.entry_blob` — 2203–2218, 634, 2219–2243
* `Refine.Aggr.FixedBatch.body` — 1360, 2244–2246, 634–635, 2199, 2247–2252
* `Refine.Aggr.FixedBatch.calculations` — 1360, 2185, 2244, 634, 2198–2199, 2253–2254
* `Refine.Aggr.FixedBatch.canonical` — 2185, 2255, 2244, 2256–2259
* `Refine.Aggr.FixedBatch.canonical_size` — 2260, 2244, 2261
* `Refine.Aggr.FixedBatch.entry` — 1360, 2262, 2186, 2255, 634–635, 2199, 2247–2248, 2263–2265, 436, 2266–2267
* `Refine.Aggr.FixedBatch.extract` — 1360, 2185, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2273–2277, 2264–2265, 436, 2278–2285
* `Refine.Aggr.FixedBatch.pinned` — 2185, 2255, 2244, 2191, 2256–2259, 2286–2289
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 2185, 2191, 2290
* `Refine.Aggr.FixedBinding.bridge` — 1360, 2262, 2270, 2203–2204, 2271, 2186, 634, 2198–2199, 2291–2295, 2277
* `Refine.Aggr.FixedBinding.catalog` — 1360, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2294, 2297, 2277
* `Refine.Aggr.FixedBinding.cross` — 1360, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2294, 2298, 2277
* `Refine.Aggr.FixedBinding.discharge` — 1360, 2299, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2294, 2300, 2277
* `Refine.Aggr.FixedBinding.dynamic` — 1360, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2294, 2301, 2277
* `Refine.Aggr.FixedBinding.eval` — 1360, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2294, 2302, 2277
* `Refine.Aggr.FixedBudget.extract` — 1360, 2185, 2191, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2303–2304, 2286, 2288, 2274–2277, 2264–2265, 436, 2305, 2285
* `Refine.Aggr.FixedBudget.result` — 1360, 2185, 2191, 2244, 634, 2198, 2306, 2199, 2307–2308, 2304, 2286, 2309, 2251, 2310–2312
* `Refine.Aggr.FixedChallenge.transcript` — 2185, 2255, 2191, 2244, 1360, 2313, 2304, 2286, 2257, 2314, 2258, 2310, 2315–2318, 634, 2198, 2306, 2319–2327, 2311, 2328–2330
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 316–317, 321–322, 319–320, 2331–2336, 314, 2337–2340, 330, 2341–2347
* `Refine.Aggr.FixedChildBridge.of_leaf` — 2185, 2348–2350, 316–317, 2351, 2010, 2352–2356, 2285, 2357
* `Refine.Aggr.FixedChildBridge.of_recursive` — 2185, 314, 2348–2350, 316–317, 2358–2359, 2352, 330, 2360–2367
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 316–317, 321–322, 319–320, 2331–2336, 2359, 314, 2349–2350, 2339–2340, 2368–2371
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 838, 2255, 2260, 2372–2375
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 838, 2255, 2260, 2372–2374, 2376
* `Refine.Aggr.FixedClaims.leaf` — 634, 874, 2377, 635, 2199, 2378, 2186, 2379, 1360, 323, 2255, 2272, 2380–2385, 2275, 2386–2394
* `Refine.Aggr.FixedClaims.recursive` — 634, 874, 2377, 635, 2199, 2378, 2186, 2379, 1360, 2348–2349, 2262, 2270, 2395, 2269, 2396–2397, 2272, 2398–2399, 2380–2381, 2400–2403, 2382–2383, 2404–2405, 2384, 2248, 2385, 2406–2411, 2391, 2412–2419, 2284, 2420–2421
* `Refine.Aggr.FixedComp.result` — 1360, 2422–2423, 634–635, 2199, 2424–2445, 2186, 2446–2449
* `Refine.Aggr.FixedDispatch.leaf` — 1360, 2262, 2269, 634–635, 2199, 323, 2270, 2204, 2271–2272, 2450–2451, 2385, 2275–2276, 2452, 2264–2265, 436
* `Refine.Aggr.FixedDispatch.recursive` — 1360, 2348–2349, 2262, 2270, 2269, 2272, 634–635, 2199, 2450, 2248, 2385, 2406–2408, 2453–2455, 2284, 2420–2421
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456, 2350, 2199, 2457–2458
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1360, 2185, 314, 2348–2350, 2199, 316–317, 2358, 2351, 2359, 2010, 2352, 330, 2353, 2360, 2354, 2361–2362, 2355, 2363–2364, 2459–2460, 2285, 2357, 2366–2367
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1360, 2350, 2199, 2461–2465
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — none
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456, 2350, 2466, 2457, 2467–2469
* `Refine.Aggr.FixedEntry.result` — 1360, 2271, 2296, 2186, 634, 2198–2199, 2470–2471
* `Refine.Aggr.FixedEval.result` — 1360, 2472–2473, 2429, 2474–2476, 965, 2477, 2186, 634–635, 2199, 2478–2481
* `Refine.Aggr.FixedExecution.calls` — 1360, 2185, 2255, 2191, 2244, 2199, 2482, 2304, 2286, 2483, 2310, 2277, 2484–2485
* `Refine.Aggr.FixedExecution.extract` — 1360, 2185, 2191, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2482, 2304, 2286, 2288, 2274–2277, 2264–2265, 436, 2486–2487, 2285
* `Refine.Aggr.FixedFingerprint.result` — 1360, 2473, 2429, 2474, 2488, 2472, 1436, 2489–2493, 2186, 634, 2198–2199, 2494–2497, 2480, 2498–2501
* `Refine.Aggr.FixedInputs.pull` — 1360, 2191, 2472, 1136, 634, 2198, 2272, 2199, 2502–2506
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1360, 634–635, 2325, 2379, 2186, 2507–2511
* `Refine.Aggr.FixedLimbs.result` — 1360, 2512, 634, 2198, 2272, 2199, 2513–2514
* `Refine.Aggr.FixedLoader.load_sys_one` — 2262, 2270, 2186, 634–635, 2199, 2515–2517, 2452
* `Refine.Aggr.FixedLogup.result` — 1360, 2472, 2488, 1436, 2518–2519, 2473, 2429, 2434, 2520–2521, 2490, 634, 2436–2445, 2522, 2476, 2523, 2446, 2524–2529, 101, 2530–2537, 2186, 635, 2199, 2538–2545
* `Refine.Aggr.FixedLookup.lookup` — 1360, 2191, 2472, 1136, 634, 2198, 2272, 2199, 2546, 2504–2505, 2547
* `Refine.Aggr.FixedMaps.circuit` — 1360, 634, 2198, 2272, 2199, 1136, 2191, 2548–2550
* `Refine.Aggr.FixedMeta.read` — 1360, 2191–2192, 1136, 2424, 634, 2198–2199, 2272, 2551–2563, 2550, 2564–2574
* `Refine.Aggr.FixedNode.circuit` — 1360, 2191–2192, 1136, 2424, 634, 2198, 2272, 2199, 2575, 2563, 2550
* `Refine.Aggr.FixedNode.reads` — 1360, 2191, 2472–2473, 2576–2577, 1136, 634, 2198, 2272, 2199, 2578–2579
* `Refine.Aggr.FixedOodLoop.result` — 1360, 2191, 2580–2592, 2432, 2430–2431, 2434, 2593–2594, 2438, 2444, 2595–2604, 2186, 634–635, 2325, 2605–2621
* `Refine.Aggr.FixedPair.pair` — 1360, 2622–2623, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2624–2625, 2277
* `Refine.Aggr.FixedPair.structural` — 1360, 2622–2623, 2262, 2270, 2203–2204, 2271, 2296, 2186, 634, 2198–2199, 2624, 2626, 2277
* `Refine.Aggr.FixedPair.wrap` — 1360, 2299, 2262, 2270, 2203–2204, 2271, 2186, 634, 2198–2199, 2627, 2624, 2628, 2465, 2629–2631
* `Refine.Aggr.FixedParent.child` — 1360, 2185, 2191, 2348–2349, 2262, 2270, 2269, 2272, 634, 2198–2199, 2632, 2304, 2286, 2288, 2633, 2406, 2634–2638, 2277, 2484
* `Refine.Aggr.FixedParent.covered_miss_le` — 1009, 2639, 26, 2640
* `Refine.Aggr.FixedParent.extract` — 1360, 2185, 2191, 2349–2350, 634, 2198–2199, 2186, 2641, 2632, 2304, 2286, 2288, 2636, 2642–2643, 2277, 2484, 2644–2647
* `Refine.Aggr.FixedParent.of_replay` — 1360, 2185, 2191, 2349–2350, 634, 2198, 2186, 2199, 2648–2649, 2644–2647
* `Refine.Aggr.FixedPinLoop.result` — 1360, 2192–2193, 2650–2651, 2306, 2652, 2186, 634, 2198–2199, 2653–2658
* `Refine.Aggr.FixedPinRows.result` — 1360, 2191–2193, 2659, 2194, 2660, 2195, 2320, 634, 2198–2199, 2661–2664
* `Refine.Aggr.FixedPolicy.extract` — 1360, 2185, 2191, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2665, 2304, 2286, 2288, 2274–2277, 2264–2265, 436, 2279, 2666, 2285
* `Refine.Aggr.FixedPolicy.tableFacts` — 1360, 2191, 2199, 2244, 634, 2198, 2185, 2667, 2248, 2256, 2286, 2668, 2253
* `Refine.Aggr.FixedPolicy.widths` — 1360, 2191, 2199, 2244, 634, 2198, 2669, 2251, 2253
* `Refine.Aggr.FixedPrep.merkle` — 1360, 634, 2198, 2379, 2199, 2670–2672
* `Refine.Aggr.FixedPrep.result` — 1360, 634, 2198, 2379, 2199, 2670–2672
* `Refine.Aggr.FixedRangeEntry.child` — 1360, 2348–2349, 634, 2198, 2186, 2199, 2262, 2270, 2269, 2673, 2406–2408, 2674, 2454–2455, 2284, 2420–2421
* `Refine.Aggr.FixedRangeEntry.join` — 1360, 2348–2349, 634, 2198, 2186, 2296, 2199, 2262, 2270, 2673, 2406–2408, 2675, 2454–2455, 2284, 2420–2421, 2284, 2420–2421
* `Refine.Aggr.FixedRangeEntry.leaf` — 1360, 634, 2198, 2186, 2296, 2199, 2676, 2508, 2262, 2270, 2673, 2677–2679, 2454
* `Refine.Aggr.FixedRangeEntry.output` — 1360, 634, 2198, 2186, 2296, 2199, 2673, 2680, 2277
* `Refine.Aggr.FixedRangeEntry.root` — 1360, 2348–2349, 634, 2198, 2186, 2296, 2199, 2508, 2262, 2270, 2673, 2677, 2633, 2406–2408, 2681, 2454–2455, 2284, 2420–2421
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 1009, 2639, 26, 2640
* `Refine.Aggr.FixedRangeExecution.extract` — 1360, 2185, 2191, 2349–2350, 634, 2198, 2186, 2199, 2682, 2648, 2484, 2644–2647
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1360, 2185, 2191, 2349–2350, 634, 2198, 2186, 2199, 2682, 2648–2649, 2644–2647
* `Refine.Aggr.FixedRangeLeaf.verify` — 1360, 2185, 2191, 2199, 2198, 2683–2685, 2381, 2686, 2306, 2319, 2652, 2321–2324, 2687–2688, 2304, 2286, 2689–2696, 2277, 2484, 2697–2699
* `Refine.Aggr.FixedRangeTree.join` — 2185, 2191, 2348–2350, 2700–2708
* `Refine.Aggr.FixedRangeTree.leaf` — 2185, 2191, 2348–2350, 2709
* `Refine.Aggr.FixedRangeTree.reconstruct` — 2185, 2191, 2348–2349, 2683, 2710–2719, 2697–2698
* `Refine.Aggr.FixedRangeTree.result` — 2185, 2191, 2348–2350, 2304, 2286, 2257, 2288, 2720–2724
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1360, 2262, 2270, 2395, 2269, 2186, 2515, 634, 2398, 635, 2402–2403, 2725, 2248, 2516, 2409, 2726, 2417–2418, 2727–2728
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1360, 2262, 2270, 2395, 2269, 2186, 2515, 634, 2398, 635, 2402–2403, 2725, 2248, 2516, 2409, 2726, 2417–2419, 2727–2728, 2421, 2284, 2420
* `Refine.Aggr.FixedRecursive.result` — 1360, 2262, 2270, 2395, 2269, 2186, 634, 2398, 635, 2402–2403, 2725, 2348–2349, 2248, 2406, 2409, 2726, 2417–2419, 2727–2731, 2284, 2420–2421
* `Refine.Aggr.FixedRomPull.result` — 1360, 2191, 2472, 1136, 634, 2198, 2272, 2199, 2732–2737
* `Refine.Aggr.FixedRoots.facts` — 1360, 2191, 1136, 2192, 2424–2425, 2738, 2563, 2739
* `Refine.Aggr.FixedRoots.result` — 1360, 2472, 2488, 1436, 2473, 2740, 2429, 2474, 2529, 2434, 2595, 2603, 2186, 634, 2198–2199, 2741–2742, 2523, 2743–2746, 2480, 2747
* `Refine.Aggr.FixedSamples.bound` — 2199, 2748–2751, 2186, 634–635, 2752–2755
* `Refine.Aggr.FixedSamples.covered_failure_le` — 1009, 2639, 26, 2640
* `Refine.Aggr.FixedSamples.failure` — 2199, 2756, 436, 2757, 436, 2758
* `Refine.Aggr.FixedSamples.twoRejected` — 2339, 2199, 2759, 2756
* `Refine.Aggr.FixedShard.result` — 1436, 1360, 2191, 2580, 2760–2763, 2430–2431, 2764, 2660, 2306, 2765–2769, 2320, 2186, 634–635, 2199, 2770–2790
* `Refine.Aggr.FixedShardLoop.shards` — 1360, 2185, 2255, 2244, 2199, 2791, 2483, 2485, 634, 2198, 2306, 2652, 2320, 2324, 2321–2323, 2792, 2272, 2325, 2793–2802
* `Refine.Aggr.FixedSplit.result` — 1360, 2191–2192, 2803, 2584, 2193, 2660, 634, 2198, 2196–2197, 2652, 2768, 2319, 2199, 2804–2810
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1360, 2185, 314, 2191, 2359, 2010, 2456, 2811
* `Refine.Aggr.FixedTraversal.extract_range` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456–2457, 2812, 769, 2813, 2350, 2814–2820
* `Refine.Aggr.FixedTraversal.extract_tree` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456–2457, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829–2831
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2832
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1360, 2185, 2191, 2359, 2833–2837
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829, 2838–2848
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456–2457, 2812, 769, 2350, 2849–2850, 2815–2816, 2285, 2851, 2817–2820
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829, 2838–2840, 2852–2854
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 2185, 316–317, 2010, 2350, 2340, 2345
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456–2457, 2812, 769, 2813, 2683, 2855–2856
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829, 2838, 2857–2858
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829, 2838, 2859
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 314, 316–317, 2359, 2349–2350, 2340, 2860
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 314, 316–317, 2359, 2010, 2861, 2349–2350, 2340, 2862
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1360, 2185, 314, 2191, 2359, 2456, 2812, 769, 2813, 2350, 2829, 2838, 2863
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1360, 2185, 314, 2191, 316–317, 2358, 2351, 2359, 2010, 2456–2457, 2812, 769, 2864–2866
* `Refine.Aggr.FixedVerifiedNode.extract` — 2867, 2185, 2191, 323, 316–317, 321–322, 319–320, 2331–2336, 2339, 314, 2813, 2868–2871, 2682, 2632, 2304, 2286, 2288, 2872, 2090, 1760, 2091, 1762–1764, 2873–2875, 1066, 2876–2877, 2644–2647
* `Refine.Aggr.FixedVerifier.acceptance` — 1360, 2185, 2255, 2191, 2244, 2199, 634, 2198, 2482, 2304, 2286, 2288, 2483, 2310, 2277, 2253, 2878, 2484–2485, 2285
* `Refine.Aggr.FixedVerifier.extract` — 1360, 2185, 2191, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2632, 2304, 2286, 2288, 2274–2277, 2264–2265, 436, 2486, 2285
* `Refine.Aggr.FixedVerifier.gates` — 1360, 2185, 2191, 2268, 323, 2269, 2262, 2270, 2204, 2271–2272, 634–635, 2199, 2632, 2304, 2286, 2288, 2274–2277, 2455, 2879, 1206, 2880–2882, 2285, 2883
* `Refine.Aggr.FixedVerifier.ood` — 1360, 2191, 2580, 2884, 2584–2592, 2432, 2430–2431, 2434, 2593–2594, 2438, 2444, 2595–2604, 2186, 634–635, 2325, 2605–2621
* `Refine.Aggr.FixedVerifier.output` — 2185, 2255, 2244, 323, 2725, 2272, 2483, 2885–2888
* `Refine.Aggr.FixedVerifier.shards` — 1360, 2185, 2255, 2191, 2244, 2199, 634, 2198, 2889–2890, 2304, 2286, 2483, 2310, 2277, 2484, 2253, 2891, 2760, 1136, 2762, 2660, 2306, 2652, 2766, 2769, 2767–2768, 2320, 2186, 634, 2198, 2325, 2892, 2793, 2893–2903, 2663, 2904
* `Refine.Aggr.FixedWeights.weights` — 1360, 2191, 2199, 634–635, 2272, 2905–2909
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 1581, 1457–1458, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2919–2920, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2917–2918, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 1581, 1457–1458, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1235–1236, 1962–1965, 2919–2920, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked` — 1581, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2016, 2922–2924
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 316–317, 2359, 2010, 2813, 2349, 2925, 769, 312–313, 2352, 2926–2934
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 316–317, 2359, 2010, 2813, 2935, 769, 312–313, 2936–2938, 2929–2934
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 316–317, 2359, 2010, 2939, 2813, 2935, 769, 312–313, 2940–2941, 2938, 2942
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 316–317, 2359, 2010, 2813, 2339, 769, 2943–2949, 2352, 2950, 2926, 2951–2955, 2952–2954, 2956, 2930–2934, 2930–2934
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 1581, 1567, 998, 663, 2996, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2979, 2982, 2997, 2983–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2982, 2997, 2983–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2996, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2979, 2982, 2997, 2983–2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2982, 2997, 2983–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 1581, 1567, 998, 663, 2998, 999, 2999, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 2976–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 1581, 1567, 3006–3012, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 2976–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2976–2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 1581, 1567, 3006–3012, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 2976–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 1581, 1457–1458, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 1581, 1457–1458, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 2987, 343–346, 2988–2989, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 1581, 1567, 998, 663, 2998, 999, 2999, 318, 314, 316, 319, 321, 330–332, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975, 340–346, 3013, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 1581, 1567, 1011, 998, 663, 3020, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 1011, 998, 663, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1581, 1567, 998, 663, 3021, 999, 3022, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 3021, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1581, 1567, 3006–3012, 318, 314, 316, 319, 321, 330–332, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975, 340–346, 3013, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 336–339, 336–338, 2975, 340–346, 3019, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 1581, 1567, 998, 663, 2998, 999, 2999, 314, 316, 319, 321, 330–332, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975, 365, 341–346, 3023, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 1581, 1567, 1011, 998, 663, 3020, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 1011, 998, 663, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1581, 1567, 998, 663, 3021, 999, 3022, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 3021, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1581, 1567, 3006–3012, 314, 316, 319, 321, 330–332, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975, 365, 341–346, 3023, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 336–339, 336–338, 2975, 365, 341–346, 3024, 348–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 2813, 3025, 2349, 2372, 3026–3032
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 323, 2813, 3033
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 323, 2813, 316–317, 321–322, 319–320, 2331–2336, 2339, 314, 2868–2870, 3034
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 323, 2813, 312–313, 2349–2350, 3035–3040
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 323, 2813, 316–317, 321–322, 319–320, 2331–2336, 2339, 314, 312–313, 2868–2870, 3041–3043, 3034, 3044–3046, 3040
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 323, 316–317, 321–322, 319–320, 2331–2334, 314, 312–313, 3047–3048, 2868–2870, 3041–3043, 3049–3050, 3050–3052, 3044–3046, 3040, 3053–3054, 356, 3055–3056, 2930–2934
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 2349–2350, 3035
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 316–317, 2359, 2010, 2349–2350, 312–313, 3057, 2339, 3058, 769, 3059–3062, 2930–2934
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 316, 2359, 312–313, 3063, 324, 2010, 317, 322, 320, 3064, 1661, 1073, 3065–3072, 759, 3073, 26, 3074–3078, 266, 357–359, 2990, 357–358, 361–362
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 312–313, 323, 2813, 2349–2350, 3035
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 312–313, 323, 2813, 3079, 316–317, 3080–3086, 2339, 3087–3089
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 312–313, 323, 2813, 3079, 316–317, 3080, 3087–3088
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 998, 663, 3021, 999, 3022, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 1011, 998, 663, 3020, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 3021, 999, 3022, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 1011, 998, 663, 3020, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 3021, 999, 3022, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 340–346, 3124, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 1011, 998, 663, 3020, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 365, 341–346, 3132, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3133, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 6, 3134–3138
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3133, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 6, 3134–3138
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3133, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 3139–3140, 3134–3138, 3141–3142, 340–346, 3124, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3133, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3139–3140, 3134–3138, 3141–3142, 365, 341–346, 3132, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 1661, 759, 382, 3065, 3151–3153, 3073, 26, 3074, 3154
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 1009, 2639, 26, 2640
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 1009, 2639, 26, 2640
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 1009, 2639, 26, 2640
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 2339, 2711, 3155–3156
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1360, 2185, 314, 2191, 316–317, 322, 2358, 2351, 2359, 2010, 2456, 3063, 2457, 324, 320, 3064, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1360, 2185, 314, 2191, 316–317, 322, 2358, 2351, 2359, 2010, 2456, 3063, 2457, 324, 320, 3064, 2944, 2948, 3159, 2255, 3160–3162, 2812, 769, 2350, 3163, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 2185, 316–317, 322, 2010, 3063, 324, 320, 3064, 3164–3168
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1360, 2185, 314, 2191, 316–317, 321–322, 319–320, 2331–2334, 2358, 2351, 2359, 2010, 2456, 3047–3048, 2457, 331–332, 3169, 3049–3050, 3170, 3050, 3171–3175, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted` — 1360, 2185, 314, 2191, 316–317, 322, 2358, 2351, 2359, 2010, 2456, 3063, 2457, 324, 320, 3064, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted` — 1360, 2185, 314, 2191, 316–317, 322, 2358, 2351, 2359, 2010, 2456, 3063, 2457, 324, 320, 3064, 2944, 2948, 3159, 2255, 3160–3162, 2812, 769, 2350, 3163, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 2185, 2255, 2260, 323, 2879, 1206, 2880–2881, 2256, 3176, 2885, 2882–2883
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 3215–3220, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 998, 663, 2998, 999, 3226–3257
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3215–3220, 3223, 998, 663, 2998, 999, 3226–3256, 3258
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3215–3220, 3223, 1011, 998, 663, 3020, 3227–3256, 3259
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3215–3220, 3223, 998, 663, 3021, 999, 3260, 3227–3256, 3261
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3215–3220, 3223, 3227–3244, 3262, 3245, 3263, 3247–3253, 3264, 3255–3256, 3265–3266
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3267–3270, 3109–3110, 3271, 3112–3114, 3272–3275, 3227–3231, 3276, 3233–3235, 3277–3279, 3239–3240, 3242, 3280–3282, 3250, 3283–3286
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3217, 3216, 3220, 3219, 3267–3270, 3109–3110, 3271, 3112–3114, 3272–3275, 998, 663, 2998, 999, 3226–3231, 3287, 3233–3235, 3288–3290, 3239–3240, 3243, 3242, 3280, 3291–3293, 3251, 3250, 3283, 3294–3297
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3217, 3216, 3220, 3219, 3267–3270, 3109–3110, 3271, 3112–3114, 3272–3275, 1011, 998, 663, 3020, 3227–3231, 3287, 3233–3235, 3288–3290, 3239–3240, 3243, 3242, 3280, 3291–3293, 3251, 3250, 3283, 3294–3296, 3298
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3217, 3216, 3220, 3219, 3267–3270, 3109–3110, 3271, 3112–3114, 3272–3275, 998, 663, 3021, 999, 3260, 3227–3231, 3287, 3233–3235, 3288–3290, 3239–3240, 3243, 3242, 3280, 3291–3293, 3251, 3250, 3283, 3294–3296, 3299
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3217, 3216, 3220, 3219, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 3227–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3262, 3303–3305, 3251, 3250, 3252, 3306–3310
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 2051, 3177–3194, 3311–3312, 3197–3203, 3313–3314, 2015, 2018, 3315, 2016, 3316, 2019–2020, 322, 2021–2025, 3317–3318, 2029–2031, 2033–2034, 3319–3323, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3217, 3216, 3220, 3219, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 3227–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3262, 3303–3305, 3251, 3250, 3252, 3306–3310
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3227–3231, 3324, 3233–3235, 3325–3327, 3239–3240, 3242, 3262, 3328, 3250, 3329–3331
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 3227–3231, 3332, 3233–3235, 3333–3335, 3239–3240, 3244, 3242, 3336–3337, 3252, 3250, 3338–3341
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 1581, 1457–1458, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 1951, 1953, 2061, 1032, 2062, 1954, 1234, 1205, 1955, 593, 1956–1958, 3342, 2065, 1167, 1270, 1166, 3343, 1962, 2066–2068, 3344–3345, 6, 348, 1189, 350, 1197, 1969
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 2943–2944, 316–317, 2359, 2010, 2945–2948, 769, 2339, 3346–3348, 2255, 3161, 3349–3350, 2930–2934, 2930–2934
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 316–317, 2359, 2010, 2349–2350, 3035, 3351–3352
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 312–313, 316, 321, 319, 2359, 3353, 3042–3043, 2813, 3354–3356
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 3063, 1180, 1265–1266, 3095, 1268, 3096–3105, 312–313, 316, 2359, 324, 2010, 317, 322, 320, 3357–3360, 346, 3361, 348, 1189, 350, 3144, 1197, 3362, 1199, 3363, 356–357, 3364, 359, 3365, 357, 3364, 361–362, 3365, 357, 3364, 3366
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 3063, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 312–313, 316, 2359, 324, 2010, 317, 322, 320, 3357–3360, 346, 3361, 348, 1189, 350, 1197, 1199, 3363, 356–357, 3364, 359, 3365, 357, 3364, 361–362, 3365, 357, 3364, 3366
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1212, 3375, 1214–1215, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 2987, 343–346, 3376, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363, 1194, 336, 1195, 348, 1189, 350, 1196–1199, 2987, 343–346, 3376, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127, 3378–3379, 3130–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1212, 3380, 1214, 3381–3383, 1215, 3384–3387, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1212, 3375, 1214, 3381–3383, 1215, 3384–3386, 3388, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3389–3390, 3008–3010, 3391, 3012, 3392–3405, 663, 1180, 1265–1266, 3095, 1268, 3096–3105, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2976–2980, 3406, 2982–2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980, 3406, 2982–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 1265–1266, 3095, 1268, 3096–3105, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 1265–1266, 3095, 1268, 3096–3105, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 1265–1266, 3095, 1268, 3096–3105, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 1265–1266, 3095, 1268, 3096–3105, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 1265–1266, 3095, 1268, 3096–3105, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 365, 341–346, 3024, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 1265–1266, 3095, 1268, 3096–3105, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 365, 341–346, 3024, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 1265–1266, 3095, 1268, 3096–3105, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 365, 341–346, 3024, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 1265–1266, 3095, 1268, 3096–3105, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 365, 341–346, 3024, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 1581, 1567, 998, 663, 1180, 1265–1266, 3095, 1268, 3096–3105, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2987, 343–346, 2988–2989, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 1265–1266, 3095, 1268, 3096–3105, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2976–2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 2993–2994, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 340–346, 3019, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 998, 663, 2998, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1581, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 3006–3012, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199, 365, 341–346, 3024, 348, 3125, 350, 3126–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 1581, 1567, 998, 663, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2974, 6, 336–339, 336–338, 2975–2987, 343–346, 2988–2989, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 336–339, 336–338, 2975–2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 1265–1268, 3106, 3096–3098, 3108–3115, 3407, 3101, 3408–3410, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 1265–1268, 3106, 3096–3098, 3108, 3411, 3407, 3101, 3408–3410, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2880, 3412, 1180, 1265–1266, 3413, 1268, 3106, 3096–3098, 3222, 3109–3115, 3407, 3101, 3414, 3409–3410, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 3106, 1181–1183, 3096–3098, 3222, 3415–3417, 3407, 3101, 3418, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108, 3411, 3116–3118, 3101, 3119–3120, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 3106, 1181–1182, 3107, 3097–3098, 3222, 3109–3115, 3122, 3117–3118, 3101, 3119–3120, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 1180, 3106, 1181–1182, 3107, 3097–3098, 3222, 3415, 3122, 3117–3118, 3101, 3119–3120, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 2987, 343–346, 2988, 2995, 348, 3125, 350, 3126–3131, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 1265–1266, 3095, 1268, 3096–3105, 998, 663, 2998, 999, 2999, 318, 326, 3419
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 1265–1266, 3095, 1268, 3096–3105, 3420–3426, 318, 326, 3419
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1581, 1567, 1180, 1265–1266, 3095, 1268, 3096–3105, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994, 318, 3427, 3419
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 1265–1266, 3095, 1268, 3096–3105, 998, 663, 2998, 999, 2999, 3428
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 1265–1266, 3095, 1268, 3096–3105, 3420–3426, 3428
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1581, 1567, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994, 318, 3427, 3419
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 1581, 1567, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 316, 3428, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 998, 663, 2998, 999, 2999, 318, 326, 3419, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 3420–3426, 318, 326, 3419, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 998, 663, 2998, 999, 2999, 3428, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 1180, 3106, 1181–1182, 3107, 3097–3098, 3121, 3100, 3122, 3117–3118, 3101, 3119–3120, 3420–3426, 3428, 1186–1191, 357, 3123, 1203, 1194, 336, 1195, 348, 1189, 350, 1197, 1199
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 998, 663, 2998, 999, 2999, 318, 326, 3419, 3429–3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 998, 663, 3021, 999, 3022, 318, 326, 3419, 3429–3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 3420–3426, 318, 326, 3419, 3429–3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 998, 663, 2998, 999, 2999, 3428–3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 3420–3426, 3428–3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994, 318, 3427, 3419, 3432–3433, 3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994, 998, 663, 3021, 999, 3022, 318, 3427, 3419, 3434–3436, 3431
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1581, 1567, 316, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 317, 322, 2967–2969, 335, 2971, 2993–2994, 3420–3426, 318, 3427, 3419, 3434–3436, 3431
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 998, 663, 2998, 999, 3226–3231, 3437, 3233–3235, 3438, 3301, 3439, 3239–3243, 3440–3442, 3249–3251, 3443–3446
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 1011, 998, 663, 3020, 3227–3231, 3437, 3233–3235, 3438, 3301, 3439, 3239–3243, 3440–3442, 3249–3251, 3443–3445, 3447
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 998, 663, 3021, 999, 3448, 3227–3231, 3437, 3233–3235, 3438, 3301, 3439, 3239–3243, 3440–3442, 3249–3251, 3443–3445, 3449
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 3215–3216, 3221, 3218–3219, 3096–3099, 3450–3451, 3224–3225, 3227–3231, 3452, 3233–3235, 3453, 3301, 3454, 3239–3242, 3244, 3455–3457, 3249–3250, 3252, 3458–3461
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 3215–3216, 3221, 3218–3219, 3097–3098, 3222, 3109–3115, 3223–3225, 3227–3231, 3452, 3233–3235, 3453, 3301, 3454, 3239–3242, 3244, 3455–3457, 3249–3250, 3252, 3458–3460, 3462
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3217, 3216, 3220, 3219, 3223, 998, 663, 2998, 999, 3226–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3303, 3463, 3305, 3251, 3250, 3252, 3306, 3464, 3308, 3465
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 2051, 3177–3194, 3311–3312, 3197–3203, 3313–3314, 2015, 2018, 3315, 2016, 3316, 2019–2020, 322, 2021–2025, 3317–3318, 2029–2031, 2033–2034, 3319–3323, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3217, 3216, 3220, 3219, 3223, 998, 663, 2998, 999, 3226–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3303, 3463, 3305, 3251, 3250, 3252, 3306, 3464, 3308, 3465
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3217, 3216, 3220, 3219, 3223, 1011, 998, 663, 3020, 3227–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3303, 3463, 3305, 3251, 3250, 3252, 3306, 3464, 3308, 3466
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2957–2958, 316, 321, 319, 2359, 2959–2961, 3211–3214, 3097–3098, 3221–3222, 3109–3115, 3224–3225, 3217, 3216, 3220, 3219, 3223, 998, 663, 3021, 999, 3448, 3227–3231, 3287, 3233–3235, 3300–3302, 3239–3240, 3243, 3242, 3244, 3303, 3463, 3305, 3251, 3250, 3252, 3306, 3464, 3308, 3467
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3097–3098, 3221, 3108–3115, 3468, 3224–3225, 3216, 3219, 3227–3231, 3332, 3233–3235, 3333–3335, 3239–3240, 3244, 3242, 3336, 3469, 3252, 3250, 3338, 3470–3471
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 3216, 3219, 3227–3231, 3332, 3233–3235, 3333–3335, 3239–3240, 3244, 3242, 3336, 3469, 3252, 3250, 3338, 3470, 3472
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3097–3098, 3221–3222, 3109–3115, 3223–3225, 3216, 3219, 3227–3231, 3332, 3233–3235, 3333–3335, 3239–3240, 3244, 3242, 3336–3337, 3252, 3250, 3338–3340, 3473
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 1581, 1567, 1974–1997, 1999–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3479–3480, 3249–3250, 3481–3484
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1581, 1567, 1974–1986, 3215, 1987–1997, 1999–2003, 3218, 2004–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 3216, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3219, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3485–3486, 3249–3250, 3481–3483, 3487
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 1581, 1567, 1974–1997, 1999–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3479–3480, 3249–3250, 3481–3483, 3488
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1581, 1567, 1974–1986, 3215, 1987–1997, 1999–2003, 3218, 2004–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 3216, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3219, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3485–3486, 3249–3250, 3481–3483, 3489
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 1581, 1567, 1974–1997, 1999–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3479, 3490, 3249–3250, 3481, 3491–3492
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 1581, 1567, 1974–1986, 3215, 1987–1997, 1999–2003, 3218, 2004–2005, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 3216, 2021–2025, 3207–3208, 2028–2031, 2033–2037, 3219, 3474–3475, 3227–3231, 3476, 3233–3235, 3477, 3334, 3478, 3239–3242, 3485, 3493, 3249–3250, 3481, 3491, 3494
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1236, 1962–1965, 2917–2918, 3227–3231, 3495, 3233–3235, 3496, 3326, 3497, 3239–3240, 3498–3502
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 1581, 1457–1458, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 3503, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1236, 1962–1965, 1157, 2917–2918, 3227–3231, 3495, 3233–3235, 3496, 3326, 3497, 3239–3240, 3498, 3504, 3500–3501, 3505
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 3503, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1236, 1962–1965, 1157, 2917–2918, 3227–3231, 3495, 3233–3235, 3496, 3326, 3497, 3239–3240, 3498, 3504, 3500, 3506–3508
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 1951, 1953, 2061, 1032, 2062, 1954, 1234, 1205, 3503, 1955, 593, 1956–1958, 3342, 2065, 1167, 1270, 1166, 1236, 1962, 2066–2068, 1157, 3344–3345, 3227–3231, 3495, 3233–3235, 3496, 3326, 3497, 3239–3240, 3498, 3504, 3500, 3506–3507, 3509
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 1951, 1032, 2915, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2916, 2064, 1961, 1167, 1270, 1166, 1236, 1962–1965, 2917–2918, 3227–3231, 3495, 3233–3235, 3496, 3326, 3497, 3239–3240, 3498–3500, 3506–3507, 3510
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 3511–3516
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 3511–3512, 3515, 3513–3514, 3517
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 3511–3512, 3518, 3515, 3513–3514, 3519–3520
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 3511–3515, 3521, 3520, 3522
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 3511–3512, 3520, 3523–3525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 3511–3512, 3520, 3523–3524
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 3511–3512, 3514, 144, 3526, 2519, 3527, 3515, 3528–3538
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 3511–3512, 3515, 3514, 144, 3526, 2519, 3527–3537, 3539
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 3511, 3523–3524
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 3540–3545
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 3546–3548, 3540–3542, 3549–3551
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 3540–3542, 3549–3551
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 3511–3514, 3520, 3552
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 3511–3512, 3434, 3520, 3523–3524, 3553–3554
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 144, 3515, 3555–3556
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 3511, 3523–3524
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 3511, 3523–3524, 3557–3558
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 3511, 26, 144, 3515, 3528, 3559, 1458, 312–313, 3560, 323–324, 3561–3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 3511, 26, 144, 3515, 3528, 3559, 1458, 312–313, 3560, 323–324, 3561–3572, 3580, 3574–3578, 3581, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 3511, 26, 144, 3515, 3528, 3559, 1458, 312–313, 3560, 323–324, 3561–3567, 3582–3585, 3569, 3571, 3586–3587, 3574–3576, 3588–3589, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 3511, 26, 144, 3515, 3528, 3559, 1458, 312–313, 3560, 323–324, 3561–3567, 3582–3585, 3569, 3571, 3586, 3590, 3574–3576, 3588–3589, 3591, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 3511, 26, 3559, 1458, 312–313, 1234, 323–324, 3526, 2519, 3528, 3561, 3592–3593, 3564–3565, 3594–3599, 3576, 3600–3601, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 3511, 26, 144, 3515, 3559, 1458, 312–313, 1234, 323–324, 3526, 3561, 3592–3593, 3564–3565, 3594–3598, 3573, 3602, 3576, 3600, 3603, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 3511, 26, 144, 3527, 3559, 1458, 312–313, 1234, 323–324, 3526, 3561, 3592–3593, 3564–3565, 3594–3598, 3555, 3602, 3604, 3576, 3600, 3605, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 3511, 26, 144, 3559, 1458, 312–313, 1234, 323–324, 3561, 3592–3593, 3564–3565, 3594–3598, 3573, 3606, 3576, 3600, 3607–3608, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 3511, 26, 144, 3527, 3559, 1458, 312–313, 1234, 323–324, 3526, 3561, 3592–3593, 3564–3565, 3594–3595, 1166, 3609–3611, 3597, 3587, 3602, 3576, 3600, 3612, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 3511, 26, 144, 3527, 3559, 1458, 312–313, 1234, 323–324, 3526, 3561, 3592–3593, 3564–3565, 3594–3595, 1166, 3609–3611, 3597, 3613, 3602, 3604, 3576, 3600, 3612, 3579
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 3511, 26, 144, 3515, 3528, 3559, 1458, 312–313, 3560, 323–324, 3561–3571, 3614, 3533, 3576, 3615, 3573–3575, 3616–3617, 3579
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 3215, 3218, 3216, 3219, 3618–3619, 3097–3098, 3620–3624, 3225, 3625–3628, 3222, 3111, 3629–3632, 3227–3230, 3633–3634, 3233–3235, 3635–3637, 3239–3242, 3244, 3455, 3638, 3457, 3249–3250, 3639–3644
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 2050, 1974–1997, 1999–2002, 2052–2053, 2003, 3215, 3218, 3216, 3219, 3618, 3645, 3097–3098, 3620, 3646–3648, 3622–3623, 3649, 3119, 3650, 3626–3628, 3222, 3111, 3629–3632, 3227–3230, 3651, 3634, 3233–3235, 3652, 3636, 3653, 3239–3242, 3244, 3654–3656, 3249–3250, 3639, 3657–3661
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3662, 3227–3230, 3663–3664, 3233–3235, 3665–3667, 3239–3240, 3242, 3668–3670, 3250, 3671–3674
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3675, 3227–3230, 3676–3677, 3233–3235, 3678, 3666, 3679, 3239–3240, 3242, 3668, 3680–3681, 3250, 3671, 3682–3684
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1581, 1567, 2051, 3177–3194, 3311–3312, 3197–3203, 3313–3314, 2015, 2018, 3315, 2016, 3316, 2019–2020, 322, 2021–2025, 3317–3318, 2029–2031, 2033–2034, 3319–3323, 3216, 3219, 3675, 3227–3230, 3676–3677, 3233–3235, 3678, 3666, 3679, 3239–3240, 3242, 3668, 3680–3681, 3250, 3671, 3682–3684
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3685–3687, 3106, 3619, 3097–3098, 3688, 3623, 3689, 3626–3628, 3222, 3111, 3629–3632, 3227–3230, 3633, 3690, 3233–3235, 3691–3693, 3239–3240, 3242, 3244, 3694–3695, 3250, 3639, 3696–3698
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3685, 3699, 3106, 3645, 3097–3098, 3700, 3623, 3701, 3626–3628, 3222, 3111, 3629–3632, 3227–3230, 3651, 3690, 3233–3235, 3702, 3692, 3703, 3239–3240, 3242, 3244, 3704–3705, 3250, 3639, 3706–3708
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3618–3619, 3097–3098, 3620–3624, 3225, 3625–3628, 3222, 3111, 3629–3632, 3227–3230, 3633, 3690, 3233–3235, 3691–3693, 3239–3240, 3242, 3244, 3337, 3336, 3250, 3639, 3709–3710, 3697, 3711
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1581, 1567, 2051, 3177–3205, 2015–2016, 3206, 2018–2020, 322, 2021–2025, 3207–3208, 2028–2031, 2033–2036, 3209–3210, 2037, 3216, 3219, 3618, 3645, 3097–3098, 3620, 3646–3648, 3622–3623, 3649, 3119, 3650, 3626–3628, 3222, 3111, 3629–3632, 3227–3230, 3651, 3690, 3233–3235, 3702, 3692, 3703, 3239–3240, 3242, 3244, 3712–3713, 3250, 3639, 3714–3715, 3707, 3716
* `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf` — 312–313, 1032, 1796, 2085–2086, 621–624, 698, 815, 182, 781, 3717, 2099, 2089, 3718–3719, 2090, 1760, 2091, 1762–1764, 2092–2095, 1763, 2096, 2090, 3720, 2091, 3721, 1763–1764
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf` — 312–313, 1032, 1796, 2085–2086, 621–624, 698, 815, 182, 1567, 3722, 2099, 2089, 781, 3717, 3723, 66, 2151, 3724–3726, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3727, 2090, 3720, 2091, 3721, 1763–1764
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree` — 312–313, 1032, 1796, 2085–2086, 621–624, 698, 1567, 3728, 3722, 2099, 2089, 781, 3717, 3729–3731, 3729–3732, 2145, 3733–3737, 66, 2151, 3724–3725, 3738, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3739, 2090, 3720, 2091, 3721, 1763–1764, 3740–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3746–3752, 3824, 3754–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3825–3826, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 3820, 3827, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3825–3826, 3828–3829, 3001–3004, 3830, 3828–3829, 3001–3004, 3831–3832, 273, 3833, 3732, 2145–2148, 3834
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 998, 663, 3021, 999, 3022, 318, 326, 3836
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 318, 326, 3836
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 998, 663, 3021, 999, 3022, 3836
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 3836
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 318, 326, 3836–3837
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 998, 663, 3021, 999, 3022, 318, 326, 3838
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 318, 326, 3838
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 998, 663, 3021, 999, 3022, 3838
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 3838
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 3006–3012, 318, 326, 3838, 3837
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3006–3012, 318, 326, 3838, 3142, 340–346, 3124, 348, 3143, 350, 3144–3145, 3839, 3147–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 3434, 3840–3843, 3436, 3844–3855
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 2519, 3856–3871
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 998, 663, 2998, 999, 2999, 318, 326, 3139–3142, 340–346, 3124, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 998, 663, 3021, 999, 3022, 318, 326, 3139–3142, 340–346, 3124, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 1011, 998, 663, 3020, 3139–3142, 365, 341–346, 3132, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3006–3012, 3139–3142, 365, 341–346, 3132, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3872, 3140, 3873–3874, 2987, 343–346, 2988, 2995, 348, 3875, 350, 3144, 3876–3880, 3130, 3881, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3139–3142, 2987, 343–346, 2988, 2995, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3882–3883, 3141–3142, 2987, 343–346, 2988, 2995, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3884–3885, 3141–3142, 2987, 343–346, 2988, 2995, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3882, 3886, 3141–3142, 2987, 343–346, 2988, 2995, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3884, 3887, 3141–3142, 2987, 343–346, 2988, 2995, 348, 3143, 350, 3144–3149, 3130, 3150, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 3434, 3888, 3140, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 3889, 3855, 2987, 343–346, 2988, 2995, 348, 3890, 350, 3144, 3891–3895, 3130, 3896, 356–360, 357–359, 2990, 2980–2986, 357–359, 363, 363, 2991–2992, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 318, 326, 998, 663, 2998, 999, 2999, 3139–3140, 6, 3141–3142, 340–346, 3124, 348, 3897, 350, 3898, 3144, 3899–3902, 3147, 3903–3904, 3130, 3905, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 318, 326, 998, 663, 3021, 999, 3022, 3139–3140, 6, 3141–3142, 340–346, 3124, 348, 3897, 350, 3898, 3144, 3899–3902, 3147, 3903–3904, 3130, 3905, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1011, 998, 663, 3020, 3139–3140, 6, 3141–3142, 365, 341–346, 3132, 348, 3897, 350, 3898, 3144, 3899–3902, 3147, 3903–3904, 3130, 3905, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 3006–3012, 3139–3140, 6, 3141–3142, 365, 341–346, 3132, 348, 3897, 350, 3898, 3144, 3899–3902, 3147, 3903–3904, 3130, 3905, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 318, 326, 3006–3012, 3139–3140, 3837, 6, 3141–3142, 340–346, 3124, 348, 3897, 350, 3898, 3144, 3899–3902, 3147, 3903–3904, 3130, 3905, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 2987, 343–346, 2988, 3908, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1266, 3095, 1268, 3096–3105, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 2957–2958, 2359, 314, 316, 319, 321, 330–332, 2959–2961, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 2987, 343–346, 2988, 3908, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–359, 363, 363, 2991–2992, 3000–3005, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265, 3367–3369, 3107, 3097–3098, 3121, 3100–3102, 3370–3374, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1268, 3106, 3096–3098, 3108–3115, 3407, 3101, 3408–3410, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 1265–1268, 3106, 3096–3098, 3108–3115, 3407, 3101, 3408–3410, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 2880, 3412, 1180, 1265–1266, 3413, 1268, 3106, 3096–3098, 3222, 3109–3115, 3407, 3101, 3414, 3409–3410, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3144, 3910–3912, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 998, 663, 2998, 999, 2999, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3108–3118, 3101, 3119–3120, 318, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2966, 326, 2967–2969, 335, 333, 2970–2972, 3906–3907, 6, 340–346, 3916, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1581, 1567, 3006–3012, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 2003, 2052–2053, 2006–2008, 1180, 3106, 1181–1182, 3107, 3097–3098, 3222, 3109–3115, 3122, 3117–3118, 3101, 3119–3120, 314, 316, 319, 321, 330–332, 2051, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 3906–3907, 6, 365, 341–346, 3917, 348, 3909, 350, 3898, 3910–3911, 3902, 3127, 3913–3914, 3130, 3915, 356–360, 357–358, 361–362, 360, 357–358, 363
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 318, 326, 998, 663, 2998, 999, 2999, 3918
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 318, 326, 1011, 998, 663, 3020, 3918
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 318, 326, 998, 663, 3021, 999, 3022, 3918
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 2050, 1974–1986, 3090, 1988, 3091–3093, 1992–2001, 3094, 3835, 2052–2053, 2006–2008, 6, 318, 326, 3006–3012, 3918
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 318, 326, 998, 663, 2998, 999, 2999, 3918, 3142, 340–346, 3124, 348, 3143, 350, 3144–3145, 3839, 3147–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 318, 326, 1011, 998, 663, 3020, 3918, 3142, 340–346, 3124, 348, 3143, 350, 3144–3145, 3839, 3147–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 318, 326, 998, 663, 3021, 999, 3022, 3918, 3142, 340–346, 3124, 348, 3143, 350, 3144–3145, 3839, 3147–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1581, 1567, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2910–2911, 1600–1603, 1739–1740, 2912–2914, 2015–2016, 2962, 2018, 2010, 315, 317, 322, 2963–2969, 335, 333, 2970–2972, 2993–2994, 6, 318, 326, 3006–3012, 3918, 3142, 340–346, 3124, 348, 3143, 350, 3144–3145, 3839, 3147–3149, 3130, 3150, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 2050, 1984–1986, 3919, 3434, 3920, 318, 316, 319, 321, 317, 320, 322, 2010, 324, 3921–3923, 3855, 340–346, 3924, 348, 3925, 350, 3898, 3144, 3926–3928, 3902, 3893, 3929–3930, 3130, 3931–3935, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 3434, 3920, 318, 316, 319, 321, 317, 320, 322, 2010, 324, 3921, 3936–3937, 3855, 340–346, 3924, 348, 3890, 350, 3144, 3891, 3938, 3893–3895, 3130, 3896, 3932–3935, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 3434, 3920, 3939–3940, 3436, 3844–3845, 3941–3942, 3889, 3889, 3855
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 3343, 1962, 2066–2075, 6, 348, 1189, 350, 1197, 1969
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 1581, 1567, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 1951, 1953, 2061, 1032, 2062, 1954, 1234, 1205, 1955, 593, 1956–1958, 3342, 2065, 1167, 1270, 1166, 3343, 1962, 2066–2068, 3344–3345, 6, 348, 1189, 350, 1197, 1969
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 1581, 1567, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 1951, 1953, 2061, 1032, 2062, 1954, 1234, 1205, 1955, 593, 1956–1958, 3342, 2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2068, 3344–3345, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968–1971
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 1581, 1567, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 1951, 1953, 2061, 1032, 2062, 1954, 1234, 1205, 1955, 593, 1956–1958, 3342, 2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2068, 3344–3345, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 1581, 1567, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 1951, 2061, 1032, 2062, 1953–1954, 1234, 1205, 1955, 593, 1956–1958, 2063–2065, 1167, 1270, 1166, 1235–1236, 1962, 2066–2075, 1239–1241, 6, 348, 1189, 350, 1196–1197, 1968, 2076–2077, 2048–2049
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1581, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 1212, 3375, 1214–1215, 1186–1191, 357, 1192–1194, 336, 1195, 348, 1189, 350, 1196–1199, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363, 1194, 336, 1195, 348, 1189, 350, 1196–1199, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127, 3378–3379, 3130–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1581, 1180, 1265–1268, 3106, 3096–3098, 3108–3115, 3407, 3101, 3408–3410, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1581, 2880, 3412, 1180, 1265–1266, 3413, 1268, 3106, 3096–3098, 3222, 3109–3115, 3407, 3101, 3414, 3409–3410, 1567, 318, 314, 316, 319, 321, 330–332, 324, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2015, 2018, 2061, 2016, 3014, 2010, 315, 317, 322, 2963–2966, 326, 3015–3016, 335, 333, 2970, 3017–3018, 2923–2924, 6, 340–346, 3019, 348, 3125, 350, 3144, 3126, 3377, 3127–3131, 356–360, 357–358, 361–362, 360, 357–358, 363
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 321–322, 319–320, 2331–2334, 3047–3048, 2358, 2351, 2359, 2010, 2456–2457, 331–332, 3169, 324, 3064, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2016, 2922–2924, 2929, 3050, 3170, 3050, 3943, 3172–3175, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 324, 3064, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2016, 2922–2924, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 3944, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 2016, 2922, 3945–3946, 2071–2074, 3947, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157, 3948
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 1581, 3063, 2185, 316–317, 322, 320, 2010, 324, 3064, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2016, 2922–2924, 3164–3168
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 324, 3064, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 1739–1740, 2912, 2060, 2921, 2016, 2922–2924, 2944, 2948, 3159, 2255, 3160–3162, 2812, 769, 2350, 3163, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157–3158
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 3944, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 2016, 2922, 3945–3946, 2071–2074, 3947, 2944, 2948, 3159, 2255, 3160–3162, 2812, 769, 2350, 3163, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157, 3948
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned` — 1581, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 2016, 2922, 3945–3946, 2071–2074, 3947
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 3944, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 2016, 2922, 3945–3946, 2071–2074, 3947, 2812, 769, 2813, 2350, 2821, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157, 3948
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted` — 1581, 3063, 1360, 2185, 314, 2191, 316–317, 322, 320, 2358, 2351, 2359, 2010, 2456–2457, 3944, 1475, 1582–1584, 1468, 1585–1589, 1561, 1590–1591, 2056, 1592, 2057, 1593–1594, 2058–2059, 1600–1603, 2060, 2016, 2922, 3945–3946, 2071–2074, 3947, 2944, 2948, 3159, 2255, 3160–3162, 2812, 769, 2350, 3163, 2815, 2822–2824, 2285, 2825, 2817, 2826, 2819–2820, 2827–2828, 2823–2824, 3157, 3948
* `Refine.EndToEnd.V7BindingDischarge.compiled` — 312–313, 1032, 1796, 2085–2086, 621–624, 617, 698, 626–627, 1567, 3722, 2099, 2089, 3949–3951, 3717, 3952, 631, 631, 66, 2151, 3724–3725, 3953, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3954, 2090, 3720, 2091, 3721, 1763–1764, 3729, 3955–3956, 3735–3737, 66, 2151, 3724–3725, 3738, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3739, 2090, 3720, 2091, 3721, 1763–1764, 3746–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3746–3752, 3824, 3754–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3825–3826, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 3820, 3827, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3825–3826, 3828–3829, 3001–3004, 3957, 3828–3829, 3001–3004, 3958
* `Refine.EndToEnd.V7BindingDischarge.single_digest` — 621–622, 698, 815, 182, 3959–3960
* `Refine.EndToEnd.V7BindingDischarge.single_two_run` — 312–313, 1032, 1796, 2085–2086, 621–624, 617, 698, 626–627, 1567, 3722, 2099, 2089, 3949–3951, 3717, 3952, 815, 182, 3959, 3746–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3746–3752, 3824, 3754–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3825–3826, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 3820, 3827, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3825–3826, 3828–3829, 3001–3004, 3961, 3828–3829, 3001–3004, 3962
* `Refine.EndToEnd.V7CheckedCoverage.checked_aggregate` — 312–313, 1032, 1796, 2085–2086, 621–624, 602, 760, 759, 761, 3963, 377–381, 1567, 3728, 3722, 2099, 2089, 3964–3965, 373, 384–398, 3966, 26, 400–401, 3967–3969, 407, 3970–3971
* `Refine.EndToEnd.V7CheckedCoverage.missing_occurrence` — 312–313, 1032, 1796, 2085–2086, 621–624, 602, 760, 759, 761, 1567, 3728, 3722, 2099, 2089, 762, 3972–3974, 763, 769–771, 3975–3976
* `Refine.EndToEnd.V7CheckedDirect.checked_direct` — 312–313, 1032, 1796, 2085–2086, 3977, 1567, 3722, 3978, 2089, 602–604, 377–381, 975, 3979, 601, 3980–3982, 608–609, 980–981, 398, 982, 26–27, 217, 3983
* `Refine.EndToEnd.V7CheckedDirect.key_bounds` — 838, 3984, 953, 950
* `Refine.EndToEnd.V7DirectCompiled.compiled_direct` — 312–313, 1032, 1796, 2085–2086, 3977, 1567, 3722, 3978, 2089, 602–604, 377–381, 975, 1–3, 599, 3985, 19, 3986, 21, 601, 605–609, 980–981, 398, 982, 26–27, 217, 3987
* `Refine.EndToEnd.V7DirectCompiled.of_opening` — 312–313, 1032, 1796, 2085–2086, 3977, 1567, 3722, 3978, 2089, 815, 182, 3988–3989, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3727
* `Refine.EndToEnd.V7ExtractedTree.compiled_aggregate` — 312–313, 1032, 1796, 2085–2086, 621–624, 602–604, 377–381, 786, 798, 1567, 3728, 3722, 2099, 2089, 3964–3965, 373, 384–398, 3966, 26, 400–401, 3990, 804–805, 3991, 792, 3992, 3969, 3993, 407, 3994–3998
* `Refine.EndToEnd.V7ExtractedTree.covered_accepted` — 312–313, 1032, 1796, 2085–2086, 621–624, 3999, 3973, 4000
* `Refine.EndToEnd.V7ExtractedTree.of_receipts` — 312–313, 1032, 1796, 2085–2086, 621–624, 1567, 3728, 3722, 2099, 2089, 3973, 698, 4001, 781, 3717, 3729–3731, 3729–3732, 2145, 3733–3737, 66, 2151, 3724–3725, 3738, 2138–2139, 2138, 2140, 2138, 2141, 2138, 2142, 2138, 2143, 3000–3004, 3739, 2090, 3720, 2091, 3721, 1763–1764, 3740–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3746–3752, 3824, 3754–3756, 1520, 1520, 3757–3764, 3761, 3765–3779, 66, 3780–3781, 3761, 3782–3785, 3759–3761, 3765–3768, 3786–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804–3811, 3808, 3812–3814, 1506, 1540, 3815–3819, 3791–3792, 3782, 3793, 3785, 3794, 3761–3763, 3795, 1306, 3796–3797, 1506, 3798–3801, 3759–3760, 3802, 3759–3760, 3803, 1506, 1540, 3804, 3825–3826, 3812–3814, 1506, 1540, 3815–3816, 1520, 3757, 3808–3811, 3820–3821, 3808–3811, 3820, 3827, 3808–3811, 1506, 3822, 3804, 1506, 3823, 3804, 3825–3826, 3828–3829, 3001–3004, 3830, 3828–3829, 3001–3004, 3831
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 810, 4002–4004
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 4005, 4002
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 4006–4007, 1205–1206, 4008–4022, 2955
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 4023–4026, 1205, 4027, 1269, 4028–4029, 4014, 4030–4039, 2955
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 4040–4042, 3354–3355, 4043, 2133, 4044–4046, 2955
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 4023–4024, 4047–4049, 3354–3355, 4043, 2133, 4044, 4050–4051, 2955
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 4023–4024, 4047–4049, 3354–3355, 4043, 2133, 4044, 4050–4055
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 4056–4058, 4036–4037, 4043, 2133, 4044, 4059, 4046, 4022, 2955
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 4056–4058, 4036–4037, 4043, 2133, 4044, 4059, 4046, 4052, 4060–4061, 4053–4054, 4062, 4022
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 4023–4024, 4047–4048, 4063, 4036–4037, 4043, 2133, 4044, 4064, 4051, 2955
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 4023–4024, 4047–4048, 4063, 4036–4037, 4043, 2133, 4044, 4064, 4051–4054, 4065
* `Refine.StarkVerifier.FixedSource.count` — 1360, 2186, 634–635, 2199, 4066–4068
* `Refine.StarkVerifier.FixedSource.pairs` — 1360, 2186, 634–635, 2199, 4069, 2319, 4067, 4070–4071
* `Refine.StarkVerifier.FixedSource.rows` — 1360, 2186, 634–635, 2199, 2185, 2191, 2372, 4072, 2650, 4073, 2306, 4014, 4067, 4074–4079
* `Refine.StarkVerifier.FixedSource.transfer` — 1360, 2186, 634–635, 2199, 4080–4081, 4067, 4082–4083
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 2185, 2255, 2260, 2256, 3176
* `WireBridge.FixedChild.pinned_of_domain` — 2185, 2255, 2260, 2372, 2256, 3176, 4084–4085
* `WireBridge.FixedChild.pinned_of_log23` — 2185, 2255, 2260, 2256, 3176, 4086
* `WireBridge.FixedChild.reject_claim_change` — 2191, 2185, 2255, 2260, 4087–4091
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 4092–4107, 2185, 2255, 2260, 2372, 4108–4110, 4084, 4111–4116
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 4117–4118, 2185, 2255, 2260, 2372, 4119–4128, 4084, 4111, 4129–4130, 4112, 4131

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
[43] open  {m} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[44] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[45] open  {vkMeta} : Cryptix.CertiWHIR.Hop3Air.V7VkDigestMeta
[46] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[47] open  {tape} : Cryptix.CertiWHIR.Hop4Air.VmTape
[48] open  {d} : Cryptix.CertiFRI.P3.Digest64
[49] open  {out} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[50] open  p1 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv m sys vkMeta
[51] open  p2 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv m sys pre
[52] open  rows : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2ClaimsAt m pre.headers
[53] open  msgs : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt m pre.messages
[54] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape out sys.fri (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll (Cryptix.CertiWHIR.Hop3Air.v7BatchInit (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) d) (Cryptix.CertiFRI.Stark.batchFirstMessage sys pre)).inner.pending.data.toList
[55] open  {prog} : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[56] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkBlocks prog = true
[57] open  sub : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3B2SubsCode prog Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.b2
[58] open (local)  k : ℕ
[59] open (local)  hk : k < Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.mainCode.length
[60] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkCalls prog = true
[61] open  trap : Cryptix.CertiWHIR.Exec.Hop3Rom.FailTrap prog Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.addresses.failPc
[62] open (local)  hk : k < (Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubChInitFromBytes Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.initPc Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.b2).length
[63] open  {pc} : ℕ
[64] open  {code} : List Cryptix.CertiWHIR.Hop4Air.VmInstr
[65] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.check prog = true
[66] open (local)  i : ℕ
[67] open (local)  hi : i < prog.size
[68] open  {pubIo} : Cryptix.CertiWHIR.Hop4Air.PubIoMap
[69] open  {memSize} : ℕ
[70] open  {ci} : ℕ
[71] open  {count} : ℕ
[72] open  {nodeCur} : ℕ
[73] open  {ranked} : ℕ
[74] open  {romB2Start} : ℕ
[75] open  {fri} : Cryptix.CertiFRI.FriParams
[76] open  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[77] open  {claimDig} : Cryptix.CertiFRI.P3.Digest64
[78] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkEntry prog = true
[79] open  index : ci < count
[80] open  bound : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[81] open  rank : ranked ≤ ci
[82] open  fuel : ℕ
[83] open  st : Cryptix.CertiWHIR.Hop4Air.VmState
[84] open  a : st.pc = 1227
[85] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.Live s.mem romB2Start innerVk claimDig fri count ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 6) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ranked) st
[86] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo memSize tape fuel st = some true
[87] open  a : st.pc = 1160
[88] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri) st
[89] open  {sp} : ℕ
[90] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessages prog = true
[91] open  lo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[92] open  hi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[93] open  len : 72 + (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages < 2 ^ 32
[94] open  a : st.pc = 7138
[95] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.nMsgs = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat pre.messages.size) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt s.mem pre.messages ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[96] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[97] open  {c} : ℕ
[98] open  {v} : ℕ
[99] open  {seen} : List UInt8
[100] open  {xs} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[101] open  {j} : ℕ
[102] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkClaimRows prog = true
[103] open  cb : c + xs.size ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaims
[104] open  vb : v + (List.flatMap Array.toList xs.toList).length ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaimVals
[105] open  len : 72 + seen.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs < 2 ^ 32
[106] open  a : st.pc = 7017
[107] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 0) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat j) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat xs.size) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 3) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat c) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 4) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat 0) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt s.mem c v xs ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem fri seen ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[108] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[109] open  hi : sp + 9 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[110] open  a : st.pc = 7263
[111] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[112] open  {next} : Cryptix.CertiFRI.P3.V7.V7Challenger
[113] open  {x} : Cryptix.CertiFRI.P3.GoldilocksExt5
[114] open  lo : 10 ≤ sp
[115] open  hi : sp + 9 < 42
[116] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some x)
[117] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[118] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkFirst prog = true
[119] open  hi : sp + 8 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[120] open  a : st.pc = 3624
[121] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[122] open  sample : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[123] open  spLo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[124] open  spHi : sp + 6 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[125] open  a : st.pc = Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.start
[126] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[127] open  spHi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[128] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[129] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkShape prog = true
[130] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[131] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkVkAuth prog = true
[132] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[133] open  h : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord tape sys pre d m next
[134] open  {ret} : ℕ
[135] open  {w} : UInt64
[136] open  {c} : Cryptix.CertiFRI.P3.V7.V7Challenger
[137] open  hi : sp + 1 < 42
[138] open  retOrd : ret < Cryptix.CertiFRI.P3.Goldilocks.order
[139] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 24633 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.sampleBase
[140] open  draw : c.sampleU64 = (next, w)
[141] open  a : st.pc = 24648
[142] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat (sp + 1)) ∧ s.mem sp = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat ret) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.RET0 = Cryptix.CertiWHIR.Exec.Hop3Rom.u64AsWordCell w) st
[143] open  {Inv} : (ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5) → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop
[144] open  {n} : ℕ
[145] open  {value} : Option Cryptix.CertiFRI.P3.Goldilocks
[146] open  stable : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStable Inv
[147] open  word : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStep prog pubIo memSize tape Inv
[148] open  hi : sp + 8 < 42
[149] open  cap : c.squeezeCtr.toNat + n < Cryptix.CertiFRI.P3.Goldilocks.order
[150] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c = (next, value)
[151] open  a : st.pc = 24633
[152] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.stack✝ s.mem sp ∧ Inv s.mem c ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.handle✝ s.mem + 52 * n) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[153] open  {dst} : ℕ
[154] open  dest : dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.BLK_W + 1 ∨ dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CH_WORDS
[155] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 21561 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.readState
[156] open  a : st.pc = 21561
[157] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ tape.b2Table (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0).c0.toNat = d ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat dst)) st
[158] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[159] open  pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[160] open  d : Cryptix.CertiFRI.P3.Digest64
[161] open  tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[162] open  preset : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[163] open  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[164] open  {D} : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[165] open  {dag4b} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[166] open  {dag4a} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[167] open  {claim} : Cryptix.CertiFRI.P3.Digest64
[168] open  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[169] open  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[170] open  {env4b} : ByteArray
[171] open  hStatic4b : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag4b = true
[172] open  hStatic4a : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag4a = true
[173] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4ProdParams preset Cryptix.CertiWHIR.WhirMode.zk) innerVk claim hop3Vk env4b (some hop4aVk) = true
[174] open  hcfgValid : hop3Cfg.isValid = true
[175] open  hSem4b : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag4b (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs
[176] open  hSem4a : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag4a hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[177] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 2 (Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatchInitialClaimM (Cryptix.CertiWHIR.Exec.TraceExtract.macroRowToModel wit.wCur) (Cryptix.CertiWHIR.Exec.TraceExtract.shiftInToModel wit.wShift) wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel wit.gammaSh.toModel) t_i
[178] open (local)  c : Fin 20
[179] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 5 (wit.lamNum.toModel * wit.vNum.toModel + wit.lamDen.toModel * wit.vDen.toModel) t_i
[180] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig
[181] open  {p} : Cryptix.CertiWHIR.WhirParams
[182] open  {env} : ByteArray
[183] open  concrete : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle cfg p innerVk claim hop3Vk env = true
[184] open  rejected : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg p innerVk claim hop3Vk env = false
[185] open  {ctx4b} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[186] open  hctx4b : ctx4b.OK
[187] open  hmLe : ctx4b.p.logNumRows ≤ 27
[188] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx4b.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true
[189] open  hExtract4a : ∀ (hop4aEnv : ByteArray), Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true → Nonempty (Cryptix.CertiWHIR.Exec.TraceExtract.ChronWhirVerAirTrace (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) dag4a)
[190] open  {tier} : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[191] open  {preset} : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[192] open  {dag} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[193] open  {regs} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[194] open  {vk} : Cryptix.CertiFRI.P3.Digest64
[195] open  {h3} : Cryptix.CertiFRI.P3.Digest64
[196] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag = true
[197] open  hs : Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag regs
[198] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) vk claim h3 regs
[199] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift dag = true
[200] open  {ctx} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[201] open  hctx : ctx.OK
[202] open  hmLe : ctx.p.logNumRows ≤ 27
[203] open  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[204] open  hStatic : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[205] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[206] open  hSem : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[207] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[208] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[209] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) vk claim regs
[210] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[211] open  {W_aux} : Type u_1
[212] open  evalPointArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[213] open  targetsArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[214] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[215] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[216] open  hNv : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv
[217] open  hN : Q + Nv ≤ 2 ^ 128
[218] open  proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux → ByteArray
[219] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[220] open (local)  s : Cryptix.CertiFRI.Qrom.COState (Cryptix.CertiFRI.Qrom.VerState Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY W_aux Nv) Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY
[221] open (local)  a : Forge s
[222] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShB8Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[223] open (local)  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[224] open (local)  a : d.isWhir = true
[225] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[226] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[227] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[228] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[229] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[230] open  em : Cryptix.CertiWHIR.ExtraMaskOpening
[231] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[232] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25M24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[233] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[234] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25ZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[235] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[236] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[237] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JM24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[238] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JTransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[239] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4V7JZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[240] open  {RestView} : Type u_1
[241] open  [inst] : Fintype RestView
[242] open  {N_RO} : ℕ
[243] open  {Row} : Type
[244] open  {Digest} : Type
[245] open  [inst] : DecidableEq Row
[246] open  [inst] : DecidableEq Digest
[247] open  [inst] : Fintype Digest
[248] open  [inst] : Nonempty Digest
[249] open  hN : N_RO ≤ 2 ^ 128
[250] open  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[251] open  {xs} : Fin 513 → Cryptix.CertiFRI.P3.GoldilocksField
[252] open  hxs : Function.Injective xs
[253] open  hnz : ∀ (i : Fin 513), xs i ≠ 0
[254] open  {xsHalf} : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[255] open  hxsH : Function.Injective xsHalf
[256] open  hnzH : ∀ (i : Fin 256), xsHalf i ≠ 0
[257] open  hanti : ∀ (i j : Fin 256), xsHalf i ≠ -xsHalf j
[258] open  wTarget : Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[259] open  hwLo : ∀ (j : Fin (2 * 2 ^ 22)), 2 ^ 22 ≤ ↑j → wTarget j = 0
[260] open  tW : Cryptix.CertiFRI.P3.Fp5Model
[261] open  γ : Cryptix.CertiFRI.P3.Fp5Model
[262] open  htW : tW = ∑ c, γ ^ ↑c * ∑ a, wTarget ⟨↑a, ⋯⟩ * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[263] open  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[264] open  hρ : ρ ≠ 0
[265] open  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[266] open  depth : ℕ
[267] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[268] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[269] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[270] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[271] open (local)  evalPoint : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[272] open (local)  targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[273] open (local)  proof : ByteArray
[274] open (local)  a : Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true
[275] open (local)  f : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[276] open (local)  r : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[277] open (local)  z : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[278] open (local)  y : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[279] open  {xs} : Fin 505 → Cryptix.CertiFRI.P3.GoldilocksField
[280] open  hnz : ∀ (i : Fin 505), xs i ≠ 0
[281] open  {xsHalf} : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[282] open  hnzH : ∀ (i : Fin 252), xsHalf i ≠ 0
[283] open  hanti : ∀ (i j : Fin 252), xsHalf i ≠ -xsHalf j
[284] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[285] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[286] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[287] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[288] open (local)  y : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[289] open  {S} : ℕ
[290] open  hSb : S ≤ 2 ^ 11
[291] open  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[292] open  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[293] open  hnz : ∀ (i : Fin 520), xs i ≠ 0
[294] open  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[295] open  hmsb : msbCoord ≠ 0
[296] open  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[297] open  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[298] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[299] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[300] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[301] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[302] open (local)  em : Cryptix.CertiWHIR.ExtraMaskOpening
[303] open (local)  root0 : Cryptix.CertiFRI.P3.Digest64
[304] open (local)  maskTarget : Cryptix.CertiFRI.P3.GoldilocksExt5
[305] open (local)  a : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith Cryptix.CertiWHIR.blake2bWhirOracle p evalPoint targets (some em) proof = some (root0, maskTarget)
[306] open (local)  evalPoint : Fin 23 → Cryptix.CertiFRI.P3.Fp5Model
[307] open (local)  a : Cryptix.CertiWHIR.WhirZkWithWeight.SuffixKerSurj Cryptix.CertiFRI.P3.Fp5Model.embedHom hSN xs (Cryptix.CertiWHIR.WhirZkWithWeight.eqWeights evalPoint)
[308] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[309] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[310] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[311] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[312] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[313] open  {entry} : String
[314] open  {vkA} : ByteArray
[315] open  {vkV} : ByteArray
[316] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[317] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[318] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[319] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[320] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[321] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[322] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[323] open  {idx} : ℕ
[324] open  {rowCap} : ℕ
[325] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[326] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[327] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[328] open  {Qsem} : Ix.Cert.IxVMBridge.Digest16 → Ix.Cert.IxVMBridge.Digest16 → Prop
[329] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest16), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[330] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[331] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[332] open  hsA : kA.toPinnedSystem = some sysA
[333] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[334] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[335] open  hsV : kV.toPinnedSystem = some sysV
[336] open (local)  claimsBytes : ByteArray
[337] open (local)  proofBytes : ByteArray
[338] open (local)  maxLogDeg? : Option ℕ
[339] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[340] open (local)  preparedA : Aiur.Modules.Prepared progA
[341] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[342] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[343] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[344] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[345] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[346] open (local)  κ : ℕ → ℕ → ℝ
[347] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[348] open (local)  A : Type
[349] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[350] open (local)  Q : ℕ
[351] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[352] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[353] open (local)  a : Class A adv root
[354] open (local)  W : Bool → ℕ
[355] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[356] open (local)  d : ℕ
[357] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[358] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[359] open (local)  a : Valid l n
[360] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[361] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[362] open (local)  a : R.Good l n
[363] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[364] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[365] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[366] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[367] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[368] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[369] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[370] open  h : Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true
[371] open  {Msg} : Type u_1
[372] open  {Chal} : ℕ → Type u_2
[373] open  [inst] : (i : ℕ) → Fintype (Chal i)
[374] open  {X} : Type u_3
[375] open  {W} : Type u_4
[376] open  {Y} : Type u_5
[377] open  [inst] : Fintype X
[378] open  [inst] : DecidableEq X
[379] open  [inst] : Fintype W
[380] open  [inst] : Fintype Y
[381] open  [inst] : Nonempty Y
[382] open  {Node} : Type
[383] open  {Witness} : Type
[384] open  {r} : ℕ
[385] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[386] open  {ε} : ℕ → ℝ
[387] open  {ε_rbr} : ℝ
[388] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[389] open  hε : ∀ i < r, ε i ≤ ε_rbr
[390] open  hε0 : 0 ≤ ε_rbr
[391] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[392] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[393] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[394] open  extractChal : (i : ℕ) → Y → Chal i
[395] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[396] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[397] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[398] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[399] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[400] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[401] open  hN : Q + bq.total ≤ 2 ^ 128
[402] open  extractNode : (X → Option Y) → Node → Option Witness
[403] open  childrenOf : (X → Option Y) → Node → List Node
[404] open  queriesOf : Node → List (X × Y)
[405] open  ValidW : Witness → Prop
[406] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[407] open  d : ℕ
[408] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[409] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[410] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[411] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ¬ValidW w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬doomed i t
[412] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[413] open  {expectedInnerVkDigest64} : ByteArray
[414] open  {claimsBytes} : ByteArray
[415] open  {envelope} : ByteArray
[416] open  {hdr} : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[417] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = Except.ok hdr
[418] open  hzkF : hdr.zk = false
[419] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[420] open (local)  hi : i < cfg.phaseTable.size
[421] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[422] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[423] open (local)  D : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[424] open (local)  res : Ix.Cert.Whir.BoundVerifier.VerifiedWhirV2Envelope
[425] open (local)  a : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With (Ix.Cert.Whir.BoundVerifierSound.qromWhirVerHop4Backend D) expectedInnerVkDigest64 claimsBytes envelope = Except.ok res
[426] open (local)  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[427] open (local)  hop3Cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[428] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag
[429] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag 16 349
[430] open (local)  a : cfg.dagLen = dag.size
[431] open (local)  a : cfg.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag
[432] open (local)  hi : i < dag.size
[433] open (local)  a : hop3Cfg.isValid = true
[434] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs
[435] open (local)  a : i < 8
[436] open (local)  j : ℕ
[437] open (local)  a : j < 7
[438] open (local)  viaBridge : Bool
[439] open (local)  t : Ix.Cert.Whir.Hop3Tier
[440] open (local)  p : Ix.Cert.Whir.Hop4Preset
[441] open (local)  hi : i < c.phaseTable.size
[442] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[443] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[444] open  hzkT : hdr.zk = true
[445] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[446] open (local)  a : hdr.viaM24Bridge = false
[447] open (local)  a : hdr.viaM24Bridge = true
[448] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs
[449] open (local)  hi : i < cfg4a.phaseTable.size
[450] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[451] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[452] open (local)  D4a : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[453] open (local)  dag4a : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[454] open (local)  hop4aEnv : ByteArray
[455] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag4a
[456] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag4a 16 349
[457] open (local)  a : cfg4a.dagLen = dag4a.size
[458] open (local)  a : cfg4a.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag4a
[459] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D4a) cfg4a p4a vkC clC h3C hop4aEnv = true
[460] open (local)  hi : i < dag4a.size
[461] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs
[462] open (local)  {W_aux4a} : Type
[463] open (local)  [inst] : Fintype W_aux4a
[464] open (local)  eval4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[465] open (local)  targets4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[466] open (local)  {advU4a} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[467] open (local)  _hAdvU4a : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU4a k)
[468] open (local)  {ψ04a} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[469] open (local)  _hψ04a : Cryptix.CertiFRI.Qrom.IsUnitState ψ04a
[470] open (local)  {Q4a} : ℕ
[471] open (local)  {Nv4a} : ℕ
[472] open (local)  _hNv4a : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv4a
[473] open (local)  _hN4a : Q4a + Nv4a ≤ 2 ^ 128
[474] open (local)  proofOf4a : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a → ByteArray
[475] open (local)  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Aggr.RelativizedQrom.hop4aM24QromCtxForPreset hdr.preset eval4a targets4a) fun s => proofOf4a (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[476] open (local)  {RestView} : Type
[477] open (local)  [inst] : Fintype RestView
[478] open (local)  {S} : ℕ
[479] open (local)  {N_RO} : ℕ
[480] open (local)  {Row} : Type
[481] open (local)  {Digest} : Type
[482] open (local)  [inst] : DecidableEq Row
[483] open (local)  [inst] : DecidableEq Digest
[484] open (local)  [inst] : Fintype Digest
[485] open (local)  [inst] : Nonempty Digest
[486] open (local)  hSb : S ≤ 2 ^ 11
[487] open (local)  _hN_RO : N_RO ≤ 2 ^ 128
[488] open (local)  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[489] open (local)  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[490] open (local)  _hxs : Function.Injective xs
[491] open (local)  _hnz : ∀ (i : Fin 520), xs i ≠ 0
[492] open (local)  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[493] open (local)  _hmsb : msbCoord ≠ 0
[494] open (local)  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[495] open (local)  γ : Cryptix.CertiFRI.P3.Fp5Model
[496] open (local)  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[497] open (local)  _hρ : ρ ≠ 0
[498] open (local)  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[499] open (local)  depth : ℕ
[500] open (local)  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[501] open (local)  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[502] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[503] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[504] open (local)  wEval : Fin (2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model
[505] open (local)  targets : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model
[506] open (local)  _htargets : ∀ (c : Fin 20), targets c = ∑ a, wEval a * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[507] open (local)  d1 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[508] open (local)  d2 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[509] open (local)  a : d1.isV7 = true
[510] open (local)  a : d2.isV7Zk = true
[511] open (local)  {nRo} : ℕ
[512] open (local)  {unopened} : ℕ
[513] open (local)  a : nRo ≤ 2 ^ 128
[514] open (local)  a : unopened ≤ 2 ^ 64
[515] open (local)  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[516] open (local)  {L_total} : ℕ
[517] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[518] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[519] open (local)  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[520] open (local)  _hch : ch.Ok
[521] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[522] open (local)  opened : Finset (Fin L_total)
[523] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[524] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[525] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[526] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[527] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[528] open (local)  logTraceHeight : ℕ
[529] open (local)  _hlogN : 13 ≤ logTraceHeight
[530] open (local)  arities : List ℕ
[531] open (local)  numMainCols : ℕ
[532] open (local)  numLogupCols : ℕ
[533] open (local)  numCircuits : ℕ
[534] open (local)  halfQuotientSlices : ℕ
[535] open (local)  randomizerWidth : ℕ
[536] open (local)  hq1 : 1 ≤ halfQuotientSlices
[537] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[538] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[539] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[540] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[541] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[542] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[543] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[544] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[545] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[546] open (local)  a : N_RO ≤ 2 ^ 128
[547] open (local)  a : L_total ≤ 2 ^ 29
[548] open (local)  _hlogN : 12 ≤ logTraceHeight
[549] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[550] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[551] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[552] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[553] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[554] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[555] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[556] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[557] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[558] open (local)  _hN : N_RO ≤ 2 ^ 128
[559] open (local)  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[560] open (local)  {xs} : Fin 504 → Cryptix.CertiFRI.P3.GoldilocksField
[561] open (local)  _hnz : ∀ (i : Fin 504), xs i ≠ 0
[562] open (local)  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[563] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[564] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[565] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[566] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[567] open (local)  evalPoint : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[568] open (local)  wEval : Fin (2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[569] open (local)  {xs} : Fin 512 → Cryptix.CertiFRI.P3.GoldilocksField
[570] open (local)  _hnz : ∀ (i : Fin 512), xs i ≠ 0
[571] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[572] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[573] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[574] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[575] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[576] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[577] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[578] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[579] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[580] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[581] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[582] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[583] open  {Msg} : Type
[584] open  {Chal} : ℕ → Type
[585] open  {X} : Type
[586] open  {W} : Type
[587] open  {Y} : Type
[588] open  hExtract : ∀ (i : ℕ) (P : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE P e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => P (extractChal i y)) e
[589] open  {VU} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[590] open  hVU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)
[591] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU
[592] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true
[593] open  {vkBytes} : ByteArray
[594] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = Except.ok ()
[595] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7Key
[596] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes = some k
[597] open  {pb} : Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof
[598] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb
[599] open  V : Cryptix.CertiFRI.Exec.Stark.Variant Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64
[600] open  hslots : k.sys.fri.numQueries + 1 ≤ slots
[601] open  r : ℕ
[602] open  {X} : Type u_1
[603] open  {W} : Type u_2
[604] open  {Y} : Type u_3
[605] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[606] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width
[607] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[608] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[609] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[610] open  {V_u} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[611] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V_u x u)
[612] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[613] open  Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[614] open  [inst] : DecidablePred Forge
[615] open  hForge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Forge s → Cryptix.CertiFRI.Qrom.DbHasFlip r (Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨ Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2
[616] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = Except.ok ()
[617] open  {a} : Ix.Cert.Aggr.V7Child.BindingDischarge.Subject
[618] open  {before} : ByteArray
[619] open  {after} : ByteArray
[620] open  matchOk : Ix.Cert.Aggr.V7Child.BindingDischarge.matchesStatements a before after = true
[621] open  {s} : Ix.Cert.Aggr.V7Child.Checked
[622] open  {k} : Ix.Cert.Aggr.V7Child.WrapKeys
[623] open  {zk} : Bool
[624] open  {zkKey} : ByteArray
[625] open  {left} : Ix.Cert.Aggr.V7Child.ReceiptTree
[626] open  {rhs} : ByteArray
[627] open  {r} : Ix.Cert.Aggr.V7Child.EntryReceipt
[628] open  source : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[629] open  entry : r.observed s k
[630] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a left rhs r = true
[631] open (local)  i : Fin 16
[632] open  ok : a.wellFormed = true
[633] open (local)  assumed : Bool
[634] open  {h} : Aiur.Heap MultiStark.F
[635] open  {h'} : Aiur.Heap MultiStark.F
[636] open  {spec} : Ix.Cert.Aggr.V7Child.Val
[637] open  {binding} : Ix.Cert.Aggr.V7Child.Val
[638] open  {ax} : Ix.Cert.Aggr.V7Child.Val
[639] open  {validator} : Ix.Cert.Aggr.V7Child.Val
[640] open  {cls} : Ix.Cert.Aggr.V7Child.Val
[641] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.classOf s (Aiur.Value.tuple [spec, binding, ax, validator]) cls h h'
[642] open  {bytes} : Ix.Cert.Aggr.V7Child.Val
[643] open  {root} : Ix.Cert.Aggr.V7Child.Val
[644] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog s bytes root h h'
[645] open  {axioms} : Ix.Cert.Aggr.V7Child.Val
[646] open  {asm} : Ix.Cert.Aggr.V7Child.Val
[647] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[648] open  {digest} : Ix.Cert.Aggr.V7Child.Val
[649] open  {leaves} : Ix.Cert.Aggr.V7Child.Val
[650] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[651] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.part s digest leaves h h'
[652] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.preimage s digest bytes h h'
[653] open  {os} : Ix.Cert.Aggr.V7Child.Val
[654] open  {ob} : Ix.Cert.Aggr.V7Child.Val
[655] open  {ox} : Ix.Cert.Aggr.V7Child.Val
[656] open  {ov} : Ix.Cert.Aggr.V7Child.Val
[657] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase s (Aiur.Value.tuple [spec, binding, ax, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[658] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.tree s root leaves h h'
[659] open  {l} : Ix.Cert.Aggr.V7Child.PairChild
[660] open  {b} : Ix.Cert.Aggr.V7Child.PairChild
[661] open  {bind} : Ix.Cert.Aggr.ClaimsBindingV7
[662] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[663] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[664] open  {Valid} : Address → (Address → Prop) → Address → Prop
[665] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b true
[666] open  a : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[667] open  d : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[668] open  ha : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) a.statement
[669] open  hd : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) d.statement
[670] open  ta : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim a.statement
[671] open  td : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim d.statement
[672] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.catalogStmt fun m => a.members m ∨ d.members m)
[673] open  rule : Ix.Cert.Aggr.V7Child.CatalogDerivation.LeafStep sem Valid
[674] open (local)  role : Address
[675] open (local)  S : Address → Prop
[676] open (local)  Ax : Address → Prop
[677] open (local)  a : a.members (role, S, Ax) ∨ d.members (role, S, Ax)
[678] open (local)  x : Address
[679] open (local)  a : S x
[680] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b false
[681] open  {modeL} : Aggr.ValidatorMode Address
[682] open  {modeR} : Aggr.ValidatorMode Address
[683] open  {klass} : Address
[684] open  {SL} : Address → Prop
[685] open  {SR} : Address → Prop
[686] open  {AxL} : Address → Prop
[687] open  {AxR} : Address → Prop
[688] open  dl : modeL.isBindingDischarged = true
[689] open  dr : modeR.isBindingDischarged = true
[690] open  cl : modeL = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeL.bindingOf klass
[691] open  cr : modeR = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeR.bindingOf klass
[692] open  hl : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[693] open  hr : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[694] open  tl : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[695] open  tr : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[696] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.literalClass klass) (fun x => SL x ∨ SR x) (fun x => False) (fun x => AxL x ∨ AxR x) (fun x => False) fun x => False)
[697] open (local)  a : SL x ∨ SR x
[698] open  {t} : Ix.Cert.Aggr.V7Child.ReceiptTree
[699] open  checked : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[700] open  {S} : Address → Prop
[701] open  {Ax} : Address → Prop
[702] open  left : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[703] open  right : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k (Ix.Cert.Aggr.V7Child.PairChild.leaf a.role rhs)) (Aggr.AggrNodeStmt.bindingStmt a.binding)
[704] open  child : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[705] open  valid : sem.BindingValid a.binding
[706] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.validated a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[707] open  {catalog} : Bool
[708] open  h : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b catalog
[709] open  dispatch : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[710] open  body : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[711] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k r.calls = true
[712] open  rows : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls l.envelope b.envelope = true
[713] open  left : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k l
[714] open  right : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k b
[715] open  terminal : Ix.Cert.Aggr.V7Child.CatalogReceipt.rootOk k zkKey zk r
[716] open  ok : Ix.Cert.Aggr.V7Child.DischargeChecks.context s (Aiur.Value.tuple [spec, binding, axioms, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[717] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding s bytes spec binding h h'
[718] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[719] open  loaded : Ix.Cert.Aggr.V7Child.DischargeChecks.preimage s digest bytes h h'
[720] open  {vm} : Ix.Cert.Aggr.V7Child.Val
[721] open  {self} : Ix.Cert.Aggr.V7Child.Val
[722] open  {r} : Ix.Cert.Aggr.V7Child.Val
[723] open  {cs} : Ix.Cert.Aggr.V7Child.Calls
[724] open  {out} : Ix.Cert.IxVMBridge.Digest16
[725] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Links.program = true
[726] open  one : Ix.Cert.Aggr.V7Child.linkOne s.src = true
[727] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_dynamic_link" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[728] open  {calls} : Ix.Cert.Aggr.V7Child.Calls
[729] open  helpers : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[730] open  left : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k l) (Ix.Cert.Aggr.V7Child.PairChild.wire k l) l.envelope = Except.ok ()
[731] open  right : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[732] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls l.envelope b.envelope = true
[733] open  sub : List.Sublist cs calls
[734] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_eval" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[735] open  {p} : Ix.Cert.Aggr.V7Child.EntryReceipt
[736] open  dispatchOk : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[737] open  entry : p.observed s k
[738] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dynamicLink
[739] open  terminal : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) p.statement) p.envelope = Except.ok ()
[740] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dischargeEval
[741] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies p.calls l.envelope b.envelope = true
[742] open  {kind} : MultiStark.F
[743] open  {child} : ByteArray
[744] open  {statement} : ByteArray
[745] open  run : Ix.Cert.Aggr.V7Child.ObservedEntry s k kind child statement
[746] open  {c} : Ix.Cert.Aggr.V7Child.PairChild
[747] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[748] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Ranges.program = true
[749] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_join" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[750] open  variant : Ix.Cert.Aggr.V7Child.RangeChecks.Variant s
[751] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_leaf" [vm, self, IxVM.Refinement.digestValue out] h r h' cs
[752] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_output_range_v7" [IxVM.Refinement.digestValue out] h r h' cs
[753] open  checked : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[754] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_root" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[755] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeJoin
[756] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeLeaf
[757] open  valid : Ix.Cert.Aggr.V7Child.canonicalDecoders p.calls = true
[758] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeRoot
[759] open  {A} : Type
[760] open  {Y} : Type u_2
[761] open  [inst] : DecidableEq Y
[762] open  {p} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[763] open  {db} : X → Option Y
[764] open  {n} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A
[765] open  {w} : Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[766] open  read : p.read db n = some w
[767] open  {vm} : ByteArray → Prop
[768] open  {budget} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[769] open  {d} : ℕ
[770] open  {qs} : List (X × Y)
[771] open  {credit} : ℕ
[772] open  passed : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries budget db n d = some (qs, credit)
[773] open  valid : ∀ (m : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children n m → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm m.mode (p.layer m)
[774] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree (Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer)
[775] open  full : Ix.Cert.Aggr.V7Child.ReceiptTree.Full p.children n d
[776] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen p.read p.next db n d = some rose
[777] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Valid s k zkKey vm) rose
[778] open  {run} : ByteArray → Prop
[779] open  {x} : Ix.Cert.Aggr.V7Child.ReceiptTree
[780] open  source : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[781] open  ok : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey zk t = true
[782] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k run t
[783] open  {p} : List ℕ
[784] open  found : t.atPath p = some x
[785] open  t : Ix.Cert.Aggr.V7Child.ReceiptTree
[786] open  {N} : Type
[787] open  {read} : (X → Option Y) → N → Option W
[788] open  {next} : (X → Option Y) → N → List N
[789] open  {valid} : W → Prop
[790] open  {n} : N
[791] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree W
[792] open  key : N → Bool × Ix.Cert.Aggr.V7Child.PairChild
[793] open  project : W → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[794] open  localOk : ∀ (i : N) (w : W), read db i = some w → valid w → (project w).output = (key i).2 ∧ List.map key (next db i) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm (key i).1 (project w)
[795] open  depth : Ix.Cert.Aggr.V7Child.ReceiptTree.Full (next db) n d
[796] open  extracted : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[797] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid valid rose
[798] open  {T} : Type
[799] open  {read} : (X → Option Y) → N → Option T
[800] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree T
[801] open  {valid} : T → Prop
[802] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[803] open  localOk : ∀ (m : N), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached (next db) n m → ∀ (w : T), read db m = some w → valid w
[804] open  next : (X → Option Y) → N → List N
[805] open  queries : N → List (X × Y)
[806] open  budget : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[807] open  db : X → Option Y
[808] open  n : N
[809] open  {mode} : Bool
[810] open  {key} : ByteArray
[811] open  {wire} : ByteArray
[812] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[813] open  {leafEnv} : ByteArray
[814] open  {rootEnv} : ByteArray
[815] open  {claim} : Ix.Claim
[816] open  path : Ix.Cert.Aggr.V7Child.WrapTrace s k leafEnv n statement
[817] open  leafOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false k.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim) leafEnv = Except.ok ()
[818] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[819] open  {k} : Ix.Cert.Aggr.V7Child.Val
[820] open  {vmVk} : Ix.Cert.Aggr.V7Child.Val
[821] open  {selfVk} : Ix.Cert.Aggr.V7Child.Val
[822] open  {slot} : MultiStark.F
[823] open  {vi} : ℕ
[824] open  {ai} : ℕ
[825] open  {allowed} : Ix.Cert.IxVMBridge.Digest16
[826] open  canon : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[827] open  sub : ∀ c ∈ cs, c ∈ calls
[828] open  child : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k, Aiur.Value.field slot, vmVk, selfVk, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h r h' cs
[829] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[830] open  entry : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) MultiStark.aggregateV7Entry [IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 statement))] [] (Aiur.Value.tuple []) h calls
[831] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k calls = true
[832] open  {left} : Ix.Cert.Aggr.V7Child.PairChild
[833] open  {right} : Ix.Cert.Aggr.V7Child.PairChild
[834] open  leftOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left) (Ix.Cert.Aggr.V7Child.PairChild.wire k left) left.envelope = Except.ok ()
[835] open  rightOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right) (Ix.Cert.Aggr.V7Child.PairChild.wire k right) right.envelope = Except.ok ()
[836] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left.envelope right.envelope = true
[837] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.catalogName catalog) [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[838] open  {vk} : ByteArray
[839] open  {key} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[840] open  ok : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some key
[841] open  {xs} : List MultiStark.F
[842] open  {v} : Ix.Cert.Aggr.V7Child.Val
[843] open  ok : Ix.Cert.Aggr.V7Child.decoderWords h v = some xs
[844] open  identity : Ix.Cert.Aggr.V7Child.dischargeIdentity k calls = true
[845] open  {kind} : Aggr.ChildKind
[846] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Discharge.program = true
[847] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_binding" [Ix.Cert.Aggr.V7Child.natV kind.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[848] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk wire env = Except.ok ()
[849] open  {vmAddr} : Ix.Cert.Aggr.V7Child.Val
[850] open  {selfAddr} : Ix.Cert.Aggr.V7Child.Val
[851] open  {vmKey} : ByteArray
[852] open  {selfKey} : ByteArray
[853] open  {childEnv} : ByteArray
[854] open  {vmIdx} : ℕ
[855] open  {aggrIdx} : ℕ
[856] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = Except.ok ()
[857] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = Except.ok ()
[858] open  wire : Ix.Cert.Aggr.V7Child.carriesBody cs childEnv = true
[859] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[860] open  {ctx} : Ix.Cert.Aggr.V7Child.Checked
[861] open  ok : Ix.Cert.Aggr.V7Child.linkOne ctx.src = true
[862] open  {left'} : Ix.Cert.Aggr.V7Child.PairChild
[863] open  {right'} : Ix.Cert.Aggr.V7Child.PairChild
[864] open  leftOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left') (Ix.Cert.Aggr.V7Child.PairChild.wire k left') left'.envelope = Except.ok ()
[865] open  rightOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right') (Ix.Cert.Aggr.V7Child.PairChild.wire k right') right'.envelope = Except.ok ()
[866] open  wire' : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left'.envelope right'.envelope = true
[867] open  identity : Ix.Cert.Aggr.V7Child.pairIdentity k calls = true
[868] open  {lk} : Aggr.ChildKind
[869] open  {rk} : Aggr.ChildKind
[870] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Pair.program = true
[871] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName mode) [Ix.Cert.Aggr.V7Child.natV lk.code, Ix.Cert.Aggr.V7Child.natV rk.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[872] open  {leftKind} : MultiStark.F
[873] open  {rightKind} : MultiStark.F
[874] open  {m} : Aiur.Heap MultiStark.F
[875] open  {d} : Ix.Cert.Aggr.V7Child.Val
[876] open  {e} : Ix.Cert.Aggr.V7Child.Val
[877] open  {left} : List MultiStark.F
[878] open  {right} : List MultiStark.F
[879] open  {cs₀} : Ix.Cert.Aggr.V7Child.Calls
[880] open  {cs₁} : Ix.Cert.Aggr.V7Child.Calls
[881] open  rows : Ix.Cert.Aggr.V7Child.pairRows calls = some (left, right)
[882] open  sub : List.Sublist (cs₀ ++ cs₁) calls
[883] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field leftKind, Aiur.Value.field 0, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h d m cs₀
[884] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field rightKind, Aiur.Value.field 1, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] m e h' cs₁
[885] open  {structural} : Bool
[886] open  {lk} : MultiStark.F
[887] open  {rk} : MultiStark.F
[888] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName structural) [Aiur.Value.field lk, Aiur.Value.field rk, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[889] open  {a} : Ix.Cert.Aggr.V7Child.PairChild
[890] open  {d} : Ix.Cert.Aggr.V7Child.PairChild
[891] open  {a'} : Ix.Cert.Aggr.V7Child.PairChild
[892] open  {b'} : Ix.Cert.Aggr.V7Child.PairChild
[893] open  {c'} : Ix.Cert.Aggr.V7Child.PairChild
[894] open  {d'} : Ix.Cert.Aggr.V7Child.PairChild
[895] open  okA : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a) (Ix.Cert.Aggr.V7Child.PairChild.wire k a) a.envelope = Except.ok ()
[896] open  okB : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[897] open  okC : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[898] open  okD : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d) (Ix.Cert.Aggr.V7Child.PairChild.wire k d) d.envelope = Except.ok ()
[899] open  wire : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true
[900] open  okA' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a') (Ix.Cert.Aggr.V7Child.PairChild.wire k a') a'.envelope = Except.ok ()
[901] open  okB' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b') (Ix.Cert.Aggr.V7Child.PairChild.wire k b') b'.envelope = Except.ok ()
[902] open  okC' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c') (Ix.Cert.Aggr.V7Child.PairChild.wire k c') c'.envelope = Except.ok ()
[903] open  okD' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d') (Ix.Cert.Aggr.V7Child.PairChild.wire k d') d'.envelope = Except.ok ()
[904] open  wire' : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a'.envelope b'.envelope c'.envelope d'.envelope = true
[905] open  identity : Ix.Cert.Aggr.V7Child.quadIdentity k calls = true
[906] open  {cs₂} : Ix.Cert.Aggr.V7Child.Calls
[907] open  {cs₃} : Ix.Cert.Aggr.V7Child.Calls
[908] open  {h₀} : Aiur.Heap MultiStark.F
[909] open  {h₁} : Aiur.Heap MultiStark.F
[910] open  {h₂} : Aiur.Heap MultiStark.F
[911] open  {h₃} : Aiur.Heap MultiStark.F
[912] open  {h₄} : Aiur.Heap MultiStark.F
[913] open  {k₀} : Ix.Cert.Aggr.V7Child.Val
[914] open  {k₁} : Ix.Cert.Aggr.V7Child.Val
[915] open  {k₂} : Ix.Cert.Aggr.V7Child.Val
[916] open  {k₃} : Ix.Cert.Aggr.V7Child.Val
[917] open  {d₀} : Ix.Cert.Aggr.V7Child.Val
[918] open  {d₁} : Ix.Cert.Aggr.V7Child.Val
[919] open  {d₂} : Ix.Cert.Aggr.V7Child.Val
[920] open  {d₃} : Ix.Cert.Aggr.V7Child.Val
[921] open  sub : List.Sublist (cs₀ ++ (cs₁ ++ (cs₂ ++ cs₃))) calls
[922] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₀, Aiur.Value.field 0, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₀ d₀ h₁ cs₀
[923] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₁, Aiur.Value.field 1, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₁ d₁ h₂ cs₁
[924] open  child₂ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₂, Aiur.Value.field 2, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₂ d₂ h₃ cs₂
[925] open  child₃ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₃, Aiur.Value.field 3, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₃ d₃ h₄ cs₃
[926] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Quad.program = true
[927] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.quadName structural) [vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[928] open  {childAllowed} : ByteArray
[929] open  {childStatement} : ByteArray
[930] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false selfKey (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement) childEnv = Except.ok ()
[931] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[932] open  identity : Ix.Cert.Aggr.V7Child.remainingIdentity k statement calls = true
[933] open  {tag} : Ix.Cert.Aggr.V7Child.RemainingShape
[934] open  selected : Ix.Cert.Aggr.V7Child.remainingSelection k statement calls = some tag
[935] open  {zk'} : Bool
[936] open  {key'} : ByteArray
[937] open  {allowed'} : ByteArray
[938] open  {statement'} : ByteArray
[939] open  {idx'} : Ix.Cert.Aggr.V7Child.EntryIndex
[940] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[941] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk' key' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed' (↑idx') statement') rootEnv = Except.ok ()
[942] open  dispatchChecked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[943] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls left.envelope right.envelope = true
[944] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) r.envelope = Except.ok ()
[945] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) env = Except.ok ()
[946] open  controller : List.any calls (Ix.Cert.Aggr.V7Child.matchesQuad k structural statement) = true
[947] open  identity : Ix.Cert.Aggr.V7Child.wrapIdentity k kind statement calls = true
[948] open  wire : Ix.Cert.Aggr.V7Child.carriesBody calls child = true
[949] open  {k} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[950] open  key : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[951] open  check : Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheckAuto Ix.Cli.BatchVerifier.ixvmClaimLength vk = true
[952] open  agree : Ix.Cert.Aggr.V7DirectKey.checkAgreement vk = true
[953] open  k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[954] open  a : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[955] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) env = Except.ok ()
[956] open (local)  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[957] open (local)  hi : i < pb.batch.proofs.size
[958] open  n : ℕ
[959] open  {p} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[960] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) p
[961] open  {pb} : Ix.Cert.Aggr.V7DirectReceipt.Batch
[962] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble
[963] open  count : pb.batch.proofs.size = pb.batch.preamble.headers.size
[964] open  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[965] open  i : ℕ
[966] open  hi : i < pb.batch.proofs.size
[967] open  {row} : Array Cryptix.CertiFRI.P3.Goldilocks
[968] open  capacity : 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[969] open  fold : Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row]
[970] open  size : row.size = 18
[971] open  pre : Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true
[972] open  bounds : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble
[973] open  vk : ByteArray
[974] open  idx : ℕ
[975] open  out : X × W → Ix.Claim × ByteArray
[976] open  Run : Ix.Claim → ByteArray → Prop
[977] open  [inst] : DecidablePred (Ix.Cert.Aggr.V7DirectReceipt.Forged vk idx out Run)
[978] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[979] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → k.sys.fri.numQueries + 1 ≤ slots
[980] open  {U} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[981] open  hU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (U x u)
[982] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle U
[983] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = Except.ok () → ¬Run (out s.1).1 (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp idx (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[984] open  {ChildVerify} : ByteArray → ByteArray → Prop
[985] open  hLeafStep : ∀ (b : Address) (Ax : Address → Prop) (leaf : Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf Address), (∀ (x : Address), leaf.S x → sem.Checked b Ax (fun x => False) (fun x => False) x) → (∀ (x y : Address), leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) → (∀ (a : Address), leaf.A a → Valid b Ax a) → ∀ (s : Address), leaf.S s → Valid b Ax s
[986] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[987] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[988] open (local)  b : Address
[989] open (local)  a : members (b, S, Ax)
[990] open  {mode} : Aggr.ValidatorMode Address
[991] open  hDis : mode.isBindingDischarged = true
[992] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[993] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[994] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt
[995] open (local)  a : Ix.Cert.Aggr.stmtIsUnlinkedV7 rootStmt
[996] open (local)  vp : Ix.Cert.Aggr.VerifiedChildProofV7 ChildVerify
[997] open (local)  a : vp ∈ t.childProofs
[998] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[999] open  hWf : WellFounded fun y x => sem.Dep x y
[1000] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[1001] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1002] open  b : Address
[1003] open  S : Address → Prop
[1004] open  Ax : Address → Prop
[1005] open  a : members (b, S, Ax)
[1006] open  x : Address
[1007] open  a : S x
[1008] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1009] open  {α} : Type
[1010] open  {β} : Type
[1011] open  {accepts} : Ix.DynamicLink.TraceRelation
[1012] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[1013] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1014] open  {encode} : α → β → Array UInt64
[1015] open  {R} : α → β → Prop
[1016] open  {x} : α
[1017] open  {y} : β
[1018] open  hEnc : encode x y = s.expectedMultiStarkClaim
[1019] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[1020] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[1021] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1022] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[1023] open  {b} : Address
[1024] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[1025] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[1026] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[1027] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[1028] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[1029] open  {cfg} : Aiur.Optimized.Depth.Config
[1030] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[1031] open  bits : cfg.bits ≤ 24
[1032] open  {id} : String → Except String ℕ
[1033] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[1034] open  activated : plan.WellFormedActivation
[1035] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[1036] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[1037] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1038] open  ivlsOf : ℕ → List (ℕ × ℕ)
[1039] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[1040] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[1041] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[1042] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1043] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1044] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[1045] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[1046] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[1047] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1048] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[1049] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1050] open  outside : root.channel ∉ cfg.names
[1051] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[1052] open  hrows_len : rows.length ≤ 2 ^ 39
[1053] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[1054] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[1055] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[1056] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[1057] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[1058] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[1059] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[1060] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[1061] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1062] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[1063] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1064] open (local)  a : c ∈ calls
[1065] open (local)  v : Aiur.SourceValue MultiStark.F
[1066] open (local)  a : v ∈ c.args
[1067] open (local)  n : ℕ
[1068] open (local)  a : 21 ≤ n
[1069] open  {γ} : Type
[1070] open  {δ} : Type
[1071] open  {ε} : Type
[1072] open  {κ} : Type
[1073] open  {ι} : Type
[1074] open  {sem} : Aggr.AggrSemantics α β γ δ ε κ ι
[1075] open  {batchClaim} : ℕ → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop
[1076] open  {mode} : Aggr.ValidatorMode δ
[1077] open  {S0} : α → Prop
[1078] open  {A0} : α → Prop
[1079] open  {Ax0} : β → Prop
[1080] open  {S1} : α → Prop
[1081] open  {A1} : α → Prop
[1082] open  {Ax1} : β → Prop
[1083] open  {S2} : α → Prop
[1084] open  {A2} : α → Prop
[1085] open  {Ax2} : β → Prop
[1086] open  {S3} : α → Prop
[1087] open  {A3} : α → Prop
[1088] open  {Ax3} : β → Prop
[1089] open  {Sout} : α → Prop
[1090] open  {Aout} : α → Prop
[1091] open  {AxOut} : β → Prop
[1092] open  hUnl : mode.isLinked = false
[1093] open  d0 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S0 A0 Ax0 (fun x => False) fun x => False)
[1094] open  d1 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S1 A1 Ax1 (fun x => False) fun x => False)
[1095] open  d2 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S2 A2 Ax2 (fun x => False) fun x => False)
[1096] open  d3 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S3 A3 Ax3 (fun x => False) fun x => False)
[1097] open  hFlat : Ix.Cert.Aggr.QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1098] open  hAx4 : Ix.Cert.Aggr.AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut
[1099] open (local)  a : β
[1100] open (local)  x : α
[1101] open (local)  a : A0 x ∨ A1 x ∨ A2 x ∨ A3 x
[1102] open (local)  a : ¬Aout x
[1103] open (local)  a : Aggr.ValidatorMode.bindingCond sem.BindingValid mode
[1104] open  hStruct : Ix.Cert.Aggr.QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1105] open  {elabClaimBytes} : ByteArray
[1106] open  {targetClaimBytes} : ByteArray
[1107] open  {srcBytes} : ByteArray
[1108] open  {importBundle?} : Option Ix.Frontend.VerifyElabV1.ImportBundleV1
[1109] open  {targetConstName?} : Option Ix.Name
[1110] open  {surfaceMatches} : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)
[1111] open  {adviceMap} : List (Ixon.Univ × Ixon.Univ)
[1112] open  {maxMinor?} : Option UInt8
[1113] open  {expectedBinding?} : Option AddressV1
[1114] open  {expectedSpec?} : Option AddressV1
[1115] open  {allowedAxiomSets} : Array AddressV1
[1116] open  {link} : Ix.Frontend.VerifyElabV1.PairedElabLinkV1
[1117] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? expectedBinding? expectedSpec? allowedAxiomSets = Except.ok link
[1118] open (local)  ax : AddressV1
[1119] open (local)  a : ctx.axioms = some ax
[1120] open (local)  rtDig : AddressV1
[1121] open (local)  a : link.elabResult.roleTableDigest? = some rtDig
[1122] open  {expectedSpec} : AddressV1
[1123] open  {expectedBinding} : AddressV1
[1124] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned elabClaimBytes targetClaimBytes srcBytes expectedSpec expectedBinding importBundle? targetConstName? surfaceMatches adviceMap maxMinor? allowedAxiomSets = Except.ok link
[1125] open  {claimBytes} : ByteArray
[1126] open  {res} : Ix.Frontend.VerifyElabV1.VerifiedElabV1
[1127] open  h : Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1 claimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? = Except.ok res
[1128] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk wire env = Except.ok ()
[1129] open  {a} : Ix.Claim
[1130] open  {b} : Ix.Claim
[1131] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx a) env = Except.ok ()
[1132] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx b) env = Except.ok ()
[1133] open  {vk'} : ByteArray
[1134] open  {a} : ByteArray
[1135] open  {x} : ByteArray
[1136] open  {i} : ℕ
[1137] open  {c} : Ix.Claim
[1138] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes i c) env = Except.ok ()
[1139] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a j x) env = Except.ok ()
[1140] open  hLeaf : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) leafEnv = Except.ok ()
[1141] open  hRoot : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx claim.ser) rootEnv = Except.ok ()
[1142] open  {b} : ByteArray
[1143] open  {y} : ByteArray
[1144] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a idx x) env = Except.ok ()
[1145] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes b idx y) env = Except.ok ()
[1146] open  {allowed} : ByteArray
[1147] open  {narrow} : ByteArray
[1148] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) = Except.ok narrow
[1149] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk narrow env = Except.ok hdr
[1150] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) env = Except.ok hdr
[1151] open  {ys} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1152] open  hx : Cryptix.CertiFRI.P3.Wire.decodeClaims x = some xs
[1153] open  hy : Cryptix.CertiFRI.P3.Wire.decodeClaims y = some ys
[1154] open  h1 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 x = Except.ok narrow
[1155] open  h2 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 y = Except.ok narrow
[1156] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1157] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[1158] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[1159] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[1160] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1161] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[1162] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[1163] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1164] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1165] open  key : Cryptix.CertiFRI.P3.Wire.Key
[1166] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[1167] open  hsys : key.toPinnedSystem = some sys
[1168] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[1169] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[1170] open  {proofBytes} : ByteArray
[1171] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[1172] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1173] open (local)  a : hdr ∈ pb.batch.preamble.headers
[1174] open (local)  pos : ℕ
[1175] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[1176] open (local)  a : k ∈ hdr.logDegrees
[1177] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[1178] open (local)  a : p ∈ pb.batch.proofs
[1179] open (local)  a : k ∈ p.logDegrees
[1180] open  {profile} : String
[1181] open  {claims} : ByteArray
[1182] open  {proof} : ByteArray
[1183] open  {fixed} : ByteArray
[1184] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[1185] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[1186] open (local)  {A} : Type
[1187] open (local)  {Att} : Type
[1188] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1189] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1190] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[1191] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[1192] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[1193] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[1194] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[1195] open (local)  compactBytes : ByteArray
[1196] open (local)  W : ℕ
[1197] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[1198] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[1199] open (local)  output : A → ByteArray × ByteArray
[1200] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[1201] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[1202] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[1203] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[1204] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[1205] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1206] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1207] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[1208] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[1209] open  hsys : k.toSystem = some sys
[1210] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[1211] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[1212] open  bs : ByteArray
[1213] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[1214] open (local)  fixed : ByteArray
[1215] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[1216] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[1217] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[1218] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[1219] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[1220] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[1221] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[1222] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[1223] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1224] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1225] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[1226] open (local)  a : k.toSystem = some sys
[1227] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1228] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1229] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[1230] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[1231] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[1232] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[1233] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[1234] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[1235] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[1236] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[1237] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1238] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[1239] open  hbl : key.params.logBlowup = 2
[1240] open  hqn : 128 ≤ key.params.numQueries
[1241] open  hqpow : key.params.queryPowBits = 20
[1242] open (local)  d : Cryptix.CertiFRI.P3.Digest
[1243] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[1244] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[1245] open (local)  output : A → ByteArray × ByteArray × ByteArray
[1246] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true
[1247] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes proofBytes = some pb
[1248] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[1249] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true
[1250] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[1251] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey vkBytes = some k
[1252] open  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[1253] open  {L_total} : ℕ
[1254] open  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[1255] open  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[1256] open  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[1257] open  hch : ch.Ok
[1258] open  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[1259] open  opened : Finset (Fin L_total)
[1260] open  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[1261] open  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[1262] open  hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[1263] open  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[1264] open  hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[1265] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[1266] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[1267] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[1268] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[1269] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[1270] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[1271] open  hsys : key.toSystem = some sys
[1272] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[1273] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1274] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1275] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[1276] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[1277] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[1278] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[1279] open  env : Ix.Environment
[1280] open  roots : List Ix.Name
[1281] open  sub : Ix.Environment
[1282] open  ixe : Ixon.Env
[1283] open  failures : Ix.Cert.Failures
[1284] open  t : Ix.Kernel.RoleTable
[1285] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[1286] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[1287] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[1288] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[1289] open  a : Ix.Cert.NoFailure failures sub
[1290] open  a : Ix.Cert.PublishedRolesBound t ixe
[1291] open  a : Ix.Cert.PublishedAgree ixe
[1292] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[1293] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[1294] open (local)  n : Ix.Name
[1295] open (local)  ci : Ix.ConstantInfo
[1296] open (local)  a : sub.consts.get? n = some ci
[1297] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[1298] open (local)  a : c ∈ envQ.consts
[1299] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1300] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[1301] open (local)  V : Type w
[1302] open (local)  [inst] : Ix.Kernel.SetTheory V
[1303] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[1304] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1305] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[1306] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[1307] open (local)  ρ : Ix.Kernel.BVarIdx → V
[1308] open (local)  a : (n, ci) ∈ sub.consts.toList
[1309] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[1310] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[1311] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[1312] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[1313] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[1314] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[1315] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[1316] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[1317] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[1318] open  {Pub} : Type
[1319] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[1320] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[1321] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[1322] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1323] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1324] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[1325] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[1326] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1327] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[1328] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1329] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1330] open  viaBridge : Bool
[1331] open  t : Ix.Cert.Whir.Hop3Tier
[1332] open  p : Ix.Cert.Whir.Hop4Preset
[1333] open (local)  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[1334] open (local)  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[1335] open (local)  {claim} : Cryptix.CertiFRI.P3.Digest64
[1336] open (local)  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[1337] open (local)  {tape} : Cryptix.CertiWHIR.Hop4Air.FsmTape
[1338] open (local)  {maxSteps} : ℕ
[1339] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t)) innerVk claim tape.dagRegs
[1340] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1341] open (local)  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[1342] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs
[1343] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1344] open  {busCode} : UInt64
[1345] open  {innerClaimsBytes} : ByteArray
[1346] open  {narrowClaimsBytes} : ByteArray
[1347] open  hHop25 : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode innerClaimsBytes = Except.ok narrowClaimsBytes
[1348] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = Except.ok hdr
[1349] open (local)  a : prog.isHop25 = true
[1350] open (local)  c2 : ByteArray
[1351] open (local)  a : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode c2 = Except.ok narrowClaimsBytes
[1352] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody = true
[1353] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs
[1354] open  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[1355] open  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[1356] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[1357] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[1358] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody h4aC? = true
[1359] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs
[1360] open  {s} : Aiur.Generic.Source MultiStark.F
[1361] open  {a} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1362] open  {b} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1363] open  {calls} : Ix.Cert.Whir.FixedHopV7FullSound.Calls
[1364] open  checked : Ix.Cert.Aggr.V7Child.checkFns s Ix.Cert.Whir.FixedHopV7FullSound.Decls.program = true
[1365] open  body : Ix.Cert.Whir.FixedHopV7Claims.checkEq s = true
[1366] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "UInt64::eq" [a, b] h (Aiur.Value.field 1) h' calls
[1367] open  {innerVk} : ByteArray
[1368] open  {d} : ByteArray
[1369] open  {outer} : Array Cryptix.CertiFRI.P3.Goldilocks
[1370] open  prepared : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1371] open  row : Cryptix.CertiFRI.P3.Wire.decodeClaims narrow = some #[outer]
[1372] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [Ix.Cert.Whir.FixedHopV7FullSound.payload outer] [] (Aiur.Value.tuple []) h' calls
[1373] open  observed : Ix.Cert.Whir.FixedHopV7FullSound.recorded calls d = true
[1374] open (local)  v : Ix.Cert.Aggr.V7Child.Val
[1375] open (local)  a : Ix.Cert.Aggr.V7Child.SoleRow h₂ claims v
[1376] open (local)  a : Ix.Cert.Aggr.V7Child.checkRow h₂ (List.map Ix.Cert.MultiStark.baseToFp claim.toList) v = true
[1377] open  {input} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1378] open  {hash} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1379] open  path : Ix.Cert.Whir.FixedHopV7FullSound.RootChecks s input h calls hash
[1380] open (local)  v : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1381] open (local)  xs : List MultiStark.F
[1382] open (local)  a : Ix.Cert.Aggr.V7Child.Row h₂ xs v
[1383] open  {r} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1384] open  {v} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1385] open  single : Ix.Cert.Aggr.V7Child.SoleRow h b v
[1386] open  expected : Ix.Cert.Aggr.V7Child.Row h xs v
[1387] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_claims" [a, b] h r h' calls
[1388] open  expected : Ix.Cert.Aggr.V7Child.Row h xs b
[1389] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_limbs" [a, b] h r h' calls
[1390] open  ok : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1391] open  d : ByteArray
[1392] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "FixedHopV7Full::pack_digest64" [Ix.Cert.Whir.FixedHopV7FullSound.digest64 d] h r h' calls
[1393] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [v] h r h' calls
[1394] open  {pb} : Ix.Cert.Whir.V7ClaimLink.Batch
[1395] open  {body} : ByteArray
[1396] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes body = some pb
[1397] open  accepted : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes key wire body = true
[1398] open  {actual} : Array Cryptix.CertiFRI.P3.Goldilocks
[1399] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[actual]
[1400] open  bad : Ix.Cert.Whir.V7ClaimLink.ClaimMismatch (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb) row
[1401] open  single : Ix.Cert.MultiStark.V7PureVerifier.bodyClaims false body = some #[actual]
[1402] open  {key} : Cryptix.CertiFRI.P3.Digest64
[1403] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) env = Except.ok hdr
[1404] open  core : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys key (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1405] open  tree : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey false t = true
[1406] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes (t.output.envelope.extract 141 t.output.envelope.size) = some pb
[1407] open  {observed} : ByteArray
[1408] open  {narrowKey} : ByteArray
[1409] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) = Except.ok narrow
[1410] open  ho : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) = Except.ok observed
[1411] open  raw : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes narrowKey observed body = true
[1412] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1413] open  wrong : (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb).size ≠ 1
[1414] open  fixed : ∀ (outer : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = #[outer] → ∃ wire body digest, Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes innerVk wire body = true ∧ Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes wire = Except.ok digest ∧ List.map Ix.Cert.MultiStark.baseToFp (List.take 16 (List.drop 1 outer.toList)) = List.ofFn (IxVM.Refinement.packDigest { hash := digest })
[1415] open  {hop3Env} : ByteArray
[1416] open  hrow : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1417] open  prog : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[1418] open  hprog : Cryptix.CertiWHIR.Exec.TraceExtract.coreProgOk prog
[1419] open  hlen : cfg.romLen = prog.size
[1420] open  hdig : cfg.progRomDigest64 = Cryptix.CertiWHIR.Hop4Air.progRomDigest64 prog
[1421] open  haccept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1422] open  hrom : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.VmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)) cfg.memSize maxSteps tape = some true → ∃ sys vkMeta pb, Cryptix.CertiWHIR.Hop3Air.v7VkAuthDigest64 sys vkMeta = Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64 ∧ Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1423] open  {rows} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1424] open  heq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1425] open  ok : Ix.Cert.Whir.V7FirstDraw.check prog = true
[1426] open  installed : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1427] open  accept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1428] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1429] open (local)  w : ℕ
[1430] open (local)  a : w < 8
[1431] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog key claim
[1432] open  t : Cryptix.CertiWHIR.Hop4Air.VmTape
[1433] open  fri : Cryptix.CertiFRI.FriParams
[1434] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem Ix.Cert.Whir.V7Rom.startHandle key claim fri) st
[1435] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t fuel st = some true
[1436] open  {fuel} : ℕ
[1437] open  {s} : Cryptix.CertiWHIR.Hop4Air.VmState
[1438] open  pc : s.pc = 7263
[1439] open  stack : s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1440] open  tables : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables s.mem sys vkMeta pre
[1441] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta)).inner.pending.data.toList
[1442] open  bound : (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat ≤ Ix.Cert.Whir.V7Rom.startHandle + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size
[1443] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[1444] open  input : Ix.Cert.Whir.V7Rom.Started prog key claim
[1445] open  input : Ix.Cert.Whir.V7Rom.Observed prog key claim wire row
[1446] open  ok : Ix.Cert.Whir.V7Rom.check prog = true
[1447] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1448] open (local)  a : prog[i].op = 6
[1449] open (local)  a : prog[i].op = 25
[1450] open (local)  hk : k < Ix.Cert.Whir.V7Rom.startup.length
[1451] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog key claim
[1452] open  startOk : Ix.Cert.Whir.V7Rom.Started prog key claim
[1453] open  claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1454] open  a : st.pc = 0
[1455] open  a : (fun x => True) st
[1456] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[1457] open  V : Type w
[1458] open  [inst] : Ix.Kernel.SetTheory V
[1459] open  {source} : Environment
[1460] open  {constants} : List (Name × ConstantInfo)
[1461] open  {workers} : ℕ
[1462] open  {log} : String → IO Unit
[1463] open  {certSource} : IO Environment
[1464] open  {strip} : Ixon.Env → Ixon.Env
[1465] open  {prefetch} : Bool
[1466] open  {onBinders} : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit
[1467] open  {modeCheck} : Ix.CompileM.ModeChecker
[1468] open  {limits} : Ix.Kernel.Admission.Limits
[1469] open  {circuitMeta} : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)
[1470] open  {allowedAliases} : Option (List (Ix.Name × Ix.Name))
[1471] open  {rw} : ST.Internal.Void IO.RealWorld
[1472] open  {rw'} : ST.Internal.Void IO.RealWorld
[1473] open  {out} : Ix.CompileM.CertifiedOut
[1474] open  {artifact} : Ixon.Env
[1475] open  {bytes} : ByteArray
[1476] open  hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource strip true prefetch Ix.CompileM.BinderDataMode.inline onBinders modeCheck limits circuitMeta allowedAliases rw = EST.Out.ok (Except.ok (out, Ix.CompileM.Finalization.done artifact bytes)) rw'
[1477] open (local)  allowed : List (Ix.Name × Ix.Name)
[1478] open (local)  a : allowedAliases = some allowed
[1479] open (local)  n₁ : Ix.Name
[1480] open (local)  n₂ : Ix.Name
[1481] open (local)  a : Ix.Cert.AliasFiberCollapsed preStrip sub n₁ n₂
[1482] open (local)  p : Ix.Name × Ix.Name
[1483] open (local)  a : p ∈ allowed
[1484] open (local)  a : Ix.Cert.readingAt preStrip t cx c = some e
[1485] open (local)  a : Ix.Cert.readingAt preStrip t✝ cx c = some t
[1486] open (local)  a : Ix.Cert.quotientKey preStrip t n ≠ Ix.Kernel.sorryAxName
[1487] open (local)  a : (Ix.Cert.quotientKey preStrip t n).isCompilerTrust = false
[1488] open (local)  a : Address
[1489] open (local)  a : a ∈ order
[1490] open (local)  b : ByteArray
[1491] open (local)  a : (a, b) ∈ Ix.Cert.blobsOf out.env order
[1492] open (local)  a : Ix.Cert.readingAt out.env t cx c = some e
[1493] open (local)  a : Ix.Cert.readingAt out.env t✝ cx c = some t
[1494] open (local)  a : Ix.Cert.quotientKey out.env t n ≠ Ix.Kernel.sorryAxName
[1495] open (local)  a : (Ix.Cert.quotientKey out.env t n).isCompilerTrust = false
[1496] open (local)  members : List (Ix.Name × Ix.ConstantInfo)
[1497] open (local)  p : Ix.Name × Ix.ConstantInfo
[1498] open (local)  a : p ∈ members
[1499] open (local)  a : p ∈ sub.consts.toList
[1500] open (local)  a : Ix.Cert.quotientKey preStrip t p.1 ≠ Ix.Kernel.sorryAxName
[1501] open (local)  a : (Ix.Cert.quotientKey preStrip t p.1).isCompilerTrust = false
[1502] open (local)  a : out.annotated = true
[1503] open  V : Type u
[1504] open  {statement} : Ix.HostAdmission.Statement
[1505] open  checked : Ix.HostAdmission.Checked statement artifact limits
[1506] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1507] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[1508] open (local)  T : V
[1509] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[1510] open  checker : Address
[1511] open  expected : Address
[1512] open  raw : ByteArray
[1513] open  artifact : Ixon.Env
[1514] open  limits : Ix.Kernel.Admission.Limits
[1515] open  statement : Ix.HostAdmission.Statement
[1516] open  h : Ix.HostAdmission.V2.verifyAddressed checker expected raw artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1517] open (local)  entry : Address × ByteArray
[1518] open (local)  a : entry ∈ checked.run.prepared.records
[1519] open (local)  a : entry ∈ checked.run.prepared.blobs
[1520] open (local)  r : Ix.Kernel.Role
[1521] open (local)  a : r ∈ Ix.Kernel.Role.trustAnchorsPinned
[1522] open (local)  a : r ∈ Ix.Kernel.preludeShape.flatten
[1523] open  address : Address
[1524] open  bytes : ByteArray
[1525] open  settings : Ix.Kernel.Host.Resolved
[1526] open  allowCustom : Bool
[1527] open  checker? : Option Address
[1528] open  h : (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0
[1529] open  {checked} : Ix.HostAdmission.Checked statement artifact limits
[1530] open  h : Ix.HostAdmission.certify artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1531] open  V : Type v
[1532] open  {pins} : Ix.Kernel.Admission.RolePins
[1533] open  {hash} : ByteArray → Address
[1534] open  {binding} : Ix.Kernel.Admission.Binding
[1535] open  {records} : Ix.Kernel.Admission.Records
[1536] open  {blobs} : Ix.Kernel.Ingress.Blobs
[1537] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[1538] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[1539] open  h : Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env
[1540] open (local)  a : ci ∈ env.consts
[1541] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[1542] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[1543] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[1544] open  {md} : Ix.Kernel.Mode
[1545] open  ev : Ix.Kernel.Evidences md
[1546] open  ds : Array (Ix.Kernel.Declaration md)
[1547] open  env : Ix.Kernel.Env md
[1548] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[1549] open  cfg : Ix.Kernel.Cached.FoldConfig
[1550] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[1551] open  {cfg} : IxCC.Recheck.Config
[1552] open  {c} : IxCC.Recheck.Cert
[1553] open  {f} : IxCC.Recheck.FrontFir
[1554] open  {g} : IxCC.Fir.FunId
[1555] open  {view} : IxCC.Correct.View
[1556] open  {target} : IxCC.Ixon.Address
[1557] open  {rootC} : IxCC.Src.CId
[1558] open  {abi} : IxCC.Correct.Abi
[1559] open  {shapes} : IxCC.SrcShape.Cert
[1560] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[1561] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[1562] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[1563] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[1564] open  {prepared} : Aiur.Modules.Prepared modProg
[1565] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[1566] open  {ns} : List ℕ
[1567] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[1568] open  {env} : IxCC.Ixon.V3.Env
[1569] open  {inp} : IxCC.Recheck.Input
[1570] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[1571] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[1572] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[1573] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[1574] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[1575] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[1576] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[1577] open  hlen : ns.length = abi.arity
[1578] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[1579] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[1580] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[1581] open  {profileRows} : Std.HashMap String ℕ
[1582] open  {equations} : Json
[1583] open  {roots} : List String
[1584] open  {noInlineAddrs} : List IxCC.Ixon.Address
[1585] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[1586] open  {fr} : IxCC.AiurBackend.Driver.Front
[1587] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[1588] open  {env?} : Option IxCC.Ixon.V3.Env
[1589] open  {rootIdx} : ℕ
[1590] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[1591] open  {fuelErase} : Bool
[1592] open  {deadFieldErase} : Bool
[1593] open  {partialEvalTargeted} : Bool
[1594] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[1595] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1596] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1597] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[1598] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[1599] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[1600] open  {manifestRoot} : IxCC.Src.CId
[1601] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[1602] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[1603] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[1604] open  {compCfg} : Aiur.Optimized.Config
[1605] open  {perChipDegreeBudget} : Bool
[1606] open  {logBlowup} : ℕ
[1607] open  {extDegree} : ℕ
[1608] open  {isZk} : Bool
[1609] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[1610] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1706
[1611] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[1612] open  {finalGroups} : List (String × List String)
[1613] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[1614] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[1615] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[1616] open  {trace} : ByteArray
[1617] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[1618] open  {bindings} : List (IxCC.Fir.FunId × String)
[1619] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[1620] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[1621] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[1622] open  valid : rom.Valid
[1623] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29279994647674880
[1624] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[1625] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[1626] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[1627] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[1628] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[1629] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[1630] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[1631] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[1632] open  {d8} : IxCC.AiurBackend.BoundHookBelow.GF
[1633] open  {d9} : IxCC.AiurBackend.BoundHookBelow.GF
[1634] open  {d10} : IxCC.AiurBackend.BoundHookBelow.GF
[1635] open  {d11} : IxCC.AiurBackend.BoundHookBelow.GF
[1636] open  {d12} : IxCC.AiurBackend.BoundHookBelow.GF
[1637] open  {d13} : IxCC.AiurBackend.BoundHookBelow.GF
[1638] open  {d14} : IxCC.AiurBackend.BoundHookBelow.GF
[1639] open  {d15} : IxCC.AiurBackend.BoundHookBelow.GF
[1640] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[1641] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[1642] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[1643] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[1644] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1645] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1646] open  {refClaim} : ByteArray
[1647] open  {refRoleBytes} : ByteArray
[1648] open  {refConstBytes} : ByteArray
[1649] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[1650] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[1651] open  hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
[1652] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1653] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[1654] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[1655] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[1656] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[1657] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[1658] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1659] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1660] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[1661] open  {K} : Type
[1662] open  [inst] : Field K
[1663] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[1664] open  β : K
[1665] open  γ : K
[1666] open  {P0} : IxCC.Fir.Program
[1667] open  {P1} : IxCC.Fir.Program
[1668] open  {P2} : IxCC.Fir.Program
[1669] open  {P3} : IxCC.Fir.Program
[1670] open  {P4} : IxCC.Fir.Program
[1671] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[1672] open  {minFuel} : ℕ
[1673] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[1674] open  {origOf} : Array IxCC.Fir.FunId
[1675] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[1676] open  {cert} : IxCC.Fir.Shape.ShapeCert
[1677] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1678] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[1679] open  prepared : Aiur.Modules.Prepared moduleProg
[1680] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[1681] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[1682] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[1683] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[1684] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[1685] open  {external} : String
[1686] open  {entryNm} : String
[1687] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[1688] open  selected : prepared.find? external = some entry
[1689] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[1690] open  {root} : IxCC.Fir.FunId
[1691] open  {fd} : IxCC.Fir.Fun
[1692] open  hfun : P4.fun? root = some fd
[1693] open  hsz : root < P4.size
[1694] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[1695] open  hexp0 : root ∈ P0.exports
[1696] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1697] open  hdesc : desc.matches P4 cert root = true
[1698] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[1699] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[1700] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[1701] open  {recheckCfg} : IxCC.Recheck.Config
[1702] open  {Psrc} : IxCC.Src.Program
[1703] open  {recheckCert} : IxCC.Recheck.Cert
[1704] open  {front} : IxCC.Recheck.FrontFir
[1705] open  {rootAddr} : IxCC.Ixon.Address
[1706] open  {srcRoot} : IxCC.Src.CId
[1707] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[1708] open  hP0 : front.fir = P0
[1709] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[1710] open  hexpFront : front.fir.exports[rootIdx]? = some root
[1711] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[1712] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[1713] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1714] open  outside : rootMsg.channel ∉ cfg.names
[1715] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1716] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1717] open  callableId : String → ℕ
[1718] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[1719] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[1720] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[1721] open  romWidths : List ℕ
[1722] open  hndRom : romWidths.Nodup
[1723] open  logBlowup : ℕ
[1724] open  extDegree : ℕ
[1725] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[1726] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[1727] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[1728] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[1729] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[1730] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[1731] open  acc : ℕ → ℕ → ℕ → K
[1732] open  accInitial : ℕ → K
[1733] open  accFinal : ℕ → K
[1734] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[1735] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[1736] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[1737] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[1738] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[1739] open  {bindSlope} : ℕ
[1740] open  {bindSlack} : ℕ
[1741] open  {ptrSlope} : ℕ
[1742] open  {ptrSlack} : ℕ
[1743] open  {romDepth} : ℕ
[1744] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[1745] open  hRowCap : rowCap ≤ 2 ^ 39
[1746] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[1747] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[1748] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[1749] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[1750] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[1751] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[1752] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[1753] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[1754] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[1755] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[1756] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[1757] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[1758] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[1759] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1760] open (local)  a : a ∈ rom.entries
[1761] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1762] open (local)  a : b ∈ rom.entries
[1763] open (local)  a : a.1 = b.1
[1764] open (local)  a : a.2.length = b.2.length
[1765] open  {pB} : IxCCAiur.IxVM.VerifyParams
[1766] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[1767] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[1768] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[1769] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[1770] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[1771] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[1772] open  preB : Bool
[1773] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[1774] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[1775] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[1776] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[1777] open  {F} : Type
[1778] open  [inst] : Field F
[1779] open  [inst] : DecidableEq F
[1780] open  {encoder} : IxCC.Fir.FunId
[1781] open  {P} : IxCC.Fir.Program
[1782] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1783] open  {s} : Aiur.Generic.Source F
[1784] open  {skip} : List String
[1785] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[1786] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[1787] open  {ids} : List IxCC.Fir.FunId
[1788] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[1789] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1790] open  {closed} : List String
[1791] open  {extSet} : List String
[1792] open  {sub} : List String
[1793] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[1794] open  {slope} : ℕ
[1795] open  {slack} : ℕ
[1796] open  {cap} : ℕ
[1797] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[1798] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[1799] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[1800] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[1801] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[1802] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[1803] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[1804] open  hs : 63 ≤ slope
[1805] open  ht : 139 ≤ slack
[1806] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[1807] open  g : IxCC.Fir.FunId
[1808] open  a : g ∈ ids
[1809] open  fd : IxCC.Fir.Fun
[1810] open  a : P.fun? g = some fd
[1811] open  a : g < P.size
[1812] open  a : n < cap
[1813] open  vs : List IxCC.Fir.Val
[1814] open  ws : List (Aiur.SourceValue F)
[1815] open  h : Aiur.Heap F
[1816] open  r : Aiur.SourceValue F
[1817] open  h' : Aiur.Heap F
[1818] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[1819] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[1820] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[1821] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[1822] open  {front} : Option IxCC.AiurBackend.Driver.Front
[1823] open  {fold} : Bool
[1824] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[1825] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[1826] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1827] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1828] open  a : l.loweredRaw? = some lp
[1829] open  a : l.loweredPreFuse? = some run
[1830] open  a : l.paramsDesc? = some desc
[1831] open  a : l.bigNatPlan.isEmpty = false
[1832] open (local)  f : IxCC.Fir.FunId
[1833] open (local)  a : f ∉ l.boundFunIds
[1834] open (local)  vs : List IxCC.Fir.Val
[1835] open (local)  a : f ∈ l.boundFunIds
[1836] open (local)  fd : IxCC.Fir.Fun
[1837] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1838] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[1839] open (local)  d' : ℕ
[1840] open (local)  a : d' < cap
[1841] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[1842] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[1843] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[1844] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[1845] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[1846] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[1847] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1848] open (local)  a : guard.allowed f vs
[1849] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[1850] open  f : IxCC.Fir.FunId
[1851] open  a : f ∈ ids
[1852] open  a : P.fun? f = some fd
[1853] open  a : f < P.size
[1854] open  d' : ℕ
[1855] open  a : d' < cap
[1856] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[1857] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[1858] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1859] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[1860] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1861] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1862] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1863] open (local)  a : l.loweredRaw? = some lp
[1864] open (local)  a : l.loweredPreFuse? = some run
[1865] open (local)  a : l.paramsDesc? = some desc
[1866] open (local)  a : l.bigNatPlan.isEmpty = false
[1867] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1868] open (local)  a : sp ∈ w.2.2.2.2.2
[1869] open (local)  g : IxCC.Fir.FunId
[1870] open (local)  a : g ∈ l.boundFunIds
[1871] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[1872] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[1873] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[1874] open  a : f ∈ l.boundFunIds
[1875] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1876] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[1877] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[1878] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[1879] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[1880] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[1881] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[1882] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[1883] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1884] open  {w} : Aiur.Generic.SourceSemantics.World F
[1885] open  {vs} : List IxCC.Fir.Val
[1886] open  {ws} : List (Aiur.SourceValue F)
[1887] open  {h} : Aiur.Heap F
[1888] open  {h'} : Aiur.Heap F
[1889] open  {r} : Aiur.SourceValue F
[1890] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[1891] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[1892] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[1893] open  hf : P.fun? g = some fd
[1894] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[1895] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[1896] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[1897] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[1898] open  V₀ : Type w
[1899] open  [inst] : Ix.Kernel.SetTheory V₀
[1900] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[1901] open  {exe} : ByteArray
[1902] open  {bin} : ByteArray
[1903] open  {thm} : ByteArray
[1904] open  {eqs} : Option ByteArray
[1905] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[1906] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[1907] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[1908] open (local)  args : List (List ℕ)
[1909] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[1910] open (local)  s₀ : IxCC.X86.ByteEval.State
[1911] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[1912] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[1913] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[1914] open (local)  e : IxCC.X86.Exe.Process.Sys
[1915] open (local)  a : e ∈ σ
[1916] open (local)  s : IxCC.X86.ByteEval.State
[1917] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[1918] open (local)  a : IxCC.X86.Word
[1919] open (local)  a : ¬IxCC.Correct.Writable exe a
[1920] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[1921] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[1922] open (local)  fd : IxCC.X86.Word
[1923] open (local)  b : List UInt8
[1924] open (local)  r : IxCC.X86.Word
[1925] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[1926] open (local)  N : Ix.Kernel.Model V out.t.kenv
[1927] open  {externTable} : IxCC.X86.ExternTable
[1928] open  {extractAddrNames} : IxCC.Ixon.V3.Env → Std.HashMap IxCC.Ixon.Address (List String)
[1929] open  {extEnv?} : Option ByteArray
[1930] open  {extEq?} : Option ByteArray
[1931] open  {ll} : IxCC.Rt.Rc.Array.ListLayout
[1932] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedV4
[1933] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames exe extEnv? extEq? limits ll = Except.ok vg
[1934] open (local)  a : extEnv? = some b
[1935] open (local)  V : Type u
[1936] open (local)  a : 64 ≤ i
[1937] open (local)  a : i < ce.checked.bytes.size
[1938] open (local)  a : IxCC.Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore
[1939] open (local)  M : Ix.Kernel.Model V (IxCC.Correct.EnvReading.ofAccepted acc).kenv
[1940] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = Except.ok vg
[1941] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGrounded
[1942] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = Except.ok vg
[1943] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
[1944] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = Except.ok vg
[1945] open (local)  M : Ix.Kernel.Model V r.kenv
[1946] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
[1947] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = Except.ok vg
[1948] open  {front} : IxCC.AiurBackend.Driver.Front
[1949] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[1950] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[1951] open  {groups} : List (String × List String)
[1952] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[1953] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[1954] open  {entryIdx} : ℕ
[1955] open  {packageBytes} : ByteArray
[1956] open  {sourceBytes} : ByteArray
[1957] open  {pinnedPkgDigest} : ByteArray
[1958] open  {pinnedVkDigest} : ByteArray
[1959] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[1960] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[1961] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[1962] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1963] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[1964] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[1965] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[1966] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[1967] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[1968] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[1969] open (local)  out : A → ByteArray × ByteArray × ByteArray
[1970] open (local)  a : work ≤ 2 ^ 60
[1971] open (local)  a : work ≤ 2 ^ 80
[1972] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[1973] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[1974] open  {frontF} : IxCC.AiurBackend.Driver.Front
[1975] open  {idxF} : ℕ
[1976] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[1977] open  {ptrSlopeF} : ℕ
[1978] open  {ptrSlackF} : ℕ
[1979] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[1980] open  {groupsF} : List (String × List String)
[1981] open  {idF} : String → Except String ℕ
[1982] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[1983] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[1984] open  {entryIdxF} : ℕ
[1985] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[1986] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1987] open  {packageBytesF} : ByteArray
[1988] open  {vkBytesF} : ByteArray
[1989] open  {sourceBytesF} : ByteArray
[1990] open  {pinnedPkgDigestF} : ByteArray
[1991] open  {pinnedVkDigestF} : ByteArray
[1992] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[1993] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[1994] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[1995] open  hsysF : keyF.toPinnedSystem = some sysF
[1996] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[1997] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[1998] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[1999] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[2000] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[2001] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[2002] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[2003] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2004] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2005] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[2006] open  hblF : keyF.params.logBlowup = 2
[2007] open  hqnF : 128 ≤ keyF.params.numQueries
[2008] open  hqpowF : keyF.params.queryPowBits = 20
[2009] open  {frontV} : IxCC.AiurBackend.Driver.Front
[2010] open  {idxV} : ℕ
[2011] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[2012] open  {ptrSlopeV} : ℕ
[2013] open  {ptrSlackV} : ℕ
[2014] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[2015] open  {groupsV} : List (String × List String)
[2016] open  {idV} : String → Except String ℕ
[2017] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[2018] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2019] open  {entryIdxV} : ℕ
[2020] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[2021] open  {packageBytesV} : ByteArray
[2022] open  {vkBytesV} : ByteArray
[2023] open  {sourceBytesV} : ByteArray
[2024] open  {pinnedPkgDigestV} : ByteArray
[2025] open  {pinnedVkDigestV} : ByteArray
[2026] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[2027] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[2028] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[2029] open  hsysV : keyV.toPinnedSystem = some sysV
[2030] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[2031] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[2032] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[2033] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[2034] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[2035] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[2036] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2037] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[2038] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2039] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[2040] open  hblV : keyV.params.logBlowup = 2
[2041] open  hqnV : 128 ≤ keyV.params.numQueries
[2042] open  hqpowV : keyV.params.queryPowBits = 20
[2043] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2044] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[2045] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[2046] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[2047] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[2048] open (local)  a : work2 ≤ 2 ^ 60
[2049] open (local)  a : work2 ≤ 2 ^ 80
[2050] open  {rowCapF} : ℕ
[2051] open  {rowCapV} : ℕ
[2052] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2053] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[2054] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2055] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[2056] open  {fuelEraseMin} : ℕ
[2057] open  {constFold} : Bool
[2058] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[2059] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[2060] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2061] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[2062] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[2063] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[2064] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[2065] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[2066] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[2067] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2068] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[2069] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1706
[2070] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[2071] open  hFuel : fuelEraseMin = 4611686018427387903
[2072] open  hFold : constFold = true
[2073] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[2074] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[2075] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[2076] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[2077] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[2078] open  {u32D} : ℕ
[2079] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[2080] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[2081] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[2082] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[2083] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[2084] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[2085] open  {vcert} : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2086] open  {callableId} : String → ℕ
[2087] open  h : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[2088] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId idx = true
[2089] open  limit : cap ≤ 2 ^ 39
[2090] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2091] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2092] open (local)  a : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2093] open (local)  a : a ∈ (vcert.base.compiled.traceROM rom).entries
[2094] open (local)  b : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2095] open (local)  a : b ∈ (vcert.base.compiled.traceROM rom).entries
[2096] open (local)  a : a.2.type = b.2.type
[2097] open  {row} : List Ix.Cert.MultiStark.Fp
[2098] open  verified : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2099] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑k.vmIdx = true
[2100] open  vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2101] open  {args} : List Ix.Cert.MultiStark.Fp
[2102] open  {vrows} : List (Aiur.Optimized.Vectorize.VecPlanRow Ix.Cert.MultiStark.Fp)
[2103] open  romBound : rom.entries.length ≤ cap
[2104] open  signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2105] open  rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root = Aiur.Circuit.Erasure.message vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2106] open  outside : root.channel ∉ vcert.base.cfg.names
[2107] open  rowBound : vcert.vplan.weightedRowCount vrows ≤ cap
[2108] open  capBound : cap ≤ 2 ^ 39
[2109] open  checked : vcert.vplan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root vrows = Except.ok ()
[2110] open  arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field args))
[2111] open  decoded : Aiur.WireValue.decode vcert.base.specialized.program.enums output = some (Aiur.Value.tuple Ix.Cert.MultiStark.Fp [])
[2112] open  names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup
[2113] open  widths : List ℕ
[2114] open  nodup : widths.Nodup
[2115] open  layout : Aiur.MultiStarkSpec.RomLayout
[2116] open  isZk : Bool
[2117] open  numQueries : ℕ
[2118] open  intervals : ℕ → List (ℕ × ℕ)
[2119] open  disjoint : ∀ w ∈ widths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (intervals w)
[2120] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace Ix.Cert.MultiStark.Fp)
[2121] open  satisfied : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries Aiur.MultiStarkSpec.LookupGroupPolicy.friAware root (Aiur.MultiStarkBridge.memsegPreambleLedger widths intervals) traces
[2122] open  rowBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ cap
[2123] open  romBound : (Aiur.MultiStarkBridge.extractWidthROM widths layout (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ cap
[2124] open  budget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries) traces < Aiur.Library.U32.Goldilocks.modulus
[2125] open  romCount : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w layout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) widths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
[2126] open  widthBound : ∀ w ∈ widths, w < Aiur.Library.U32.Goldilocks.modulus
[2127] open  memBound : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[2128] open  shaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system) (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true
[2129] open  initial : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) root = Except.ok ()
[2130] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf source entry id
[2131] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert
[2132] open  {rows} : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[2133] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2134] open  rowBound : rows.length ≤ cap
[2135] open  cells : Aiur.HeapInROM (cert.compiled.traceROM rom) heap
[2136] open  trace : (cert.compiled.traceROM rom).Valid
[2137] open  vm : Aiur.Generic.OpenSource.EvalFnBounded source.world (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) entry (List.map Aiur.Value.field (List.ofFn (IxVM.Refinement.packDigest (Address.b2m16 claim.ser)))) [] (Aiur.Value.tuple []) heap
[2138] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[2139] open (local)  a : kv ∈ p.consts
[2140] open (local)  a : kv ∈ p.blobs
[2141] open (local)  a : kv ∈ p.roles
[2142] open (local)  a : kv ∈ p.trees
[2143] open (local)  a : kv ∈ p.advice
[2144] open (local)  z : Bool
[2145] open (local)  key : ByteArray
[2146] open (local)  allowed : ByteArray
[2147] open (local)  other : ByteArray
[2148] open (local)  idx : Ix.Cert.Aggr.V7Child.EntryIndex
[2149] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope z key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) rootEnv = Except.ok ()
[2150] open  ok : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2151] open (local)  old : Ix.Cert.IxVMBridge.Digest8
[2152] open  execution : IxCCAiur.IxVM.V7VerifiedLeaf.Applied cap cert env
[2153] open  {idx} : Ix.Cert.Aggr.V7Child.EntryIndex
[2154] open  {d} : Ix.Cert.IxVMBridge.Digest16
[2155] open  h : Ix.Cert.IxVMBridge.ClaimsFor (↑idx) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[2156] open  {h} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2157] open  {h'} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2158] open  wrap : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[2159] open  a : Address
[2160] open  size : a.hash.size = 64
[2161] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[2162] open  compiled : Aiur.Optimized.GenericArtifact specialized
[2163] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[2164] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[2165] open  a : cfg.bits ≤ 24
[2166] open  a : plan.WellFormedActivation
[2167] open  {rom} : Aiur.WidthROM IxVM_A.F
[2168] open  a : rom.Valid
[2169] open  a : rom.entries.length ≤ 2 ^ 39
[2170] open  d : IxVM.Refinement.Digest
[2171] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[2172] open  {output} : Aiur.WireValue IxVM_A.F
[2173] open  {result} : Aiur.Value IxVM_A.F
[2174] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2175] open  {root} : Aiur.Circuit.Message IxVM_A.F
[2176] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2177] open  a : root.channel ∉ cfg.names
[2178] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[2179] open  a : rows.length ≤ 2 ^ 39
[2180] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[2181] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[2182] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[2183] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[2184] open (local)  v : Aiur.SourceValue IxVM_A.F
[2185] open  {kb} : ByteArray
[2186] open  {r} : Aiur.SourceValue MultiStark.F
[2187] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[2188] open (local)  c : StarkWire.U64List
[2189] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2190] open (local)  a : StarkWire.u64ListLen c ≤ 18
[2191] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2192] open  {C} : StarkWire.SysCircuitList
[2193] open  {I} : StarkWire.OptIdxList
[2194] open  {A} : StarkWire.NatList
[2195] open  {av} : Aiur.SourceValue MultiStark.F
[2196] open  {idv} : Aiur.SourceValue MultiStark.F
[2197] open  {prv} : Aiur.SourceValue MultiStark.F
[2198] open  {t} : Aiur.Heap MultiStark.F
[2199] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2200] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[2201] open  ha : Refine.RepNatList h A av
[2202] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[2203] open  {vi} : Aiur.SourceValue MultiStark.F
[2204] open  {ai} : Aiur.SourceValue MultiStark.F
[2205] open  {aidx} : Aiur.SourceValue MultiStark.F
[2206] open  {vb} : Aiur.SourceValue MultiStark.F
[2207] open  {dh} : Aiur.SourceValue MultiStark.F
[2208] open  {vpd} : Aiur.SourceValue MultiStark.F
[2209] open  {addr1} : Aiur.SourceValue MultiStark.F
[2210] open  {as1} : Aiur.SourceValue MultiStark.F
[2211] open  {w1} : Aiur.SourceValue MultiStark.F
[2212] open  {as2} : Aiur.SourceValue MultiStark.F
[2213] open  {addr2} : Aiur.SourceValue MultiStark.F
[2214] open  {as3} : Aiur.SourceValue MultiStark.F
[2215] open  {w2} : Aiur.SourceValue MultiStark.F
[2216] open  {astop} : Aiur.SourceValue MultiStark.F
[2217] open  {mV} : Aiur.Heap MultiStark.F
[2218] open  {mA} : Aiur.Heap MultiStark.F
[2219] open  {m1} : Aiur.Heap MultiStark.F
[2220] open  {mh} : Aiur.Heap MultiStark.F
[2221] open  {mpd} : Aiur.Heap MultiStark.F
[2222] open  {m2} : Aiur.Heap MultiStark.F
[2223] open  {m3} : Aiur.Heap MultiStark.F
[2224] open  {m4} : Aiur.Heap MultiStark.F
[2225] open  {m5} : Aiur.Heap MultiStark.F
[2226] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2227] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2228] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2229] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2230] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2231] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2232] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2233] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2234] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2235] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[2236] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[2237] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[2238] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[2239] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[2240] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[2241] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[2242] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[2243] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[2244] open  {B} : StarkWire.BatchProof
[2245] open  {bv} : Aiur.SourceValue MultiStark.F
[2246] open  {found} : Aiur.SourceValue MultiStark.F
[2247] open  checked : Refine.Aggr.FixedBatch.check s = true
[2248] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[2249] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[2250] open  rep : Refine.RepBatch h B bv
[2251] open  ok : Refine.ProofDes.BatchProofOk 1 B
[2252] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[2253] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[2254] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[2255] open  {cb} : ByteArray
[2256] open  key : WireBridge.FixedChild.checkKey kb = true
[2257] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2258] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[2259] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[2260] open  {pb} : ByteArray
[2261] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[2262] open  {dv} : Aiur.SourceValue MultiStark.F
[2263] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[2264] open (local)  name : String
[2265] open (local)  a : name ∈ Refine.retainedNames
[2266] open (local)  X : StarkWire.U64ListList
[2267] open (local)  a : Refine.RepU64ListList t X found
[2268] open  {d} : Refine.Aggr.B2M16.Addr64
[2269] open  {key} : Aiur.SourceValue MultiStark.F
[2270] open  {da} : Aiur.SourceValue MultiStark.F
[2271] open  {ad} : Aiur.SourceValue MultiStark.F
[2272] open  {out} : Aiur.SourceValue MultiStark.F
[2273] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[2274] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[2275] open  index : Refine.Canon idx
[2276] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[2277] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[2278] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[2279] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2280] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[2281] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[2282] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[2283] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[2284] open (local)  a : kb.size < 2 ^ 40
[2285] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[2286] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[2287] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[2288] open  klen : kb.size < 2 ^ 40
[2289] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[2290] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[2291] open  {spec} : Aiur.SourceValue MultiStark.F
[2292] open  {binding} : Aiur.SourceValue MultiStark.F
[2293] open  {cert} : Aiur.SourceValue MultiStark.F
[2294] open  ok : Refine.Aggr.FixedBinding.check s = true
[2295] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[2296] open  {od} : Aiur.SourceValue MultiStark.F
[2297] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[2298] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[2299] open  {kind} : Aiur.SourceValue MultiStark.F
[2300] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[2301] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[2302] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[2303] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[2304] open  valid : WireBridge.FixedChild.checkKey kb = true
[2305] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[2306] open  {hv} : Aiur.SourceValue MultiStark.F
[2307] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[2308] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[2309] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2310] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[2311] open  hh : Refine.RepShardHeaderList h B.headers hv
[2312] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[2313] open  ok : Refine.Aggr.FixedChallenge.check s = true
[2314] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[2315] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[2316] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[2317] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[2318] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[2319] open  {mv} : Aiur.SourceValue MultiStark.F
[2320] open  {nv} : Aiur.SourceValue MultiStark.F
[2321] open  {z} : Aiur.SourceValue MultiStark.F
[2322] open  {l} : Aiur.SourceValue MultiStark.F
[2323] open  {f} : Aiur.SourceValue MultiStark.F
[2324] open  {input} : Aiur.SourceValue MultiStark.F
[2325] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2326] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[2327] open  sample : Refine.Lenient.SampleBound 64 calls
[2328] open  hm : Refine.RepBatchMessageList h B.messages mv
[2329] open  hn : Refine.RepOpenedRound h B.pinned nv
[2330] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[2331] open  {NA} : ℕ
[2332] open  {NV} : ℕ
[2333] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2334] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2335] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[2336] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[2337] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[2338] open  {dA} : Cryptix.CertiFRI.P3.Digest
[2339] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2340] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[2341] open  hrA : kA.preprocessedCommit = some #[d₀]
[2342] open  hwA : kA.wireOk = true
[2343] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[2344] open  hkey : node.1 = vkA
[2345] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[2346] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[2347] open  hne : dA ≠ d₀
[2348] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[2349] open  {ad} : StarkWire.Digest32Words
[2350] open  {od} : StarkWire.Digest32Words
[2351] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[2352] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[2353] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[2354] open  hrV : kV.preprocessedCommit = some #[rootV]
[2355] open  hidxV : ap.verifyIdx = idxV
[2356] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[2357] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2358] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[2359] open  {idxA} : ℕ
[2360] open  hrA : kA.preprocessedCommit = some #[rootA]
[2361] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[2362] open  hidxA : ap.aggrIdx = idxA
[2363] open  hkSize : vkA.size < 2 ^ 40
[2364] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[2365] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[2366] open (local)  a : node.2.2.size < 2 ^ 40
[2367] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2368] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[2369] open  hsize : node.2.2.size < 2 ^ 40
[2370] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[2371] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[2372] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[2373] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[2374] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[2375] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[2376] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2377] open  {n} : Aiur.Heap MultiStark.F
[2378] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2379] open  {v} : Aiur.SourceValue MultiStark.F
[2380] open  {a} : Aiur.Heap MultiStark.F
[2381] open  {b} : Aiur.Heap MultiStark.F
[2382] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2383] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2384] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2385] open  claims : Refine.Aggr.FixedClaims.check s = true
[2386] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[2387] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[2388] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[2389] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[2390] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[2391] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[2392] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[2393] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[2394] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[2395] open  {sys} : Aiur.SourceValue MultiStark.F
[2396] open  {allowed} : Aiur.SourceValue MultiStark.F
[2397] open  {unit} : Aiur.SourceValue MultiStark.F
[2398] open  {mid} : Aiur.Heap MultiStark.F
[2399] open  {child} : Aiur.Heap MultiStark.F
[2400] open  {d} : Aiur.Heap MultiStark.F
[2401] open  {e} : Aiur.Heap MultiStark.F
[2402] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2403] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2404] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2405] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2406] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[2407] open  idx : Refine.Canon ap.aggrIdx
[2408] open  adOk : Refine.Aggr.WordsCanon ad
[2409] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[2410] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[2411] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[2412] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[2413] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[2414] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[2415] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[2416] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[2417] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[2418] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[2419] open  sample : Refine.Lenient.SampleBound 64 childCalls
[2420] open (local)  a : pb.size < 2 ^ 40
[2421] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[2422] open  ok : Refine.Aggr.FixedComp.check s = true
[2423] open  steps : Refine.Aggr.FixedComp.Steps s
[2424] open  {c} : StarkWire.SysCircuit
[2425] open  {row} : Array ℕ
[2426] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[2427] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[2428] open  hw : Refine.StarkVerifier.CircuitWf c
[2429] open  {ctx} : CompressWrapPure.EvalCtx
[2430] open  {lch} : StarkWire.ExtGl
[2431] open  {fch} : StarkWire.ExtGl
[2432] open  {accp} : StarkWire.ExtGl
[2433] open  {naccp} : StarkWire.ExtGl
[2434] open  {alpha} : StarkWire.ExtGl
[2435] open  {inorm} : ℕ
[2436] open  {vm} : Aiur.SourceValue MultiStark.F
[2437] open  {vmn} : Aiur.SourceValue MultiStark.F
[2438] open  {vp} : Aiur.SourceValue MultiStark.F
[2439] open  {vpn} : Aiur.SourceValue MultiStark.F
[2440] open  {vs2} : Aiur.SourceValue MultiStark.F
[2441] open  {vs2n} : Aiur.SourceValue MultiStark.F
[2442] open  {vpub} : Aiur.SourceValue MultiStark.F
[2443] open  {vf} : Aiur.SourceValue MultiStark.F
[2444] open  {vl} : Aiur.SourceValue MultiStark.F
[2445] open  {vt} : Aiur.SourceValue MultiStark.F
[2446] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[2447] open  hfch : Refine.ExtOk fch
[2448] open  halpha : Refine.ExtOk alpha
[2449] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[2450] open  code : Refine.Aggr.FixedDispatch.check s = true
[2451] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[2452] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[2453] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[2454] open  args : Refine.FieldArgsBounded cs Refine.callBound
[2455] open  sample : Refine.Lenient.SampleBound 64 cs
[2456] open  {blob} : List UInt8
[2457] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[2458] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[2459] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[2460] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2461] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2462] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[2463] open  hfalse : ¬ExtStmt od
[2464] open (local)  kind : Bool
[2465] open (local)  d : StarkWire.Digest32Words
[2466] open  {shape} : ℕ
[2467] open  hlo : 2 ≤ shape
[2468] open  hhi : shape ≤ 9
[2469] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[2470] open  ok : Refine.Aggr.FixedEntry.check s = true
[2471] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[2472] open  {base} : ℕ
[2473] open  {ns} : StarkWire.SysNodeList
[2474] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[2475] open  ok : Refine.Aggr.FixedEval.check s = true
[2476] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[2477] open  {f} : ℕ
[2478] open  hi : i < StarkWire.sysNodeListLen ns
[2479] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[2480] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[2481] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[2482] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2483] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[2484] open  samples : Refine.Lenient.SampleBound 64 cs
[2485] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[2486] open (local)  a : Refine.Lenient.SampleBound 64 vc
[2487] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[2488] open  {start} : ℕ
[2489] open  {args} : StarkWire.NatList
[2490] open  {gv} : CompressWrapPure.ExtTriple
[2491] open  {vg0} : Aiur.SourceValue MultiStark.F
[2492] open  {vg1} : Aiur.SourceValue MultiStark.F
[2493] open  {vg2} : Aiur.SourceValue MultiStark.F
[2494] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[2495] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[2496] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[2497] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[2498] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[2499] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[2500] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[2501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[2502] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[2503] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[2504] open  hb : base < 2 ^ 32
[2505] open  hi : Refine.Canon i
[2506] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2507] open  {a} : Refine.Aggr.B2M16.Addr64
[2508] open  {expected} : Refine.Aggr.B2M16.Addr64
[2509] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[2510] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[2511] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[2512] open  {tl} : StarkWire.U64List
[2513] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[2514] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[2515] open  {aA} : Refine.Aggr.B2M16.Addr64
[2516] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[2517] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[2518] open  {lcount} : ℕ
[2519] open  {k} : ℕ
[2520] open  {inj} : CompressWrapPure.ExtTriple
[2521] open  {bv} : CompressWrapPure.ExtTriple
[2522] open  ok : Refine.Aggr.FixedLogup.check s = true
[2523] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[2524] open  hlc : lcount < 2 ^ 16
[2525] open  hk1 : 1 ≤ k
[2526] open  hk : k ≤ 8
[2527] open  hgv : Refine.StarkVerifier.TripOk gv
[2528] open  lks : StarkWire.SysLookupList
[2529] open  {acc} : StarkWire.ExtGl
[2530] open  {g} : ℕ
[2531] open  {rem} : ℕ
[2532] open  {p0} : StarkWire.ExtGl
[2533] open  {p1} : StarkWire.ExtGl
[2534] open  {p2} : StarkWire.ExtGl
[2535] open  {r0} : StarkWire.ExtGl
[2536] open  {r1} : StarkWire.ExtGl
[2537] open  {r2} : StarkWire.ExtGl
[2538] open  hacc : Refine.ExtOk acc
[2539] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[2540] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[2541] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[2542] open  hg : g ≤ j
[2543] open  hr1 : 1 ≤ rem
[2544] open  hrk : rem ≤ k
[2545] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[2546] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[2547] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2548] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[2549] open  hi : i < tbl.circuits.size
[2550] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[2551] open  {base} : Aiur.SourceValue MultiStark.F
[2552] open  {zeros} : Aiur.SourceValue MultiStark.F
[2553] open  {nzeros} : Aiur.SourceValue MultiStark.F
[2554] open  {md} : Aiur.SourceValue MultiStark.F
[2555] open  {lookup} : Aiur.SourceValue MultiStark.F
[2556] open  {nlk} : Aiur.SourceValue MultiStark.F
[2557] open  {k} : Aiur.SourceValue MultiStark.F
[2558] open  {mw} : Aiur.SourceValue MultiStark.F
[2559] open  {pw} : Aiur.SourceValue MultiStark.F
[2560] open  {ph} : Aiur.SourceValue MultiStark.F
[2561] open  {s2w} : Aiur.SourceValue MultiStark.F
[2562] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[2563] open  atCircuit : C.toL[i]? = some c
[2564] open  p0 : Aiur.projectValue out 0 = Except.ok base
[2565] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[2566] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[2567] open  p4 : Aiur.projectValue out 4 = Except.ok md
[2568] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[2569] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[2570] open  p7 : Aiur.projectValue out 7 = Except.ok k
[2571] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[2572] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[2573] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[2574] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[2575] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[2576] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[2577] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[2578] open  a : i < StarkWire.sysNodeListLen ns
[2579] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[2580] open  {S} : StarkWire.SysKey
[2581] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[2582] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[2583] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[2584] open  {ids} : StarkWire.NatList
[2585] open  {circs} : StarkWire.SysCircuitList
[2586] open  {pis} : StarkWire.OptIdxList
[2587] open  {lds} : StarkWire.NatList
[2588] open  {accs} : StarkWire.ExtGlList
[2589] open  {s1} : StarkWire.OpenedRound
[2590] open  {s2} : StarkWire.OpenedRound
[2591] open  {q} : StarkWire.OpenedRound
[2592] open  {po} : StarkWire.PreprocessedOpt
[2593] open  {zeta} : StarkWire.ExtGl
[2594] open  {vc} : Aiur.SourceValue MultiStark.F
[2595] open  {va} : Aiur.SourceValue MultiStark.F
[2596] open  {v1} : Aiur.SourceValue MultiStark.F
[2597] open  {v2} : Aiur.SourceValue MultiStark.F
[2598] open  {vpo} : Aiur.SourceValue MultiStark.F
[2599] open  {vq} : Aiur.SourceValue MultiStark.F
[2600] open  {vaccp} : Aiur.SourceValue MultiStark.F
[2601] open  {vlch} : Aiur.SourceValue MultiStark.F
[2602] open  {vfch} : Aiur.SourceValue MultiStark.F
[2603] open  {valpha} : Aiur.SourceValue MultiStark.F
[2604] open  {vzeta} : Aiur.SourceValue MultiStark.F
[2605] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[2606] open  _hc : Refine.RepNatList h ids vc
[2607] open  _hp : Refine.RepOptIdxList h pis vp
[2608] open  _hl : Refine.RepNatList h lds vl
[2609] open  _ha : Refine.RepExtList h accs va
[2610] open  _h1 : Refine.RepOpenedRound h s1 v1
[2611] open  _h2 : Refine.RepOpenedRound h s2 v2
[2612] open  _hpo : Refine.RepPrepOpt h po vpo
[2613] open  _hq : Refine.RepOpenedRound h q vq
[2614] open  _haccp : Refine.RepExt h accp vaccp
[2615] open  _hlch : Refine.RepExt h lch vlch
[2616] open  _hfch : Refine.RepExt h fch vfch
[2617] open  _halpha : Refine.RepExt h alpha valpha
[2618] open  _hzeta : Refine.RepExt h zeta vzeta
[2619] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[2620] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[2621] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[2622] open  {lk} : Aiur.SourceValue MultiStark.F
[2623] open  {rk} : Aiur.SourceValue MultiStark.F
[2624] open  ok : Refine.Aggr.FixedPair.check s = true
[2625] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2626] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[2627] open  {out} : StarkWire.Digest32Words
[2628] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[2629] open (local)  a : child = Refine.Aggr.wordsV d
[2630] open (local)  a : Refine.Aggr.WordsCanon d
[2631] open (local)  a : Refine.Aggr.WordsCanon out
[2632] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2633] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[2634] open  vi : Refine.Canon ap.verifyIdx
[2635] open  ai : Refine.Canon ap.aggrIdx
[2636] open  auth : Refine.Aggr.WordsCanon ad
[2637] open  recursive : Bool
[2638] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[2639] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[2640] open  hc : c.QueryBound Q
[2641] open  code : Refine.Aggr.FixedParent.check s = true
[2642] open  output : Refine.Aggr.WordsCanon od
[2643] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[2644] open (local)  a : shape < 10
[2645] open (local)  a : 10 ≤ shape
[2646] open (local)  a : shape ≤ 12
[2647] open (local)  a : 13 ≤ shape
[2648] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[2649] open  samples : Refine.Aggr.FixedSamples.check cs = true
[2650] open  {H} : StarkWire.ShardHeaderList
[2651] open  {P} : StarkWire.OpenedRound
[2652] open  {pv} : Aiur.SourceValue MultiStark.F
[2653] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[2654] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[2655] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[2656] open  hP : Refine.StarkVerifier.RepRound h P pv
[2657] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[2658] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[2659] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[2660] open  {pins} : StarkWire.ExtGlListList
[2661] open  a : Refine.RepNatList h A av
[2662] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[2663] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2664] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[2665] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[2666] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[2667] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[2668] open  valid : Refine.ProofDes.BatchProofOk 1 B
[2669] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[2670] open  {c} : StarkWire.DigestBytesList
[2671] open  ok : Refine.Aggr.FixedPrep.check s c = true
[2672] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[2673] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[2674] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[2675] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2676] open  {vk} : Refine.Aggr.B2M16.Addr64
[2677] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[2678] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[2679] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[2680] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[2681] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[2682] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[2683] open  {out} : StarkWire.ByteList
[2684] open  {pb} : StarkWire.ByteList
[2685] open  {pre} : Refine.Range.Preamble
[2686] open  {c} : Aiur.Heap MultiStark.F
[2687] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[2688] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[2689] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[2690] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2691] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[2692] open  hh : Refine.RepShardHeaderList b pre.headers hv
[2693] open  hm : Refine.RepBatchMessageList b pre.messages mv
[2694] open  hp : Refine.RepOpenedRound b pre.pinned pv
[2695] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[2696] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[2697] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[2698] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[2699] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[2700] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[2701] open (local)  {l} : StarkWire.ByteList
[2702] open (local)  {r} : StarkWire.ByteList
[2703] open (local)  {ls} : List StarkWire.ByteList
[2704] open (local)  {rs} : List StarkWire.ByteList
[2705] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[2706] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[2707] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[2708] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[2709] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[2710] open  {bytes} : List StarkWire.ByteList
[2711] open  {xs} : List StarkWire.ByteList
[2712] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2713] open  nc : ¬Refine.Range.Collision64 xs
[2714] open  sub : bytes ⊆ xs
[2715] open (local)  {pb} : StarkWire.ByteList
[2716] open (local)  {pre} : Refine.Range.Preamble
[2717] open (local)  a : pb ∈ xs
[2718] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[2719] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[2720] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[2721] open (local)  {out} : StarkWire.ByteList
[2722] open (local)  {bytes} : List StarkWire.ByteList
[2723] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[2724] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[2725] open  {c} : StarkWire.U64List
[2726] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[2727] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[2728] open  width : StarkWire.u64ListLen c = 18
[2729] open  channel : AggregatePure.aggrClaimField c 0 = 1
[2730] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[2731] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[2732] open  ok : Refine.Aggr.FixedRomPull.check s = true
[2733] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[2734] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[2735] open  baseOk : base < 2 ^ 32
[2736] open  canon : Refine.Canon i
[2737] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2738] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[2739] open  hit : tbl.circuits[i]? = some row
[2740] open  {zs} : StarkWire.NatList
[2741] open  ok : Refine.Aggr.FixedRoots.check s = true
[2742] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[2743] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[2744] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[2745] open  hacc : Refine.RepExt h acc va
[2746] open  halpha : Refine.RepExt h alpha valpha
[2747] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[2748] open  ok : Refine.Aggr.FixedSamples.check cs = true
[2749] open  {st} : CompressWrapPure.ChallengerState
[2750] open  {ip} : Aiur.SourceValue MultiStark.F
[2751] open  {op} : Aiur.SourceValue MultiStark.F
[2752] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2753] open  a : ∀ c ∈ cs', c ∈ cs
[2754] open  a : Refine.Transcript.ChRep h st ip op
[2755] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[2756] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[2757] open (local)  a : j < k
[2758] open (local)  a : j ≤ k
[2759] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[2760] open  {hd} : StarkWire.ShardHeader
[2761] open  {shard} : ℕ
[2762] open  {q} : StarkWire.ShardProof
[2763] open  {inp} : StarkWire.ByteList
[2764] open  {z0} : StarkWire.ExtGl
[2765] open  {qv} : Aiur.SourceValue MultiStark.F
[2766] open  {iv} : Aiur.SourceValue MultiStark.F
[2767] open  {lv} : Aiur.SourceValue MultiStark.F
[2768] open  {fv} : Aiur.SourceValue MultiStark.F
[2769] open  {zv} : Aiur.SourceValue MultiStark.F
[2770] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[2771] open  ood : Refine.Aggr.FixedShard.Ood s S
[2772] open  hSok : Refine.StarkVerifier.SysOk S
[2773] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[2774] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[2775] open  hHd : Refine.RepShardHeader h hd hv
[2776] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[2777] open  hShard : shard < 2 ^ 32
[2778] open  hQ : Refine.RepProof h q qv
[2779] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[2780] open  hInp : Refine.RepBytes h inp iv
[2781] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[2782] open  hLch : Refine.RepExt h lch lv
[2783] open  hFch : Refine.RepExt h fch fv
[2784] open  hZ0 : Refine.RepExt h z0 zv
[2785] open  hPins : Refine.RepExtListList h pins nv
[2786] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2787] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[2788] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[2789] open  hb : Refine.StarkVerifier.Bounded cs
[2790] open  hsamp : Refine.Lenient.SampleBound fuel cs
[2791] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[2792] open  {acc} : Aiur.SourceValue MultiStark.F
[2793] open  a : calls ⊆ cs
[2794] open  a : Refine.RepShardHeaderList h B.headers hv
[2795] open  a : Refine.RepProofList h B.proofs pv
[2796] open  a : Refine.RepOpenedRound h B.pinned nv
[2797] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[2798] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[2799] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[2800] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[2801] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[2802] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[2803] open  {active} : StarkWire.SysCircuitList
[2804] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[2805] open  ha : Refine.RepNatList h ids idv
[2806] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[2807] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[2808] open  hp : Refine.RepExtListList h pins pv
[2809] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2810] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[2811] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[2812] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[2813] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2814] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[2815] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2816] open (local)  a : cs ∈ traces
[2817] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[2818] open (local)  a : rn ∈ recNodes
[2819] open (local)  a : rn.2.2.size < 2 ^ 40
[2820] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[2821] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2822] open (local)  a : cs ∈ sum.traces
[2823] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[2824] open (local)  a : lf ∈ sum.leaves
[2825] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[2826] open (local)  a : rn ∈ sum.recNodes
[2827] open (local)  ex : StarkWire.Digest32Words
[2828] open (local)  a : ex ∈ sum.externals
[2829] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[2830] open  hsome : read n = some step
[2831] open  hne : step.od ≠ od
[2832] open  hnone : read n = none
[2833] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[2834] open  vkA : ByteArray
[2835] open  blob : List UInt8
[2836] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[2837] open  od : StarkWire.Digest32Words
[2838] open  hread : read n = some step
[2839] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[2840] open  hod : step.od = od
[2841] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[2842] open (local)  a : blob' = blob
[2843] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[2844] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[2845] open (local)  a : nL.1 = vkA
[2846] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[2847] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[2848] open (local)  a : nR.1 = vkA
[2849] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[2850] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[2851] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[2852] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[2853] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[2854] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[2855] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[2856] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[2857] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[2858] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[2859] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[2860] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[2861] open  {d} : Ix.Cert.IxVMBridge.Digest8
[2862] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor8 idxV d node.2.1
[2863] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[2864] open  {cd} : StarkWire.Digest32Words
[2865] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[2866] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[2867] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2868] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[2869] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[2870] open  hs : kA.toPinnedSystem = some sysA
[2871] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[2872] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[2873] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[2874] open (local)  a : c ∈ cs
[2875] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2876] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[2877] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[2878] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[2879] open  {P} : Cryptix.CertiFRI.Stark.Profile
[2880] open  {balance} : Bool
[2881] open  {plain} : Bool
[2882] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[2883] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2884] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[2885] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[2886] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2887] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[2888] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[2889] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2890] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[2891] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[2892] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[2893] open  a : i < 65536
[2894] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[2895] open  a : Refine.RepShardHeader h hd hv
[2896] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[2897] open  a : Refine.RepProof h q pv
[2898] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[2899] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[2900] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[2901] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[2902] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[2903] open  a : Refine.RepExtListList h pins nv
[2904] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[2905] open  ok : Refine.Aggr.FixedWeights.check s = true
[2906] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[2907] open  count : Refine.Canon tbl.circuits.size
[2908] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[2909] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[2910] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[2911] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[2912] open  {maxDepth} : ℕ
[2913] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[2914] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[2915] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[2916] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[2917] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[2918] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[2919] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[2920] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[2921] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[2922] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[2923] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2924] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2925] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[2926] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[2927] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[2928] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[2929] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2930] open (local)  {ap} : AggregatePure.AllowedParams
[2931] open (local)  {w} : AggregatePure.ChildProofWitness
[2932] open (local)  {dig} : StarkWire.Digest32Words
[2933] open (local)  a : AggregateSpec.TreeUsesChild t w
[2934] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[2935] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[2936] open  {blob} : ByteArray
[2937] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[2938] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[2939] open  {allow} : StarkWire.ByteList
[2940] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[2941] open  canonical : CompressWrapSpec.ValidBytes allow
[2942] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[2943] open  {LeafConcl} : Ix.Cert.IxVMBridge.Digest8 → Prop
[2944] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2945] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[2946] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2947] open  {ko} : Cryptix.CertiFRI.P3.Digest
[2948] open  {cp} : ByteArray × ByteArray
[2949] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[2950] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[2951] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[2952] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[2953] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[2954] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[2955] open (local)  a : cb.size < 2 ^ 35
[2956] open (local)  a : n.2.1.size < 2 ^ 35
[2957] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2958] open  {entryA} : String
[2959] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[2960] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2961] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[2962] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[2963] open  {pkgBytesV} : ByteArray
[2964] open  {srcBytesV} : ByteArray
[2965] open  {pinnedPkgV} : ByteArray
[2966] open  {pinnedVkV} : ByteArray
[2967] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[2968] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[2969] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[2970] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[2971] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[2972] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[2973] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2974] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[2975] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[2976] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[2977] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[2978] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[2979] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[2980] open (local)  {tbl} : List ByteArray
[2981] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2982] open (local)  t : AggregatePure.AggrTreeWitness
[2983] open (local)  a : t.rootStep = w
[2984] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[2985] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[2986] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[2987] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2988] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[2989] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2990] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[2991] open (local)  dd : Ix.Cert.IxVMBridge.Digest16
[2992] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[2993] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2994] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[2995] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2996] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[2997] open (local)  tbl : List ByteArray
[2998] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[2999] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[3000] open (local)  refClaim : ByteArray
[3001] open (local)  refRoleBytes : ByteArray
[3002] open (local)  refConstBytes : ByteArray
[3003] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[3004] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[3005] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[3006] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3007] open  view : IxVM.Refinement.View
[3008] open  hashedBlobs : List ByteArray
[3009] open  refs : List ByteArray
[3010] open  b₀ : Address
[3011] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3012] open  Dep : Address → Address → Prop
[3013] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3014] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3015] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[3016] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[3017] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[3018] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3019] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3020] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[3021] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[3022] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[3023] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3024] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3025] open  {ap} : AggregatePure.AllowedParams
[3026] open  {root} : Cryptix.CertiFRI.P3.Digest
[3027] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[3028] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[3029] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[3030] open  hr : k.preprocessedCommit = some #[root]
[3031] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3032] open (local)  a : kind = 1
[3033] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[3034] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3035] open  {s} : AggregatePure.AggrStepWitness
[3036] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[3037] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3038] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[3039] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3040] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3041] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[3042] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3043] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[3044] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3045] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[3046] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3047] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[3048] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[3049] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3050] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[3051] open (local)  s : AggregatePure.AggrStepWitness
[3052] open (local)  a : raw m = some s
[3053] open (local)  idxV : ℕ
[3054] open (local)  blob : ByteArray
[3055] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[3056] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[3057] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[3058] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[3059] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[3060] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[3061] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[3062] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[3063] open  LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop
[3064] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d pre → LeafConcl d
[3065] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[3066] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[3067] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[3068] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[3069] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[3070] open  {κ} : ℕ → ℕ → ℝ
[3071] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[3072] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[3073] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3074] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[3075] open  {W} : ι → ℕ
[3076] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[3077] open  hcl : Class A adv root
[3078] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[3079] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3080] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[3081] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[3082] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[3083] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3084] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3085] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3086] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3087] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3088] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[3089] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[3090] open  {pkgBytesF} : ByteArray
[3091] open  {srcBytesF} : ByteArray
[3092] open  {pinnedPkgF} : ByteArray
[3093] open  {pinnedVkF} : ByteArray
[3094] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[3095] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[3096] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[3097] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3098] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3099] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3100] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3101] open  hsysO : keyO.toSystem = some sysO
[3102] open  hckO : keyO.check = true
[3103] open  hwO : keyO.wireOk = true
[3104] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3105] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[3106] open  {vkBytesO} : ByteArray
[3107] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3108] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3109] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[3110] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[3111] open  hsrcO : LO.base.source = prepO.environment.source
[3112] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[3113] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[3114] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[3115] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[3116] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[3117] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[3118] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[3119] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[3120] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3121] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3122] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[3123] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[3124] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3125] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3126] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[3127] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3128] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3129] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3130] open (local)  WI : Bool → ℕ
[3131] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3132] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3133] open  vkDigest : Address
[3134] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3135] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3136] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[3137] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3138] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[3139] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3140] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[3141] open (local)  i : Fin 7
[3142] open (local)  i : Fin (7 + 1)
[3143] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3144] open (local)  WO : ℕ
[3145] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3146] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3147] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3148] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3149] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3150] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3151] open  {NS} : ℕ
[3152] open  hS : setup.QueryBound NS
[3153] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[3154] open  root : K × A → Node
[3155] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[3156] open  hcol : Refine.Range.Collision64 xs
[3157] open (local)  a : lf.2.2.2.size < 2 ^ 40
[3158] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV lf.2
[3159] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[3160] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[3161] open  hlen : cb.size < 2 ^ 35
[3162] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3163] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[3164] open  {leafOd} : StarkWire.Digest32Words
[3165] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[3166] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[3167] open  hfit : leafNode.2.2.size < 2 ^ 40
[3168] open  hknow : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV leafNode
[3169] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[3170] open (local)  a : (read m).isSome = true
[3171] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[3172] open (local)  {d} : ℕ
[3173] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[3174] open (local)  {od} : StarkWire.Digest32Words
[3175] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3176] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[3177] open  {bytesV} : ByteArray
[3178] open  {equationsV} : Json
[3179] open  {rootsV} : List String
[3180] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[3181] open  {limitsV} : Ix.Kernel.Admission.Limits
[3182] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[3183] open  {frV} : IxCC.AiurBackend.Driver.Front
[3184] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[3185] open  {envV?} : Option IxCC.Ixon.V3.Env
[3186] open  {rootIdxV} : ℕ
[3187] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[3188] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[3189] open  {fuelEraseV} : Bool
[3190] open  {fuelEraseMinV} : ℕ
[3191] open  {deadFieldEraseV} : Bool
[3192] open  {constFoldV} : Bool
[3193] open  {partialEvalTargetedV} : Bool
[3194] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[3195] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[3196] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[3197] open  {manifestRootV} : IxCC.Src.CId
[3198] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[3199] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[3200] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[3201] open  {bindSlopeV} : ℕ
[3202] open  {bindSlackV} : ℕ
[3203] open  {maxDepthV} : ℕ
[3204] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[3205] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[3206] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[3207] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[3208] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[3209] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3210] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[3211] open  hsysA : kA.toPinnedSystem = some sysA
[3212] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[3213] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[3214] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[3215] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[3216] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[3217] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[3218] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[3219] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[3220] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[3221] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[3222] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3223] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[3224] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[3225] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[3226] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[3227] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[3228] open (local)  {fslots} : ℕ
[3229] open (local)  {slots} : ℕ
[3230] open (local)  {width} : ℕ
[3231] open (local)  _hfslots : 32 ≤ fslots
[3232] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[3233] open (local)  _hwidth : 32 ≤ width
[3234] open (local)  {W_aux} : Type
[3235] open (local)  [inst] : Fintype W_aux
[3236] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3237] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3238] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3239] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[3240] open (local)  {Q} : ℕ
[3241] open (local)  {NvF} : ℕ
[3242] open (local)  {NvV} : ℕ
[3243] open (local)  {NvA} : ℕ
[3244] open (local)  {NvO} : ℕ
[3245] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3246] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3247] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3248] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[3249] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[3250] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[3251] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[3252] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[3253] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3254] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3255] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3256] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3257] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3258] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3259] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3260] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[3261] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3262] open (local)  m : ℕ
[3263] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3264] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3265] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3266] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3267] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3268] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3269] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[3270] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[3271] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[3272] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[3273] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[3274] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[3275] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[3276] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[3277] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3278] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3279] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3280] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[3281] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[3282] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3283] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[3284] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3285] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3286] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3287] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3288] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3289] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3290] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3291] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3292] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3293] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3294] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3295] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3296] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3297] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3298] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3299] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3300] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3301] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3302] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3303] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3304] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3305] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3306] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3307] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3308] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3309] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3310] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3311] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[3312] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[3313] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[3314] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[3315] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[3316] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[3317] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[3318] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[3319] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[3320] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[3321] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[3322] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[3323] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[3324] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[3325] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3326] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[3327] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3328] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3329] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3330] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3331] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[3332] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[3333] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3334] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3335] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3336] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3337] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3338] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3339] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3340] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3341] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3342] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[3343] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[3344] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3345] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3346] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3347] open  {rA} : Cryptix.CertiFRI.P3.Digest
[3348] open  hkey : kA.preprocessedCommit = some #[rA]
[3349] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3350] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[3351] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[3352] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[3353] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[3354] open  {a} : Ix.Cert.IxVMBridge.Digest8
[3355] open  {b} : Ix.Cert.IxVMBridge.Digest8
[3356] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[3357] open  hLeaf8 : ∀ {preV : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d preV → LeafConcl d
[3358] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3359] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3360] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3361] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.OuterExtractHolds8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[3362] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[3363] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[3364] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3365] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3366] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3367] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[3368] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[3369] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[3370] open  hwO : keyO.key.wireOk = true
[3371] open  hrwO : keyO.randomizerWidth < 65536
[3372] open  hmlO : keyO.minLogDegree < 65536
[3373] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3374] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[3375] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[3376] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[3377] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3378] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3379] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3380] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[3381] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[3382] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3383] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3384] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[3385] open (local)  a : keyO.toSystem = some sysO
[3386] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3387] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3388] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3389] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3390] open  Vview : IxVM.Refinement.View
[3391] open  seeds : List Address
[3392] open  AxHolds : Address → Address → Prop
[3393] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[3394] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3395] open  LiteralClassOf : Address → Address → Prop
[3396] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[3397] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3398] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[3399] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[3400] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[3401] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[3402] open  shardCount : ℕ → ℕ
[3403] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[3404] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[3405] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[3406] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3407] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[3408] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[3409] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[3410] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3411] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[3412] open  {rejectInactive} : Bool
[3413] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[3414] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[3415] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[3416] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[3417] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[3418] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3419] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[3420] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3421] open  {view} : IxVM.Refinement.View
[3422] open  {hashedBlobs} : List ByteArray
[3423] open  {refs} : List ByteArray
[3424] open  {b₀} : Address
[3425] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3426] open  {Dep} : Address → Address → Prop
[3427] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[3428] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[3429] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3430] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3431] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[3432] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3433] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3434] open  {m} : ℕ
[3435] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3436] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3437] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[3438] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3439] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3440] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3441] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3442] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[3443] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3444] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3445] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3446] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[3447] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[3448] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[3449] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[3450] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3451] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[3452] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3453] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3454] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3455] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3456] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3457] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3458] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3459] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3460] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3461] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[3462] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3463] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3464] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3465] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3466] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3467] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3468] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[3469] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3470] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3471] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3472] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3473] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[3474] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3475] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[3476] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[3477] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3478] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3479] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3480] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3481] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3482] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3483] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3484] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3485] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3486] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3487] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3488] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3489] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3490] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3491] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3492] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3493] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3494] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3495] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[3496] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3497] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3498] open (local)  {Nv} : ℕ
[3499] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[3500] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[3501] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3502] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[3503] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[3504] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[3505] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[3506] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3507] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3508] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3509] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3510] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3511] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[3512] open  {q} : ℕ
[3513] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3514] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3515] open  {δ} : ℝ
[3516] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[3517] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[3518] open  {q'} : ℕ
[3519] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[3520] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3521] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[3522] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3523] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3524] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3525] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3526] open  {budget} : ℕ
[3527] open  {κ} : ℝ
[3528] open  {ε} : ℝ
[3529] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3530] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3531] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[3532] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[3533] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3534] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[3535] open  cost : c.total q ≤ n
[3536] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[3537] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[3538] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[3539] open  loss : δ + ε ≤ κ
[3540] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[3541] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3542] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[3543] open (local)  q' : ℕ
[3544] open (local)  δ : ℝ
[3545] open (local)  a : δ < 1
[3546] open  m : ℕ
[3547] open  hm2 : 2 ≤ m
[3548] open  hdvd : m ∣ 2 ^ 32
[3549] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3550] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[3551] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3552] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[3553] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3554] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[3555] open  queries : n ^ 2 ≤ 2 ^ 125
[3556] open  err : δ < 1 / 512
[3557] open (local)  q : ℕ
[3558] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3559] open  V : Type u_1
[3560] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[3561] open  {args} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[3562] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3563] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[3564] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[3565] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3566] open  fixed : cL.sys.FixedOk
[3567] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[3568] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[3569] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[3570] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[3571] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3572] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[3573] open  cap : n ≤ 2 ^ 64
[3574] open  costL : cL.total Q ≤ n
[3575] open  costO : cO.total Q ≤ n
[3576] open  d : Ix.Cert.IxVMBridge.Digest16
[3577] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3578] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3579] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[3580] open  queries : n ^ 2 ≤ 2 ^ 127
[3581] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[3582] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[3583] open  hsysL : keyL.toPinnedSystem = some cL.sys
[3584] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[3585] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[3586] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[3587] open  cap : n ^ 2 ≤ 2 ^ 123
[3588] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[3589] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[3590] open  queries : n ≤ 2 ^ 61
[3591] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[3592] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3593] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[3594] open  fixed : c.sys.FixedOk
[3595] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[3596] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[3597] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[3598] open  commit : c.sys.fri.commitPowBits ≤ G.width
[3599] open  fit : c.Fits budget
[3600] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3601] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[3602] open  cost : c.total budget ≤ n
[3603] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3604] open  err : κ < 1 / 512
[3605] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[3606] open  cost : c.total Q ≤ n
[3607] open  {tot} : ℝ
[3608] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[3609] open  hsys : key.toPinnedSystem = some c.sys
[3610] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[3611] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[3612] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[3613] open  queries : n ≤ 2 ^ 60
[3614] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[3615] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[3616] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3617] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3618] open  PO : Cryptix.CertiFRI.Stark.Profile
[3619] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[3620] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[3621] open  hwO : kO.wireOk = true
[3622] open  hckO : kO.check = true
[3623] open  hksO : kO.toSystem = some sysO
[3624] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[3625] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[3626] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[3627] open  prepO : Aiur.Modules.Prepared outerProg.prog
[3628] open  hmO : outerProg.Matches prepO
[3629] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[3630] open  hfindO : prepO.find? outerProg.entry = some selO
[3631] open  hresO : selO.resolved.name = outerProg.entry
[3632] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[3633] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[3634] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[3635] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3636] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3637] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3638] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3639] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[3640] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3641] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3642] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3643] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3644] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3645] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3646] open  hwO : kO.key.wireOk = true
[3647] open  hrwO : kO.randomizerWidth < 65536
[3648] open  hmlO : kO.minLogDegree < 65536
[3649] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[3650] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[3651] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[3652] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3653] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3654] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3655] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3656] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3657] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3658] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3659] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3660] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3661] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3662] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[3663] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[3664] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[3665] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3666] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3667] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3668] open (local)  {NvO} : Fin (7 + 1) → ℕ
[3669] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[3670] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[3671] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[3672] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3673] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3674] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[3675] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[3676] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[3677] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[3678] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3679] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3680] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[3681] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[3682] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3683] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[3684] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[3685] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[3686] open  preO : Cryptix.CertiFRI.Stark.Preset
[3687] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[3688] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[3689] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[3690] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[3691] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3692] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[3693] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3694] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3695] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3696] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3697] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3698] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3699] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[3700] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[3701] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[3702] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3703] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3704] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[3705] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3706] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3707] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[3708] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3709] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3710] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3711] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3712] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3713] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3714] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3715] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3716] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[3717] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) t
[3718] open  {path} : List ℕ
[3719] open  found : t.atPath path = some (Ix.Cert.Aggr.V7Child.ReceiptTree.leaf claim env)
[3720] open (local)  a : a ∈ o.rom.entries
[3721] open (local)  a : b ∈ o.rom.entries
[3722] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base
[3723] open  mem : (claim, env) ∈ t.leaves
[3724] open (local)  i : Ix.Cert.Aggr.V7Child.EntryIndex
[3725] open (local)  d : Ix.Cert.IxVMBridge.Digest16
[3726] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[3727] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest claim) refClaim refRoleBytes refConstBytes rt falseAddr
[3728] open  checked : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[3729] open (local)  p : List ℕ
[3730] open (local)  x : Ix.Cert.Aggr.V7Child.ReceiptTree
[3731] open (local)  a : t.atPath p = some x
[3732] open (local)  mode : Bool
[3733] open (local)  wire : ByteArray
[3734] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[3735] open (local)  c : Ix.Claim
[3736] open (local)  e : ByteArray
[3737] open (local)  a : (c, e) ∈ t.leaves
[3738] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) c)
[3739] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaim refRoleBytes refConstBytes rt falseAddr
[3740] open (local)  b : Ix.Claim
[3741] open (local)  eb : ByteArray
[3742] open (local)  a : Ix.Claim
[3743] open (local)  ea : ByteArray
[3744] open (local)  a : (b, eb) ∈ t.leaves
[3745] open (local)  a : (a, ea) ∈ t.leaves
[3746] open (local)  pB : IxCCAiur.IxVM.VerifyParams
[3747] open (local)  pA : IxCCAiur.IxVM.VerifyParams
[3748] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB
[3749] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pA
[3750] open (local)  a : IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1
[3751] open (local)  a : IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1
[3752] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[3753] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[3754] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pA.claim
[3755] open (local)  a : (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).rest).rest).addr = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).rest).bindingAddr
[3756] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pB.claim
[3757] open (local)  a : Ix.Kernel.Binding.roleSpecKindNat r = 5
[3758] open (local)  k : Ix.Kernel.Key Ix.Kernel.Mode.anon
[3759] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[3760] open (local)  a : c ∈ env.consts
[3761] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[3762] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[3763] open (local)  hint : Ix.Kernel.ReducibilityHint
[3764] open (local)  a : c = Ix.Kernel.ConstantInfo.defnInfo cv value hint
[3765] open (local)  mI : ℕ
[3766] open (local)  rP : ℕ
[3767] open (local)  rules : List (Ix.Kernel.RecRule Ix.Kernel.Mode.anon)
[3768] open (local)  a : c = Ix.Kernel.ConstantInfo.recInfo cv mI rP rules
[3769] open (local)  r : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[3770] open (local)  a : r ∈ rules
[3771] open (local)  lvls : List Ix.Kernel.Level
[3772] open (local)  pins : List (Ix.Kernel.Expr Ix.Kernel.Mode.anon)
[3773] open (local)  a : r.fire = Ix.Kernel.RecRuleFire.nested lvls pins
[3774] open (local)  l : Ix.Kernel.Level
[3775] open (local)  a : l ∈ lvls
[3776] open (local)  pin : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[3777] open (local)  a : pin ∈ pins
[3778] open (local)  tbl : Ix.Kernel.ProjTable Ix.Kernel.Mode.anon
[3779] open (local)  a : c = Ix.Kernel.ConstantInfo.projInfo tbl
[3780] open (local)  b : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[3781] open (local)  a : tbl.bodies[i]? = some b
[3782] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[3783] open (local)  a : c = Ix.Kernel.ConstantInfo.indInfo cv caps
[3784] open (local)  a : caps.unitlike = true
[3785] open (local)  a : caps.eta = true
[3786] open (local)  rl : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[3787] open (local)  a : rl ∈ rules
[3788] open (local)  c : Ix.Kernel.Key Ix.Kernel.Mode.anon
[3789] open (local)  a : c ∈ Ix.Kernel.natOpNames ∨ c ∈ Ix.Kernel.natDivModNames
[3790] open (local)  a : Ix.Kernel.natOpStored env c = true
[3791] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[3792] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[3793] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[3794] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[3795] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[3796] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[3797] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[3798] open (local)  a : env.find? n = some ci
[3799] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[3800] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[3801] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[3802] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[3803] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[3804] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[3805] open (local)  b : IxCCAiur.IxVM.IxonWire.WRoleBinding
[3806] open (local)  a : b ∈ rt.bound
[3807] open (local)  a : IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled b.roleIdx = false
[3808] open (local)  pe : Ix.Kernel.PrimEnable
[3809] open (local)  a : pe.int = true
[3810] open (local)  a : pe.bitVec = true
[3811] open (local)  a : pe.str = true
[3812] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[3813] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[3814] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[3815] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[3816] open (local)  a : c₀ ∈ block
[3817] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pA.claim
[3818] open (local)  a : hdr.validator = 3 ∨ hdr.validator = 4
[3819] open (local)  a : pCtx.hasAxioms = true
[3820] open (local)  X : Ix.Kernel.Env Ix.Kernel.Mode.anon
[3821] open (local)  a : Ix.Kernel.EnvExt envB X
[3822] open (local)  a : ci ∈ envB.consts
[3823] open (local)  a : ci ∈ envT.consts
[3824] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[3825] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[3826] open (local)  a : a ∈ seeds
[3827] open (local)  a : Ix.Kernel.EnvExtThmBlind envB X
[3828] open (local)  refClaimB : ByteArray
[3829] open (local)  refClaimT : ByteArray
[3830] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3831] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3832] open (local)  statement : ByteArray
[3833] open (local)  a : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive statement proof
[3834] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) proof = Except.ok ()
[3835] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[3836] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[3837] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[3838] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[3839] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[3840] open  {extNames} : Fin (m + 1) → String
[3841] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[3842] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3843] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[3844] open  vkDig : Fin (m + 1) → ByteArray
[3845] open  cb : Fin (m + 1) → ByteArray
[3846] open  hvk0 : (vkDig 0).size = 32
[3847] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[3848] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[3849] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[3850] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[3851] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[3852] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[3853] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[3854] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[3855] open (local)  i : Fin (m + 1)
[3856] open  {fuels} : Fin k → ℕ
[3857] open  {extNames} : Fin k → String
[3858] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[3859] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3860] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[3861] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[3862] open  vkDig : Fin k → ByteArray
[3863] open  cb : Fin k → ByteArray
[3864] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[3865] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[3866] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[3867] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[3868] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[3869] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[3870] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[3871] open (local)  i : Fin k
[3872] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3873] open (local)  i : Fin 3
[3874] open (local)  i : Fin (3 + 1)
[3875] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3876] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[3877] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3878] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3879] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3880] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3881] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3882] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[3883] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[3884] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[3885] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[3886] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[3887] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[3888] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3889] open (local)  i : Fin m
[3890] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3891] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[3892] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3893] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3894] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3895] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3896] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3897] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3898] open (local)  WF : ℕ
[3899] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3900] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3901] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3902] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[3903] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3904] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[3905] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3906] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3907] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[3908] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3909] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3910] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[3911] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3912] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3913] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3914] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[3915] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3916] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3917] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3918] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[3919] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3920] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[3921] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3922] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[3923] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[3924] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[3925] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3926] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[3927] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3928] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[3929] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3930] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[3931] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3932] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3933] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[3934] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[3935] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[3936] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[3937] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[3938] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[3939] open  cps : Fin (m + 1) → ByteArray × ByteArray
[3940] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[3941] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[3942] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[3943] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[3944] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap (2 ^ 39) kV sysV TV idxV d pre → LeafConcl d
[3945] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1706
[3946] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[3947] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[3948] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap (2 ^ 39) kA kV sysV TV idxV lf.2
[3949] open  sourceOk : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[3950] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[3951] open  entryRun : r.observed s k
[3952] open  bindingRun : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap rhs
[3953] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) a.role)
[3954] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) refClaim refRoleBytes refConstBytes rt falseAddr
[3955] open (local)  child : Ix.Cert.Aggr.V7Child.ReceiptTree
[3956] open (local)  a : t.atPath p = some child
[3957] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3958] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3959] open  only : t.leaves = [(claim, env)]
[3960] open  layers : ∀ (p : List ℕ) (x : Ix.Cert.Aggr.V7Child.ReceiptTree), t.atPath p = some x → Ix.Cert.Aggr.V7Child.ReceiptTree.Bound s k false x
[3961] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3962] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[3963] open  {W} : Type u_3
[3964] open  {Msg} : Type u_4
[3965] open  {Chal} : ℕ → Type u_5
[3966] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V
[3967] open  p : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[3968] open  context : X × W → A
[3969] open  out : X × W → ByteArray × ByteArray
[3970] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → ∀ (qs : List (X × Y)) (credit : ℕ), Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq i.2 (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) d = some (qs, credit) → ∀ (n : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) n → Refine.EndToEnd.V7CheckedCoverage.InvalidAt s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) p n → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[3971] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → (inspect i).isSome = true
[3972] open  {a} : A
[3973] open  {out} : ByteArray × ByteArray
[3974] open  {bq} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[3975] open  pass : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq db (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root a zk out) d = some (qs, credit)
[3976] open  missing : ¬Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[3977] open  {keys} : Ix.Cert.Aggr.V7Child.WrapKeys
[3978] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑keys.vmIdx = true
[3979] open  pass : Refine.EndToEnd.V7CheckedDirect.ready keys.vmKey = true
[3980] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[3981] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32
[3982] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32 → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[3983] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage k.sys pb.batch.preamble) = some pb.batch.preamble → 1 ≤ pb.batch.proofs.size → pb.batch.proofs.size = pb.batch.preamble.headers.size → (∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (hi : i < pb.batch.proofs.size), (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).shard (Cryptix.CertiFRI.Observation.ext γ :: Cryptix.CertiFRI.Stark.observeNat i :: Cryptix.CertiFRI.Stark.secondMessage pb.batch.proofs[i]) = i) → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey) (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[3984] open  pass : Refine.EndToEnd.V7CheckedDirect.ready vk = true
[3985] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[3986] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → k.sys.fri.numQueries + 1 ≤ slots
[3987] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[3988] open  accepted : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted keys claim env
[3989] open  opened : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[3990] open  read : (X → Option Y) → N → Option T
[3991] open  valid : T → Prop
[3992] open  project : T → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[3993] open  rootOf : X × W → N
[3994] open  labels : ∀ (a : X × W), key (rootOf a) = (zk, Ix.Cert.Aggr.V7Child.PairChild.recursive (out a).1 (out a).2)
[3995] open  readable : ∀ (db : X → Option Y) (n : N), (∀ p ∈ queries n, db p.1 = some p.2) → (read db n).isSome = true
[3996] open  localOk : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → valid w → (project w).output = (key n).2 ∧ List.map key (next i.2 n) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) (key n).1 (project w)
[3997] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → ¬valid w → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[3998] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i
[3999] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[4000] open  h : Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4001] open  same : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive out.1 out.2
[4002] open  hsz : key.size < 2 ^ 64
[4003] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[4004] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[4005] open  key : ByteArray
[4006] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4007] open  hm : Refine.Outer.NarrowCW.Matches prep
[4008] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[4009] open  hsrc : LO.base.source = prep.environment.source
[4010] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[4011] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[4012] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4013] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[4014] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4015] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[4016] open  reserved : Ix.Cert.IxVMBridge.Digest8
[4017] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[4018] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[4019] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4020] open  a : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[4021] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[4022] open (local)  i : Fin 8
[4023] open  {predKey} : ByteArray
[4024] open  hsz : predKey.size < 2 ^ 64
[4025] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4026] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[4027] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4028] open  hsrc : L.base.source = prep.environment.source
[4029] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[4030] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[4031] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[4032] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[4033] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4034] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[4035] open  hname : R.name = sel.resolved.name
[4036] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[4037] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[4038] open  hargs : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[4039] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[4040] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[4041] open  hm : Refine.Outer.NarrowRec.Matches prepared
[4042] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[4043] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[4044] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[4045] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[4046] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[4047] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4048] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[4049] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[4050] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[4051] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[4052] open  h64 : Refine.Lenient.SampleBound 64 calls
[4053] open  cb₀ : ByteArray
[4054] open  hcb₀ : cb₀.size < 2 ^ 35
[4055] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[4056] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4057] open  hm : Refine.Outer.NarrowCW.Matches prepared
[4058] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4059] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[4060] open  vkDig₀ : ByteArray
[4061] open  hvk32 : vkDig₀.size = 32
[4062] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[4063] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4064] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[4065] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[4066] open  {x} : MultiStark.F
[4067] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[4068] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[4069] open  {ms} : StarkWire.BatchMessageList
[4070] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[4071] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[4072] open  {ws} : StarkWire.NatList
[4073] open  {wv} : Aiur.SourceValue MultiStark.F
[4074] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[4075] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[4076] open  weights : Refine.RepNatList h ws wv
[4077] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[4078] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[4079] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[4080] open  {name} : String
[4081] open  {args} : List (Aiur.SourceValue MultiStark.F)
[4082] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[4083] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[4084] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[4085] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[4086] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[4087] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[4088] open  {kb'} : ByteArray
[4089] open  {cb'} : ByteArray
[4090] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[4091] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[4092] open  {r0} : ℕ
[4093] open  {r1} : ℕ
[4094] open  {r2} : ℕ
[4095] open  {r3} : ℕ
[4096] open  {r4} : ℕ
[4097] open  {r5} : ℕ
[4098] open  {r6} : ℕ
[4099] open  {r7} : ℕ
[4100] open  {s0} : ℕ
[4101] open  {s1} : ℕ
[4102] open  {s2} : ℕ
[4103] open  {s3} : ℕ
[4104] open  {s4} : ℕ
[4105] open  {s5} : ℕ
[4106] open  {s6} : ℕ
[4107] open  {s7} : ℕ
[4108] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[4109] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[4110] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[4111] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[4112] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[4113] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[4114] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4115] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[4116] open (local)  a : k.toPinnedSystem = some S
[4117] open  {dV} : StarkWire.Digest32Words
[4118] open  {dA} : StarkWire.Digest32Words
[4119] open  {len} : ℕ
[4120] open  {rowsK} : ℕ
[4121] open  {rowsP} : ℕ
[4122] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[4123] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4124] open  hkb : kb.size ≤ 8 * rowsK + 7
[4125] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4126] open  hpb : pb.size ≤ 8 * rowsP + 7
[4127] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[4128] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[4129] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[4130] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[4131] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
