import IxCCAiur.Compression.Refine.EndToEnd.PipelineConsumerV2
import IxCCAiur.Compression.Refine.EndToEnd.NativeRootConsumerV2

/-! # Audit of the statements over the children by kind

Axiom pins and full-statement locks for the children by kind (`WireBridge.AggrChildren`), the
root crossing over them (`RunChain.ksRootByKind`), the pipeline headlines
(`PipelineConsumer.*_by_kind`), the native-root headlines over a relation of the execution
(`Ix.Cert.Aggr.RecursionPcdKinds`, `WireBridge.NativeRootConsumer.*_by_kind`) and their controls.
The locks print every binder type, hypothesis and conclusion in full (`pp.deepTerms`,
`pp.proofs`). -/

set_option autoImplicit false

namespace Refine.EndToEnd.Audit

/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_honest_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_honest_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all_by_kind
/-- info: 'IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory_by_kind
/-- info: 'IxCCAiur.Compression.RunChain.l3_run_chain_children_by_kind_sound_bn254' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.l3_run_chain_children_by_kind_sound_bn254
/-- info: 'IxCCAiur.Compression.RunChain.Bls.l3_run_chain_children_by_kind_sound_bls12381' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.l3_run_chain_children_by_kind_sound_bls12381
/-- info: 'IxCCAiur.Compression.RunChain.not_forall_childAcceptedInCircuit_external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.not_forall_childAcceptedInCircuit_external
/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSound_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSound_one
/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSound_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSound_honest
/-- info: 'IxCCAiur.Compression.ChainModels.not_rootChildrenByKindKnowledgeSound_of_false_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_rootChildrenByKindKnowledgeSound_of_false_accept
/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSoundBls_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSoundBls_one
/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSoundBls_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenByKindKnowledgeSoundBls_honest
/-- info: 'IxCCAiur.Compression.ChainModels.not_rootChildrenByKindKnowledgeSoundBls_of_false_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_rootChildrenByKindKnowledgeSoundBls_of_false_accept
/-- info: 'WireBridge.AggrChildren.range_event_new_not_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.AggrChildren.range_event_new_not_old
/-- info: 'WireBridge.AggrChildren.ksLeafV_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.AggrChildren.ksLeafV_honest
/-- info: 'WireBridge.AggrChildren.not_ksLeafV_all_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.AggrChildren.not_ksLeafV_all_range
/-- info: 'WireBridge.AggrChildren.leafV_hypotheses_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.AggrChildren.leafV_hypotheses_honest
/-- info: 'WireBridge.AggrChildren.wholeVmAccepted_of_vmBatchNodeAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.AggrChildren.wholeVmAccepted_of_vmBatchNodeAccepted
/-- info: 'WireBridge.NativeRootConsumer.vmChildStatement_of_runnable_batch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.NativeRootConsumer.vmChildStatement_of_runnable_batch
/-- info: 'WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_tight_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_tight_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_formal_tight_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_of_tight_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_of_tight_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ixChildKnowledge_of_closed_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ixChildKnowledge_of_closed_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_depth_le_by_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_depth_le_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_one_le_by_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_one_le_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind
/-- info: 'Ix.Cert.Aggr.RecursionPcdKinds.aggregateExecutionRel_of_aggregateExecution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdKinds.aggregateExecutionRel_of_aggregateExecution

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.funBinderTypes true
set_option pp.fieldNotation false

/-- info: inductive WireBridge.AggrChildren.AggrChild : Type
number of parameters: 0
constructors:
WireBridge.AggrChildren.AggrChild.vm : Ix.Cert.Aggr.Recursion.ByteNode → WireBridge.AggrChildren.AggrChild
WireBridge.AggrChildren.AggrChild.range : List UInt8 →
  List UInt8 → List WireBridge.AggrChildren.RangeLeafPiece → WireBridge.AggrChildren.AggrChild
WireBridge.AggrChildren.AggrChild.aggr : Ix.Cert.Aggr.Recursion.ByteNode → WireBridge.AggrChildren.AggrChild
WireBridge.AggrChildren.AggrChild.external : Ix.Cert.Aggr.Recursion.ByteNode →
  List UInt8 → WireBridge.AggrChildren.AggrChild -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.AggrChild
/-- info: def WireBridge.AggrChildren.AggrChildAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words → WireBridge.AggrChildren.AggrChild → Prop :=
fun (dV dA : StarkWire.Digest32Words) (x : WireBridge.AggrChildren.AggrChild) =>
  match x with
  | WireBridge.AggrChildren.AggrChild.vm n => WireBridge.AggrChildren.WholeVmAccepted dV dA n
  | WireBridge.AggrChildren.AggrChild.range vk pre leaves =>
    WireBridge.AggrChildren.RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre)
      leaves
  | WireBridge.AggrChildren.AggrChild.aggr n => WireBridge.AggrChildren.AggrAccepted dV dA n
  | WireBridge.AggrChildren.AggrChild.external n out => WireBridge.AggrChildren.ExternalAccepted n out -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.AggrChildAccepted
/-- info: def WireBridge.AggrChildren.VmBatchAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words → WireBridge.AggrChildren.AggrChild → Prop :=
fun (dV dA : StarkWire.Digest32Words) (x : WireBridge.AggrChildren.AggrChild) =>
  match x with
  | WireBridge.AggrChildren.AggrChild.vm n => WireBridge.AggrChildren.WholeVmAccepted dV dA n
  | WireBridge.AggrChildren.AggrChild.range vk pre leaves =>
    WireBridge.AggrChildren.RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre)
      leaves
  | x => False -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.VmBatchAccepted
/-- info: def WireBridge.AggrChildren.VmBatchNodeAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (dV dA : StarkWire.Digest32Words) (n : Ix.Cert.Aggr.Recursion.ByteNode) =>
  ∃ (c : WireBridge.AggrChildren.AggrChild),
    WireBridge.AggrChildren.AggrChild.batch? c = some n ∧ WireBridge.AggrChildren.VmBatchAccepted dV dA c -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.VmBatchNodeAccepted
/-- info: def WireBridge.AggrChildren.WholeVmAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (dV dA : StarkWire.Digest32Words) (n : Ix.Cert.Aggr.Recursion.ByteNode) =>
  RecursionEntryPure.aggrVerifyChildBytes 0 dV dA (WireBridge.AggrChildren.ofArr (Prod.fst n))
      (WireBridge.AggrChildren.ofArr (Prod.fst (Prod.snd n))) (WireBridge.AggrChildren.ofArr (Prod.snd (Prod.snd n))) =
    1 -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.WholeVmAccepted
/-- info: def WireBridge.AggrChildren.AggrAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (dV dA : StarkWire.Digest32Words) (n : Ix.Cert.Aggr.Recursion.ByteNode) =>
  RecursionEntryPure.aggrVerifyChildBytes 1 dV dA (WireBridge.AggrChildren.ofArr (Prod.fst n))
      (WireBridge.AggrChildren.ofArr (Prod.fst (Prod.snd n))) (WireBridge.AggrChildren.ofArr (Prod.snd (Prod.snd n))) =
    1 -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.AggrAccepted
/-- info: def WireBridge.AggrChildren.ExternalAccepted : Ix.Cert.Aggr.Recursion.ByteNode → List UInt8 → Prop :=
fun (n : Ix.Cert.Aggr.Recursion.ByteNode) (out : List UInt8) =>
  StarkWire.ParseSysKey.ok (StarkWire.readSystem (WireBridge.AggrChildren.ofArr (Prod.fst n))) = 1 ∧
    AggregatePure.aggrAssertSecurityEnvelope
          (StarkWire.SysKey.params
            (StarkWire.ParseSysKey.val (StarkWire.readSystem (WireBridge.AggrChildren.ofArr (Prod.fst n))))) =
        1 ∧
      AggregatePure.ParseDynamicLinkOut.ok (AggregatePure.aggrParseDynamicLink (CompressWrapSpec.ofUInt8List out)) = 1 ∧
        StarkWire.digestBytesEq
              (AggregatePure.ParseDynamicLinkOut.vkDigest
                (AggregatePure.aggrParseDynamicLink (CompressWrapSpec.ofUInt8List out)))
              (AggregatePure.bytesToAddr (WireBridge.AggrChildren.ofArr (Prod.fst n))) =
            1 ∧
          RecursionEntryPure.verifyBatchBytesCore 1 (WireBridge.AggrChildren.ofArr (Prod.fst n))
              (WireBridge.AggrChildren.ofArr (Prod.fst (Prod.snd n)))
              (WireBridge.AggrChildren.ofArr (Prod.snd (Prod.snd n))) =
            1 -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.ExternalAccepted
/-- info: def WireBridge.AggrChildren.RangeAccepted : StarkWire.Digest32Words →
  StarkWire.Digest32Words →
    StarkWire.ByteList → StarkWire.ByteList → List WireBridge.AggrChildren.RangeLeafPiece → Prop :=
fun (dV dA : StarkWire.Digest32Words) (vk pre : StarkWire.ByteList)
    (leaves : List WireBridge.AggrChildren.RangeLeafPiece) =>
  ∃ (ap : AggregatePure.AllowedParams) (allowedDigest : StarkWire.Digest32Words) (outDigest : StarkWire.Digest32Words)
    (wR : AggregatePure.AggrStepWitness),
    AggregatePure.AllowedParams.ixvmVkDigest ap = dV ∧
      AggregatePure.AllowedParams.selfVkDigest ap = dA ∧
        AggregatePure.AggrStepWitness.rangeVkBytes wR = vk ∧
          AggregatePure.AggrStepWitness.rangePreambleBytes wR = pre ∧
            AggregatePure.verifyShapeRangeRoot 1 ap allowedDigest outDigest wR = 1 ∧
              (∀ p ∈ leaves,
                  AggregatePure.verifyShapeRangeLeaf 1 ap
                      (StarkWire.packDigest
                        (StarkWire.blake3HashBytes (WireBridge.AggrChildren.RangeLeafPiece.outputBytes p)))
                      (WireBridge.AggrChildren.rangeLeafStep vk pre p) =
                    1) ∧
                StarkWire.glValBytes
                      (AggregatePure.ParseRangeOut.lo
                        (AggregatePure.aggrParseRange (AggregatePure.AggrStepWitness.child0Preimage wR))) =
                    0 ∧
                  ∃ (hi : ℕ) (acc : StarkWire.ExtGl),
                    WireBridge.AggrChildren.rangeTile
                          (AggregatePure.ParseRangeOut.batchDigest
                            (AggregatePure.aggrParseRange (AggregatePure.AggrStepWitness.child0Preimage wR)))
                          0 StarkWire.extZero leaves =
                        some (hi, acc) ∧
                      hi =
                          StarkWire.glValBytes
                            (AggregatePure.ParseRangeOut.hi
                              (AggregatePure.aggrParseRange (AggregatePure.AggrStepWitness.child0Preimage wR))) ∧
                        StarkWire.extEq acc
                            (AggregatePure.ParseRangeOut.residual
                              (AggregatePure.aggrParseRange (AggregatePure.AggrStepWitness.child0Preimage wR))) =
                          1 -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.RangeAccepted
/-- info: def WireBridge.AggrChildren.rangeTile : StarkWire.DigestBytes →
  ℕ → StarkWire.ExtGl → List WireBridge.AggrChildren.RangeLeafPiece → Option (ℕ × StarkWire.ExtGl) :=
fun (d : StarkWire.DigestBytes) (x : ℕ) (x_1 : StarkWire.ExtGl) (x_2 : List WireBridge.AggrChildren.RangeLeafPiece) =>
  List.brecOn (motive := fun (x : List WireBridge.AggrChildren.RangeLeafPiece) =>
    ℕ → StarkWire.ExtGl → Option (ℕ × StarkWire.ExtGl)) x_2 (WireBridge.AggrChildren.rangeTile._f d) x x_1 -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.rangeTile
/-- info: def WireBridge.AggrChildren.rangeAssembledNode : List UInt8 →
  List UInt8 → List WireBridge.AggrChildren.RangeLeafPiece → Ix.Cert.Aggr.Recursion.ByteNode :=
fun (vk pre : List UInt8) (leaves : List WireBridge.AggrChildren.RangeLeafPiece) =>
  have vkL := CompressWrapSpec.ofUInt8List vk;
  have preL := CompressWrapSpec.ofUInt8List pre;
  have b := WireBridge.AggrChildren.rangeAssembledBatch vkL preL leaves;
  WireBridge.AggrChildren.nodeOf vk
    (WireBridge.AggrChildren.toBytes
      (StarkWire.encodeClaims (CompressWrapPure.batchClaims (StarkWire.BatchProof.headers b))))
    (WireBridge.AggrChildren.toBytes
      (StarkWire.encodeBatchProof
        (StarkWire.SysParams.pinning (StarkWire.SysKey.params (StarkWire.ParseSysKey.val (StarkWire.readSystem vkL))))
        b)) -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.rangeAssembledNode
/-- info: def WireBridge.AggrChildren.rangeAssembledBatch : StarkWire.ByteList →
  StarkWire.ByteList → List WireBridge.AggrChildren.RangeLeafPiece → StarkWire.BatchProof :=
fun (vk pre : StarkWire.ByteList) (leaves : List WireBridge.AggrChildren.RangeLeafPiece) =>
  have pp :=
    AggregatePure.aggrCheckPreamble (AggregatePure.bytesToAddr pre)
      (StarkWire.SysParams.pinning (StarkWire.SysKey.params (StarkWire.ParseSysKey.val (StarkWire.readSystem vk)))) pre;
  { headers := AggregatePure.ParsePreambleOut.headers pp, messages := AggregatePure.ParsePreambleOut.messages pp,
    proofs :=
      List.foldr
        (fun (p : WireBridge.AggrChildren.RangeLeafPiece) (acc : StarkWire.ShardProofList) =>
          WireBridge.AggrChildren.shardProofsAppend (WireBridge.AggrChildren.leafShardProofs p) acc)
        StarkWire.ShardProofList.nil leaves,
    pinned := AggregatePure.ParsePreambleOut.pinned pp } -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.rangeAssembledBatch
/-- info: def WireBridge.AggrChildren.vmBatches : List WireBridge.AggrChildren.AggrChild → List Ix.Cert.Aggr.Recursion.ByteNode :=
fun (cs : List WireBridge.AggrChildren.AggrChild) => List.filterMap WireBridge.AggrChildren.AggrChild.batch? cs -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.vmBatches
/-- info: structure WireBridge.AggrChildren.RangeAssembly : Prop
number of parameters: 0
fields:
  WireBridge.AggrChildren.RangeAssembly.whole : ∀ {dV dA : StarkWire.Digest32Words} {vk pre : List UInt8}
      {leaves : List WireBridge.AggrChildren.RangeLeafPiece},
      WireBridge.AggrChildren.RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre)
          leaves →
        WireBridge.AggrChildren.WholeVmAccepted dV dA (WireBridge.AggrChildren.rangeAssembledNode vk pre leaves)
constructor:
  WireBridge.AggrChildren.RangeAssembly.mk
    (whole :
      ∀ {dV dA : StarkWire.Digest32Words} {vk pre : List UInt8} {leaves : List WireBridge.AggrChildren.RangeLeafPiece},
        WireBridge.AggrChildren.RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre)
            leaves →
          WireBridge.AggrChildren.WholeVmAccepted dV dA (WireBridge.AggrChildren.rangeAssembledNode vk pre leaves)) :
    WireBridge.AggrChildren.RangeAssembly -/
#guard_msgs (whitespace := lax) in
#print WireBridge.AggrChildren.RangeAssembly
/-- info: def IxCCAiur.Compression.RunChain.AggrExecChildren : StarkWire.Digest32Words →
  StarkWire.Digest32Words →
    (List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) →
      List UInt8 → List WireBridge.AggrChildren.AggrChild → Prop :=
fun (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild)
    (c : List UInt8) (cs : List WireBridge.AggrChildren.AggrChild) =>
  ∃ (r : Aiur.SourceValue MultiStark.F) (h : Aiur.Heap MultiStark.F) (calls :
    List (Aiur.Generic.SourceSemantics.Call MultiStark.F)),
    Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr"
        (IxCCAiur.Compression.RunChain.aggrArgsOf c) [] r h calls ∧
      List.map WireBridge.AggrChildren.AggrChild.skeleton cs = chDec calls ∧
        ∀ ch ∈ cs, WireBridge.AggrChildren.AggrChildAccepted dV dA ch -/
#guard_msgs (whitespace := lax) in
#print IxCCAiur.Compression.RunChain.AggrExecChildren
/-- info: def IxCCAiur.Compression.RunChain.aggrArgsOf : List UInt8 → List (Aiur.SourceValue MultiStark.F) :=
fun (c : List UInt8) =>
  have cl :=
    AggregatePure.ParseOnlyClaimOut.claim
      (AggregatePure.aggrOnlyClaim
        (StarkWire.ParseU64ListList.val (StarkWire.readClaims (CompressWrapSpec.ofUInt8List c))));
  [IxCCAiur.Compression.RunChain.aggrDigestValue (AggregatePure.aggrClaimDigest cl 2),
    IxCCAiur.Compression.RunChain.aggrDigestValue (AggregatePure.aggrClaimDigest cl 10)] -/
#guard_msgs (whitespace := lax) in
#print IxCCAiur.Compression.RunChain.aggrArgsOf
/-- info: def IxCCAiur.Compression.RunChain.ksRootByKind : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    IxCCAiur.Compression.RunChain.ChainParamsBN254 →
      StarkWire.Digest32Words →
        StarkWire.Digest32Words →
          (List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) →
            Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : IxCCAiur.Compression.RunChain.ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) =>
  { setting := S, Stmt := List UInt8 × List UInt8, Proof := List UInt8, Rep := Unit,
    Wit := List WireBridge.AggrChildren.AggrChild,
    verify := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (p : List UInt8) =>
      IxCCAiur.Compression.RunChain.AcceptRoot P x_1 p,
    repValid := fun (x : Ω) (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit) => True,
    rel := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (cs : List WireBridge.AggrChildren.AggrChild) =>
      ∃ (rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (x :
        Ix.Cert.Aggr.AcceptedAggrTree (IxCCAiur.Compression.RunChain.ChainParamsBN254.sem P)
          (IxCCAiur.Compression.RunChain.ChainParamsBN254.batchClaim P) rootStmt),
        IxCCAiur.Compression.RunChain.ChainParamsBN254.claimsBindStmt P (Prod.fst x_1) rootStmt ∧
          IxCCAiur.Compression.RunChain.AggrExecChildren dV dA chDec (Prod.fst x_1) cs } -/
#guard_msgs (whitespace := lax) in
#print IxCCAiur.Compression.RunChain.ksRootByKind
/-- info: def IxCCAiur.Compression.RunChain.RootChildrenByKindOf : Aggr.AggrSemantics Address Address
    Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry →
  (ℕ →
      Aggr.ValidatorMode Address →
        (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
    (List UInt8 →
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
          Prop) →
      StarkWire.Digest32Words →
        StarkWire.Digest32Words →
          (List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) →
            List UInt8 → List WireBridge.AggrChildren.AggrChild → Prop :=
fun
    (sem :
      Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim :
      ℕ →
        Aggr.ValidatorMode Address →
          (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (bind :
      List UInt8 →
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
          Prop)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild)
    (c : List UInt8) (cs : List WireBridge.AggrChildren.AggrChild) =>
  (∃ (rootStmt :
      Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
      bind c rootStmt) ∧
    (∀
        (rootStmt :
          Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
        bind c rootStmt → Nonempty (Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt)) ∧
      IxCCAiur.Compression.RunChain.AggrExecChildren dV dA chDec c cs -/
#guard_msgs (whitespace := lax) in
#print IxCCAiur.Compression.RunChain.RootChildrenByKindOf
/-- info: structure Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel
  (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram) (isAggr : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (R : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode)
  (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
  (execChildren :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) :
  Prop
number of parameters: 5
fields:
  Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel.leaf : ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
      (n : Ix.Cert.Aggr.Recursion.ByteNode), ¬isAggr n → Ix.Cert.Aggr.Recursion.RecSystem.children R l n = []
  Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel.execution : ∀
      (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
      isAggr n →
        Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.Recursion.RecSystem.verifier R) l n →
          Ix.Cert.Aggr.Recursion.RecSystem.Good R l n →
            ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp) (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (cs :
              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
              Aiur.Modules.Prepared.ObsFn preparedA Ix.Cert.Aggr.ixAggrEntry (argsOf (Prod.fst (Prod.snd n))) value heap
                  cs ∧
                execChildren cs (Ix.Cert.Aggr.Recursion.RecSystem.children R l n)
constructor:
  Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel.mk
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {isAggr : Ix.Cert.Aggr.Recursion.ByteNode → Prop}
    {R : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren :
      List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop}
    (leaf :
      ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        ¬isAggr n → Ix.Cert.Aggr.Recursion.RecSystem.children R l n = [])
    (execution :
      ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        isAggr n →
          Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.Recursion.RecSystem.verifier R) l n →
            Ix.Cert.Aggr.Recursion.RecSystem.Good R l n →
              ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp) (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (cs :
                List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
                Aiur.Modules.Prepared.ObsFn preparedA Ix.Cert.Aggr.ixAggrEntry (argsOf (Prod.fst (Prod.snd n))) value
                    heap cs ∧
                  execChildren cs (Ix.Cert.Aggr.Recursion.RecSystem.children R l n)) :
    Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel preparedA isAggr R argsOf execChildren -/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel
/-- info: def Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) →
    (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
    (execChildren :
      List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop)
    (kA kV : Cryptix.CertiFRI.P3.Wire.Key) (n : Ix.Cert.Aggr.Recursion.ByteNode) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) =>
  (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧
      ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp) (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (calls :
        List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
        Aiur.Modules.Prepared.ObsFn preparedA Ix.Cert.Aggr.ixAggrEntry (argsOf (Prod.fst (Prod.snd n))) value heap
            calls ∧
          execChildren calls cs) ∨
    ¬Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧ cs = [] -/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel

/-- info: @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} {key : Ix.Cert.AiurCompression.AiurScsTerminalKey sha256}
  {arg : Ix.Cert.AiurCompression.TerminalArgument Ω} (P : IxCCAiur.Compression.RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
      Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (IxCCAiur.Compression.RunChain.ChainParamsBN254.bp P) ×
        Ix.Cert.Compression.OuterRelation.BilinearPairing.G2 (IxCCAiur.Compression.RunChain.ChainParamsBN254.bp P))
  (g : Ix.Cert.Compression.OuterRelation.BilinearPairing.G1 (IxCCAiur.Compression.RunChain.ChainParamsBN254.bp P))
  (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr),
  Ix.Cert.AiurCompression.ManifestPinned sha256 (IxCCAiur.Compression.RunChain.ChainParamsBN254.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (IxCCAiur.Compression.RunChain.ChainParamsBN254.cfg P) =
        KzgWire.blake3HashWords
          (IxCCAiur.Compression.KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy
                (IxCCAiur.Compression.RunChain.ChainParamsBN254.manifest P)))) →
      IxCCAiur.Compression.RunChain.ClaimsBindingPinned
          (IxCCAiur.Compression.RunChain.ChainParamsBN254.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → Ix.Cert.Compression.Foreign.BN254Fr) → IxCCAiur.Compression.RunChain.Data4),
          IxCCAiur.Compression.RunChain.CompilerBridgesBN254 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  IxCCAiur.Compression.ShplonkAgm.HonestAnchors (IxCCAiur.Compression.RunChain.ChainParamsBN254.bp P) g
                    (anch (Ix.Cert.Crypto.Setting.srs (Ix.Cert.AiurCompression.TerminalArgument.setting arg) ω))
                    (τOf ω))
              {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
              (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.AiurCompression.TerminalArgument.setting arg) PS D),
              (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
                ∀
                  {BudQ :
                    ℕ →
                      (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                            (Ix.Cert.Crypto.Setting.R (Ix.Cert.AiurCompression.TerminalArgument.setting arg))
                            Ix.Cert.Compression.Foreign.BN254Fr) →
                        Prop}
                  {εQ : ℕ → ℝ},
                  Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (Ix.Cert.AiurCompression.terminalKsSpec key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (Ix.Cert.AiurCompression.terminalKsSpec key arg)} {εT : ℝ},
                      IxCCAiur.Compression.TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            IxCCAiur.Compression.RunChain.StageClass
                              (IxCCAiur.Compression.RunChain.ks43BN254
                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (IxCCAiur.Compression.RunChain.ks43BN254
                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound
                              (IxCCAiur.Compression.RunChain.ks43BN254
                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                              (IxCCAiur.Compression.RunChain.view43BN254
                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                IxCCAiur.Compression.RunChain.StageClass
                                  (IxCCAiur.Compression.RunChain.ks32BN254
                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (IxCCAiur.Compression.RunChain.ks32BN254
                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)}
                              {εI32 : ℝ},
                              IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (IxCCAiur.Compression.RunChain.ks32BN254
                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf)
                                  (IxCCAiur.Compression.RunChain.view32BN254
                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P anch g τOf hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    IxCCAiur.Compression.RunChain.StageClass
                                      (IxCCAiur.Compression.RunChain.ks21
                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (IxCCAiur.Compression.RunChain.ks21
                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P)}
                                  {ε21 : ℝ},
                                  IxCCAiur.Compression.RunChain.Stage21KnowledgeSound
                                      (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P 𝒜21 ℰ21 ε21 →
                                    ∀
                                      {𝒜K :
                                        Ix.Cert.Crypto.Adversary (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                            (KzgWire.ByteList × KzgWire.ByteList) →
                                          Prop}
                                      {εK : ℝ},
                                      IxCCAiur.Compression.RunChain.KzgBlake3CollisionResistant
                                          (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜K εK →
                                        ∀
                                          {𝒜B :
                                            Ix.Cert.Crypto.Adversary
                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                (List UInt8 × List UInt8) →
                                              Prop}
                                          {εB : ℝ},
                                          IxCCAiur.Compression.RunChain.Blake3CollisionResistant
                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg) 𝒜B εB →
                                            ∀
                                              {𝒜F :
                                                Ix.Cert.Crypto.Adversary
                                                    (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                    (Option IxCCAiur.Compression.RunChain.FoldQuery) →
                                                  Prop}
                                              {εF : ℝ},
                                              IxCCAiur.Compression.RunChain.FoldChallengeBoundBN254
                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                  (IxCCAiur.Compression.RunChain.ChainParamsBN254.bp P)
                                                  (IxCCAiur.Compression.RunChain.ChainParamsBN254.M P) anch 𝒜F εF →
                                                ∀
                                                  (rep43 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        IxCCAiur.Compression.RunChain.Data4 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  (rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg →
                                                        IxCCAiur.Compression.RunChain.Data3 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Foreign.BN254Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary
                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                        (List UInt8 ×
                                                          List UInt8 ×
                                                            Ix.Cert.AiurCompression.TerminalArgument.Rep arg) →
                                                      Prop},
                                                  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254 P dec4 rep43
                                                      rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                    ∀ (tA tET tE43 : ℕ)
                                                      (rc43 rc32 : IxCCAiur.Compression.ShplonkStageKs.ReductionCost),
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 ×
                                                                  Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (Ix.Cert.AiurCompression.terminalKsSpec key arg)),
                                                          𝒜 A' →
                                                            ℰT (IxCCAiur.Compression.RunChain.advTerminal P A') ET →
                                                              BudQ
                                                                (IxCCAiur.Compression.RunChain.budget43 tA tET rc43 D)
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (IxCCAiur.Compression.ShplonkStageKs.rootReduction Kz
                                                                    (IxCCAiur.Compression.RunChain.view43BN254
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      P anch g τOf hHonest)
                                                                    (IxCCAiur.Compression.RunChain.adv43 P dec4 rep43 A'
                                                                      ET)))) →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    Ix.Cert.AiurCompression.TerminalArgument.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (IxCCAiur.Compression.RunChain.ks43BN254
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P anch g τOf)),
                                                            𝒜 A' →
                                                              ℰT (IxCCAiur.Compression.RunChain.advTerminal P A') ET →
                                                                ℰ43
                                                                    (IxCCAiur.Compression.RunChain.adv43 P dec4 rep43 A'
                                                                      ET)
                                                                    E43 →
                                                                  BudQ
                                                                    (IxCCAiur.Compression.RunChain.budget32 tA tET tE43
                                                                      rc32 D)
                                                                    (Ix.Cert.Crypto.Adversary.run
                                                                      (IxCCAiur.Compression.ShplonkStageKs.rootReduction
                                                                        Kz
                                                                        (IxCCAiur.Compression.RunChain.view32BN254
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          P anch g τOf hHonest)
                                                                        (IxCCAiur.Compression.RunChain.adv32 P dec4
                                                                          rep43 rep32 A' ET E43)))) →
                                                          ∀ (dV dA : StarkWire.Digest32Words)
                                                            (chDec :
                                                              List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
                                                                List WireBridge.AggrChildren.AggrChild)
                                                            {𝒜R :
                                                              IxCCAiur.Compression.RunChain.StageClass
                                                                (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA chDec)}
                                                            {ℰR :
                                                              Ix.Cert.Crypto.KsSpec.ExtClass
                                                                (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting arg)
                                                                  P dV dA chDec)}
                                                            {εR : ℝ},
                                                            IxCCAiur.Compression.RunChain.RootChildrenByKindKnowledgeSound
                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting arg) P
                                                                dV dA chDec 𝒜R ℰR εR →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                        arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                            arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (Ix.Cert.AiurCompression.terminalKsSpec key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.ks43BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.ks32BN254
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.ks21
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        P)),
                                                                  𝒜 A' →
                                                                    ℰT (IxCCAiur.Compression.RunChain.advTerminal P A')
                                                                        ET →
                                                                      ℰ43
                                                                          (IxCCAiur.Compression.RunChain.adv43 P dec4
                                                                            rep43 A' ET)
                                                                          E43 →
                                                                        ℰ32
                                                                            (IxCCAiur.Compression.RunChain.adv32 P dec4
                                                                              rep43 rep32 A' ET E43)
                                                                            E32 →
                                                                          ℰ21
                                                                              (IxCCAiur.Compression.RunChain.adv21 P
                                                                                dec4 rep43 rep32 A' ET E43 E32)
                                                                              E21 →
                                                                            𝒜R
                                                                              (IxCCAiur.Compression.RunChain.advRoot P
                                                                                dec4 rep43 rep32 A' ET E43 E32 E21)) →
                                                                ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
                                                                  {sysV :
                                                                    Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks
                                                                      Cryptix.CertiFRI.P3.Digest}
                                                                  {TV :
                                                                    Cryptix.CertiFRI.Exec.Stark.FixedTrace
                                                                      Cryptix.CertiFRI.P3.Goldilocks}
                                                                  {idx : ℕ}
                                                                  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
                                                                  {𝒜L :
                                                                    Ix.Cert.Crypto.KsSpec.Adv
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                            arg)
                                                                          kA kV sysV TV idx
                                                                          (WireBridge.AggrChildren.VmBatchNodeAccepted
                                                                            dV dA)) →
                                                                      Prop}
                                                                  {εL : ℝ},
                                                                  Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                      (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                          arg)
                                                                        kA kV sysV TV idx
                                                                        (WireBridge.AggrChildren.VmBatchNodeAccepted dV
                                                                          dA))
                                                                      𝒜L εL →
                                                                    (∀
                                                                        (B :
                                                                          Ix.Cert.Crypto.KsSpec.Adv
                                                                            (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA chDec))
                                                                        (E :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                arg)
                                                                              P dV dA chDec)),
                                                                        𝒜R B →
                                                                          ℰR B E →
                                                                            𝒜L
                                                                              (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                                  (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                    arg)
                                                                                  P dV dA chDec)
                                                                                kA kV sysV TV idx
                                                                                (WireBridge.AggrChildren.VmBatchNodeAccepted
                                                                                  dV dA)
                                                                                (fun
                                                                                    (x :
                                                                                      Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA chDec))
                                                                                    (cs :
                                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                                        (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          P dV dA chDec)) =>
                                                                                  WireBridge.AggrChildren.vmBatches cs)
                                                                                B E)) →
                                                                      ∀
                                                                        (A :
                                                                          Ix.Cert.Crypto.Adversary
                                                                            (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                              arg)
                                                                            (List UInt8 ×
                                                                              List UInt8 ×
                                                                                Ix.Cert.AiurCompression.TerminalArgument.Rep
                                                                                  arg)),
                                                                        𝒜 A →
                                                                          (∀ (ω : Ω),
                                                                              Ix.Cert.AiurCompression.TerminalArgument.repValid
                                                                                arg ω
                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                  (IxCCAiur.Compression.RunChain.advTerminal
                                                                                    P A)
                                                                                  ω)) →
                                                                            (∀
                                                                                (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg)),
                                                                                ℰT
                                                                                    (IxCCAiur.Compression.RunChain.advTerminal
                                                                                      P A)
                                                                                    ET →
                                                                                  ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                    IxCCAiur.Compression.ShplonkAgm.AgmRep
                                                                                      (IxCCAiur.Compression.RunChain.ChainParamsBN254.M
                                                                                        P)
                                                                                      g (τOf ω) Q
                                                                                      (rep43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)
                                                                                        (IxCCAiur.Compression.RunChain.d4Of
                                                                                          P dec4 ET
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))
                                                                                        Q)) →
                                                                              (∀
                                                                                  (ET :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                        key arg))
                                                                                  (E43 :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (IxCCAiur.Compression.RunChain.ks43BN254
                                                                                        (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                          arg)
                                                                                        P anch g τOf)),
                                                                                  ℰT
                                                                                      (IxCCAiur.Compression.RunChain.advTerminal
                                                                                        P A)
                                                                                      ET →
                                                                                    ℰ43
                                                                                        (IxCCAiur.Compression.RunChain.adv43
                                                                                          P dec4 rep43 A ET)
                                                                                        E43 →
                                                                                      ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                        IxCCAiur.Compression.ShplonkAgm.AgmRep
                                                                                          (IxCCAiur.Compression.RunChain.ChainParamsBN254.M
                                                                                            P)
                                                                                          g (τOf ω) Q
                                                                                          (rep32
                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                arg)
                                                                                              ω)
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              A ω)
                                                                                            (IxCCAiur.Compression.RunChain.d3Of
                                                                                              P dec4 rep43 ET E43
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                  arg)
                                                                                                ω)
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))
                                                                                            Q)) →
                                                                                ∃ (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (Ix.Cert.AiurCompression.terminalKsSpec
                                                                                      key arg))
                                                                                  (E43 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.ks43BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E32 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.ks32BN254
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E21 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.ks21
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P))
                                                                                  (ER :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.ksRootByKind
                                                                                      (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                        arg)
                                                                                      P dV dA chDec)),
                                                                                  ℰT
                                                                                      (IxCCAiur.Compression.RunChain.advTerminal
                                                                                        P A)
                                                                                      ET ∧
                                                                                    ℰ43
                                                                                        (IxCCAiur.Compression.RunChain.adv43
                                                                                          P dec4 rep43 A ET)
                                                                                        E43 ∧
                                                                                      ℰ32
                                                                                          (IxCCAiur.Compression.RunChain.adv32
                                                                                            P dec4 rep43 rep32 A ET E43)
                                                                                          E32 ∧
                                                                                        ℰ21
                                                                                            (IxCCAiur.Compression.RunChain.adv21
                                                                                              P dec4 rep43 rep32 A ET
                                                                                              E43 E32)
                                                                                            E21 ∧
                                                                                          ℰR
                                                                                              (IxCCAiur.Compression.RunChain.advRoot
                                                                                                P dec4 rep43 rep32 A ET
                                                                                                E43 E32 E21)
                                                                                              ER ∧
                                                                                            (Ix.Cert.Crypto.prob
                                                                                                fun (ω : Ω) =>
                                                                                                Ix.Cert.AiurCompression.TerminalArgument.plonkVerify
                                                                                                    arg ω
                                                                                                    (Ix.Cert.AiurCompression.AiurScsTerminalKey.vkBytes
                                                                                                      key)
                                                                                                    (Ix.Cert.AiurCompression.terminalPublics
                                                                                                      (Ix.Cert.AiurCompression.StatementPolicy.terminalDigest
                                                                                                        (IxCCAiur.Compression.RunChain.ChainParamsBN254.pol
                                                                                                          P)
                                                                                                        (Ix.Cert.AiurCompression.StageManifest.rootKeyPin
                                                                                                          (IxCCAiur.Compression.RunChain.ChainParamsBN254.manifest
                                                                                                            P))
                                                                                                        (Prod.fst
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            A ω))))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          A ω))) ∧
                                                                                                  (¬(IxCCAiur.Compression.RunChain.L3RunNonRootConclusionBN254
                                                                                                          P
                                                                                                          (anch
                                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                                              (Ix.Cert.AiurCompression.TerminalArgument.setting
                                                                                                                arg)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω)) ∧
                                                                                                        IxCCAiur.Compression.RunChain.AcceptRoot
                                                                                                          P
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Prod.snd
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (IxCCAiur.Compression.RunChain.advRoot
                                                                                                                  P dec4
                                                                                                                  rep43
                                                                                                                  rep32
                                                                                                                  A ET
                                                                                                                  E43
                                                                                                                  E32
                                                                                                                  E21)
                                                                                                                ω)))) ∨
                                                                                                    ¬IxCCAiur.Compression.RunChain.RootChildrenByKindOf
                                                                                                          (IxCCAiur.Compression.RunChain.ChainParamsBN254.sem
                                                                                                            P)
                                                                                                          (IxCCAiur.Compression.RunChain.ChainParamsBN254.batchClaim
                                                                                                            P)
                                                                                                          (IxCCAiur.Compression.RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                            P)
                                                                                                          dV dA chDec
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω))
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω)) ∨
                                                                                                      Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                        kA kV idx
                                                                                                        (WireBridge.AggrChildren.vmBatches
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))))) ≤
                                                                                              εQ
                                                                                                      (IxCCAiur.Compression.RunChain.budget43
                                                                                                        tA tET rc43 D) +
                                                                                                    εQ
                                                                                                      (IxCCAiur.Compression.RunChain.budget32
                                                                                                        tA tET tE43 rc32
                                                                                                        D) +
                                                                                                  (εT + εI43 + εI32 +
                                                                                                        ε21 +
                                                                                                      εR +
                                                                                                    εL) +
                                                                                                (εK + εB + εF) -/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind
/-- info: @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381_by_kind : ∀ {Ω : Type} [inst : Fintype Ω]
  {sha256 : List UInt8 → List UInt8} {key : IxCCAiur.Compression.RunChain.Bls.AiurScsTerminalKeyBls sha256}
  {arg : IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls Ω}
  (P : IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) →
      Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2
          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G2
          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.bp P))
  (g :
    Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing.G1
      (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.bp P))
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr),
  Ix.Cert.AiurCompression.ManifestPinnedFor Ix.Cert.AiurCompression.OuterPairingCurve.bls12381 sha256
    (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (IxCCAiur.Compression.KzgPairingSpec.uint8ListToByteList
            (Ix.Cert.AiurCompression.PackedPolicy.encode
              (Ix.Cert.AiurCompression.StageManifest.policy
                (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      IxCCAiur.Compression.RunChain.ClaimsBindingPinned
          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → IxCCAiur.Compression.RunChain.Bls.Data4),
          IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  IxCCAiur.Compression.ShplonkAgm.HonestAnchorsBls
                    (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.bp P) g
                    (anch
                      (Ix.Cert.Crypto.Setting.srs (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg)
                        ω))
                    (τOf ω))
              {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
              (Kz :
                Ix.Cert.Crypto.KzgAgm.KzgSetting (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) PS
                  D),
              (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
                ∀
                  {BudQ :
                    ℕ →
                      (Ix.Cert.Crypto.Setting.SRS (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q
                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg))
                            (Ix.Cert.Crypto.Setting.R
                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg))
                            Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
                        Prop}
                  {εQ : ℕ → ℝ},
                  Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                    ∀
                      {𝒜T :
                        Ix.Cert.Crypto.KsSpec.Adv (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                      {ℰT :
                        Ix.Cert.Crypto.KsSpec.ExtClass (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls key arg)}
                      {εT : ℝ},
                      IxCCAiur.Compression.RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            IxCCAiur.Compression.RunChain.Bls.StageClass
                              (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound
                              (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                              (IxCCAiur.Compression.RunChain.Bls.view43BLS12381
                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                IxCCAiur.Compression.RunChain.Bls.StageClass
                                  (IxCCAiur.Compression.RunChain.Bls.ks32BLS12381
                                    (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (IxCCAiur.Compression.RunChain.Bls.ks32BLS12381
                                    (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                              {εI32 : ℝ},
                              IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (IxCCAiur.Compression.RunChain.Bls.ks32BLS12381
                                    (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                  (IxCCAiur.Compression.RunChain.Bls.view32BLS12381
                                    (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                    hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    IxCCAiur.Compression.RunChain.Bls.StageClass
                                      (IxCCAiur.Compression.RunChain.Bls.ks21
                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (IxCCAiur.Compression.RunChain.Bls.ks21
                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ε21 : ℝ},
                                  IxCCAiur.Compression.RunChain.Bls.Stage21KnowledgeSound
                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21 ℰ21
                                      ε21 →
                                    ∀
                                      {𝒜K :
                                        Ix.Cert.Crypto.Adversary
                                            (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg)
                                            (KzgWire.ByteList × KzgWire.ByteList) →
                                          Prop}
                                      {εK : ℝ},
                                      IxCCAiur.Compression.RunChain.KzgBlake3CollisionResistant
                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                                        ∀
                                          {𝒜B :
                                            Ix.Cert.Crypto.Adversary
                                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (List UInt8 × List UInt8) →
                                              Prop}
                                          {εB : ℝ},
                                          IxCCAiur.Compression.RunChain.Blake3CollisionResistant
                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B
                                              εB →
                                            ∀
                                              {𝒜F :
                                                Ix.Cert.Crypto.Adversary
                                                    (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg)
                                                    (Option IxCCAiur.Compression.RunChain.FoldQuery) →
                                                  Prop}
                                              {εF : ℝ},
                                              IxCCAiur.Compression.RunChain.Bls.FoldChallengeBoundBLS12381
                                                  (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.bp P)
                                                  (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F
                                                  εF →
                                                ∀
                                                  (rep43 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                          arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                              arg →
                                                        IxCCAiur.Compression.RunChain.Bls.Data4 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
                                                  (rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS
                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                          arg) →
                                                      List UInt8 ×
                                                          List UInt8 ×
                                                            IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                              arg →
                                                        IxCCAiur.Compression.RunChain.Bls.Data3 →
                                                          KzgWire.G1Point →
                                                            Polynomial Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary
                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                          arg)
                                                        (List UInt8 ×
                                                          List UInt8 ×
                                                            IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                              arg) →
                                                      Prop},
                                                  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381 P dec4
                                                      rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                    ∀ (tA tET tE43 : ℕ)
                                                      (rc43 rc32 : IxCCAiur.Compression.ShplonkStageKs.ReductionCost),
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                arg)
                                                              (List UInt8 ×
                                                                List UInt8 ×
                                                                  IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                                    arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls key
                                                                arg)),
                                                          𝒜 A' →
                                                            ℰT (IxCCAiur.Compression.RunChain.Bls.advTerminal P A') ET →
                                                              BudQ
                                                                (IxCCAiur.Compression.RunChain.budget43 tA tET rc43 D)
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (IxCCAiur.Compression.ShplonkStageKs.rootReduction Kz
                                                                    (IxCCAiur.Compression.RunChain.Bls.view43BLS12381
                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                        arg)
                                                                      P anch g τOf hHonest)
                                                                    (IxCCAiur.Compression.RunChain.Bls.adv43 P dec4
                                                                      rep43 A' ET)))) →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                  arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                                      arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls key
                                                                  arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                                                  (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                    arg)
                                                                  P anch g τOf)),
                                                            𝒜 A' →
                                                              ℰT (IxCCAiur.Compression.RunChain.Bls.advTerminal P A')
                                                                  ET →
                                                                ℰ43
                                                                    (IxCCAiur.Compression.RunChain.Bls.adv43 P dec4
                                                                      rep43 A' ET)
                                                                    E43 →
                                                                  BudQ
                                                                    (IxCCAiur.Compression.RunChain.budget32 tA tET tE43
                                                                      rc32 D)
                                                                    (Ix.Cert.Crypto.Adversary.run
                                                                      (IxCCAiur.Compression.ShplonkStageKs.rootReduction
                                                                        Kz
                                                                        (IxCCAiur.Compression.RunChain.Bls.view32BLS12381
                                                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                            arg)
                                                                          P anch g τOf hHonest)
                                                                        (IxCCAiur.Compression.RunChain.Bls.adv32 P dec4
                                                                          rep43 rep32 A' ET E43)))) →
                                                          ∀ (dV dA : StarkWire.Digest32Words)
                                                            (chDec :
                                                              List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
                                                                List WireBridge.AggrChildren.AggrChild)
                                                            {𝒜R :
                                                              IxCCAiur.Compression.RunChain.Bls.StageClass
                                                                (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                  (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                    arg)
                                                                  P dV dA chDec)}
                                                            {ℰR :
                                                              Ix.Cert.Crypto.KsSpec.ExtClass
                                                                (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                  (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                    arg)
                                                                  P dV dA chDec)}
                                                            {εR : ℝ},
                                                            IxCCAiur.Compression.RunChain.Bls.RootChildrenByKindKnowledgeSound
                                                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                  arg)
                                                                P dV dA chDec 𝒜R ℰR εR →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                        arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                                            arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls
                                                                        key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.Bls.ks32BLS12381
                                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                          arg)
                                                                        P anch g τOf))
                                                                  (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (IxCCAiur.Compression.RunChain.Bls.ks21
                                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                          arg)
                                                                        P)),
                                                                  𝒜 A' →
                                                                    ℰT
                                                                        (IxCCAiur.Compression.RunChain.Bls.advTerminal P
                                                                          A')
                                                                        ET →
                                                                      ℰ43
                                                                          (IxCCAiur.Compression.RunChain.Bls.adv43 P
                                                                            dec4 rep43 A' ET)
                                                                          E43 →
                                                                        ℰ32
                                                                            (IxCCAiur.Compression.RunChain.Bls.adv32 P
                                                                              dec4 rep43 rep32 A' ET E43)
                                                                            E32 →
                                                                          ℰ21
                                                                              (IxCCAiur.Compression.RunChain.Bls.adv21 P
                                                                                dec4 rep43 rep32 A' ET E43 E32)
                                                                              E21 →
                                                                            𝒜R
                                                                              (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                P dec4 rep43 rep32 A' ET E43 E32 E21)) →
                                                                ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
                                                                  {sysV :
                                                                    Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks
                                                                      Cryptix.CertiFRI.P3.Digest}
                                                                  {TV :
                                                                    Cryptix.CertiFRI.Exec.Stark.FixedTrace
                                                                      Cryptix.CertiFRI.P3.Goldilocks}
                                                                  {idx : ℕ}
                                                                  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
                                                                  {𝒜L :
                                                                    Ix.Cert.Crypto.KsSpec.Adv
                                                                        (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                            arg)
                                                                          kA kV sysV TV idx
                                                                          (WireBridge.AggrChildren.VmBatchNodeAccepted
                                                                            dV dA)) →
                                                                      Prop}
                                                                  {εL : ℝ},
                                                                  Ix.Cert.Crypto.KnowledgeSoundAgainst
                                                                      (Ix.Cert.Aggr.RecursionChain.ksLeaf
                                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                          arg)
                                                                        kA kV sysV TV idx
                                                                        (WireBridge.AggrChildren.VmBatchNodeAccepted dV
                                                                          dA))
                                                                      𝒜L εL →
                                                                    (∀
                                                                        (B :
                                                                          Ix.Cert.Crypto.KsSpec.Adv
                                                                            (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P dV dA chDec))
                                                                        (E :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P dV dA chDec)),
                                                                        𝒜R B →
                                                                          ℰR B E →
                                                                            𝒜L
                                                                              (Ix.Cert.Aggr.RecursionChain.leafAdv
                                                                                (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                                  (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                    arg)
                                                                                  P dV dA chDec)
                                                                                kA kV sysV TV idx
                                                                                (WireBridge.AggrChildren.VmBatchNodeAccepted
                                                                                  dV dA)
                                                                                (fun
                                                                                    (x :
                                                                                      Ix.Cert.Crypto.KsSpec.Stmt
                                                                                        (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          P dV dA chDec))
                                                                                    (cs :
                                                                                      Ix.Cert.Crypto.KsSpec.Wit
                                                                                        (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          P dV dA chDec)) =>
                                                                                  WireBridge.AggrChildren.vmBatches cs)
                                                                                B E)) →
                                                                      ∀
                                                                        (A :
                                                                          Ix.Cert.Crypto.Adversary
                                                                            (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            (List UInt8 ×
                                                                              List UInt8 ×
                                                                                IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.Rep
                                                                                  arg)),
                                                                        𝒜 A →
                                                                          (∀ (ω : Ω),
                                                                              IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.repValid
                                                                                arg ω
                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                  (IxCCAiur.Compression.RunChain.Bls.advTerminal
                                                                                    P A)
                                                                                  ω)) →
                                                                            (∀
                                                                                (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls
                                                                                      key arg)),
                                                                                ℰT
                                                                                    (IxCCAiur.Compression.RunChain.Bls.advTerminal
                                                                                      P A)
                                                                                    ET →
                                                                                  ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                    IxCCAiur.Compression.RunChain.Bls.AgmRepBls
                                                                                      (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.M
                                                                                        P)
                                                                                      g (τOf ω) Q
                                                                                      (rep43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω)
                                                                                        (IxCCAiur.Compression.RunChain.Bls.d4Of
                                                                                          P dec4 ET
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))
                                                                                        Q)) →
                                                                              (∀
                                                                                  (ET :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls
                                                                                        key arg))
                                                                                  (E43 :
                                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                                      (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                                                                        (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                          arg)
                                                                                        P anch g τOf)),
                                                                                  ℰT
                                                                                      (IxCCAiur.Compression.RunChain.Bls.advTerminal
                                                                                        P A)
                                                                                      ET →
                                                                                    ℰ43
                                                                                        (IxCCAiur.Compression.RunChain.Bls.adv43
                                                                                          P dec4 rep43 A ET)
                                                                                        E43 →
                                                                                      ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                        IxCCAiur.Compression.RunChain.Bls.AgmRepBls
                                                                                          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.M
                                                                                            P)
                                                                                          g (τOf ω) Q
                                                                                          (rep32
                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                                arg)
                                                                                              ω)
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              A ω)
                                                                                            (IxCCAiur.Compression.RunChain.Bls.d3Of
                                                                                              P dec4 rep43 ET E43
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                                  arg)
                                                                                                ω)
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))
                                                                                            Q)) →
                                                                                ∃ (ET :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.terminalKsSpecBls
                                                                                      key arg))
                                                                                  (E43 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.ks43BLS12381
                                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E32 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.ks32BLS12381
                                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P anch g τOf))
                                                                                  (E21 :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.ks21
                                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P))
                                                                                  (ER :
                                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                                    (IxCCAiur.Compression.RunChain.Bls.ksRootByKind
                                                                                      (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      P dV dA chDec)),
                                                                                  ℰT
                                                                                      (IxCCAiur.Compression.RunChain.Bls.advTerminal
                                                                                        P A)
                                                                                      ET ∧
                                                                                    ℰ43
                                                                                        (IxCCAiur.Compression.RunChain.Bls.adv43
                                                                                          P dec4 rep43 A ET)
                                                                                        E43 ∧
                                                                                      ℰ32
                                                                                          (IxCCAiur.Compression.RunChain.Bls.adv32
                                                                                            P dec4 rep43 rep32 A ET E43)
                                                                                          E32 ∧
                                                                                        ℰ21
                                                                                            (IxCCAiur.Compression.RunChain.Bls.adv21
                                                                                              P dec4 rep43 rep32 A ET
                                                                                              E43 E32)
                                                                                            E21 ∧
                                                                                          ℰR
                                                                                              (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                                P dec4 rep43 rep32 A ET
                                                                                                E43 E32 E21)
                                                                                              ER ∧
                                                                                            (Ix.Cert.Crypto.prob
                                                                                                fun (ω : Ω) =>
                                                                                                IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                                    arg ω
                                                                                                    (IxCCAiur.Compression.RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                                      key)
                                                                                                    (IxCCAiur.Compression.RunChain.Bls.terminalPublicsBls
                                                                                                      (Ix.Cert.AiurCompression.StatementPolicy.terminalDigest
                                                                                                        (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.pol
                                                                                                          P)
                                                                                                        (Ix.Cert.AiurCompression.StageManifest.rootKeyPin
                                                                                                          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                                            P))
                                                                                                        (Prod.fst
                                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                                            A ω))))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          A ω))) ∧
                                                                                                  (¬(IxCCAiur.Compression.RunChain.Bls.L3RunNonRootConclusionBLS12381
                                                                                                          P
                                                                                                          (anch
                                                                                                            (Ix.Cert.Crypto.Setting.srs
                                                                                                              (IxCCAiur.Compression.RunChain.Bls.TerminalArgumentBls.setting
                                                                                                                arg)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω)) ∧
                                                                                                        IxCCAiur.Compression.RunChain.Bls.AcceptRoot
                                                                                                          P
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))
                                                                                                          (Prod.fst
                                                                                                            (Prod.snd
                                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                                (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                                                  P dec4
                                                                                                                  rep43
                                                                                                                  rep32
                                                                                                                  A ET
                                                                                                                  E43
                                                                                                                  E32
                                                                                                                  E21)
                                                                                                                ω)))) ∨
                                                                                                    ¬IxCCAiur.Compression.RunChain.RootChildrenByKindOf
                                                                                                          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.sem
                                                                                                            P)
                                                                                                          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.batchClaim
                                                                                                            P)
                                                                                                          (IxCCAiur.Compression.RunChain.Bls.ChainParamsBLS12381.claimsBindStmt
                                                                                                            P)
                                                                                                          dV dA chDec
                                                                                                          (Prod.fst
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              A ω))
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω)) ∨
                                                                                                      Ix.Cert.Aggr.RecursionChain.consumerFailsList
                                                                                                        kA kV idx
                                                                                                        (WireBridge.AggrChildren.vmBatches
                                                                                                          (ER
                                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                                              (IxCCAiur.Compression.RunChain.Bls.advRoot
                                                                                                                P dec4
                                                                                                                rep43
                                                                                                                rep32 A
                                                                                                                ET E43
                                                                                                                E32 E21)
                                                                                                              ω))))) ≤
                                                                                              εQ
                                                                                                      (IxCCAiur.Compression.RunChain.budget43
                                                                                                        tA tET rc43 D) +
                                                                                                    εQ
                                                                                                      (IxCCAiur.Compression.RunChain.budget32
                                                                                                        tA tET tE43 rc32
                                                                                                        D) +
                                                                                                  (εT + εI43 + εI32 +
                                                                                                        ε21 +
                                                                                                      εR +
                                                                                                    εL) +
                                                                                                (εK + εB + εF) -/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381_by_kind
/-- info: @WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
          Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      Cryptix.CertiFRI.P3.Wire.Key.toPinnedSystem kA = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            Aiur.Generic.Source.exportExecution IxVM_A.source [IxVM_A.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                Cryptix.CertiFRI.P3.Wire.Key.toPinnedSystem kV = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FixedTables.Source.fixedTables
                              (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))) →
                        Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true =
                            true →
                          Ix.Cert.MultiStark.Pinned.keyOk kV = true →
                            Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom kV = false →
                              WireBridge.keyRowWeightsMirrorOk kV = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  ((∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                        Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? =
                                            true →
                                          Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                              Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA)
                                              claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes)
                                              proofBytes =
                                            true) ∧
                                      ∃ (vA :
                                        Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch →
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool)
                                        (hvA :
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                                            (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA)
                                          (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA)
                                          vA)
                                        (vV :
                                        Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch →
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool)
                                        (hvV :
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                                            (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                                          (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                            (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                                          vV),
                                        ∀
                                          (children :
                                            Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                              Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                          (calls :
                                            Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                Ix.Cert.Aggr.Recursion.ByteNode →
                                                  Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                                          have R :=
                                            Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                              Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                          ∀
                                            (Class :
                                              Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest)
                                                Ix.Cert.Aggr.Recursion.ByteNode)
                                            (κ : ℕ → ℝ),
                                            Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                                (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                  (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA
                                                  (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                                                R Class
                                                (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                  Ix.Cert.MultiStark.FormalKey.entryIndex)
                                                κ →
                                              ∀ (A : Type)
                                                (adv :
                                                  Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                                    Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (adv k) Q) →
                                                  ∀
                                                    (root :
                                                      (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                                        Ix.Cert.Aggr.Recursion.ByteNode),
                                                    Class A adv root →
                                                      ∀ (W : Bool → ℕ),
                                                        Ix.Cert.Aggr.Recursion.LoadBounded
                                                            (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                                            W A adv root →
                                                          have NS :=
                                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default)
                                                                TA +
                                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV;
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                              (fun
                                                                  (r :
                                                                    ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) ×
                                                                      Bool)
                                                                  (l :
                                                                    Cryptix.CertiFRI.Oracle.Log
                                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns) =>
                                                                Prod.snd r = true ∧
                                                                  Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV
                                                                    Ix.Cert.MultiStark.FormalKey.entryIndex
                                                                    (Ix.Cert.Aggr.Recursion.RecSystem.children R)
                                                                    (root (Prod.fst r)) 1 l)
                                                              (Ix.Cert.Aggr.Recursion.experiment
                                                                (Ix.Cert.Aggr.Recursion.RecSystem.verifier R)
                                                                (Ix.Cert.Aggr.Recursion.afterSetup
                                                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                    (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default)
                                                                    TA
                                                                    (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default)
                                                                    TV)
                                                                  adv)
                                                                root)
                                                              [] ≤
                                                            ∑ i : Bool,
                                                                Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                  (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default)
                                                                  (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default)
                                                                  TA TV NS
                                                                  (Ix.Cert.Aggr.Recursion.RomVerifier.queries
                                                                    (Ix.Cert.Aggr.Recursion.RecSystem.verifier R))
                                                                  Q W i +
                                                              κ Q) ∧
                                    (∀ (dV dA : StarkWire.Digest32Words) (c : Ix.Cert.Aggr.Recursion.ByteNode),
                                        (∀ (k : Cryptix.CertiFRI.P3.Wire.Key),
                                            Cryptix.CertiFRI.P3.Wire.decodeKey (Prod.fst c) = some k →
                                              WireBridge.MirrorRunnableFull (Prod.fst c) (Prod.snd (Prod.snd c)) k) →
                                          WireBridge.NativeRootConsumer.childAcceptedInCircuit dV dA c →
                                            Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                                              Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                Ix.Cert.MultiStark.FormalKey.entryIndex c) ∧
                                      (WireBridge.AggrChildren.RangeAssembly →
                                        ∀ (dV dA : StarkWire.Digest32Words) (c : Ix.Cert.Aggr.Recursion.ByteNode),
                                          (∀ (k : Cryptix.CertiFRI.P3.Wire.Key),
                                              Cryptix.CertiFRI.P3.Wire.decodeKey (Prod.fst c) = some k →
                                                WireBridge.MirrorRunnableFull (Prod.fst c) (Prod.snd (Prod.snd c)) k) →
                                            WireBridge.AggrChildren.VmBatchNodeAccepted dV dA c →
                                              Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                                                Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                  Ix.Cert.MultiStark.FormalKey.entryIndex c) -/
#guard_msgs (whitespace := lax) in
#check @WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind
/-- info: @Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {idx : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
          Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      Cryptix.CertiFRI.P3.Wire.Key.toPinnedSystem kA = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true =
              true →
            Cryptix.CertiFRI.P3.Wire.Key.toPinnedSystem kV = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ (vA :
                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch →
                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool)
                    (hvA :
                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                        (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA)
                      (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                        (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA)
                      vA)
                    (vV :
                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch →
                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool)
                    (hvV :
                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                        (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                      (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                        (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                      vV),
                    ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                      (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                      (execChildren :
                        List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                          List Ix.Cert.Aggr.Recursion.ByteNode → Prop)
                      (children :
                        Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                          Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                      (calls :
                        Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                          Ix.Cert.Aggr.Recursion.ByteNode →
                            Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                      have R :=
                        Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
                          hvA hvV children calls;
                      ∀
                        (Class :
                          Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                            (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                        (κ : ℕ → ℕ → ℝ),
                        Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
                            (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                              (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA
                              (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                            R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
                            (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
                            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
                          ∀ (A : Type)
                            (adv :
                              Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q : ℕ),
                            (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (adv k) Q) →
                              ∀
                                (root :
                                  (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode),
                                Class A adv root →
                                  ∀ (d : ℕ),
                                    have NS :=
                                      Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                          (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA +
                                        Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                          (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV;
                                    ∃ (Valid :
                                      Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                        Ix.Cert.Aggr.Recursion.ByteNode → Prop)
                                      (ch :
                                      Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                        Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode),
                                      (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                          (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                          Valid l n →
                                            ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf
                                                execChildren kA kV n (ch l n)) ∧
                                        (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                            (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                            Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.Recursion.RecSystem.verifier R)
                                                l n →
                                              Ix.Cert.Aggr.Recursion.RecSystem.Good R l n →
                                                ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                                  ch l n = Ix.Cert.Aggr.Recursion.RecSystem.children R l n) ∧
                                          (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                              (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                              Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → ch l n = []) ∧
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun (r : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool)
                                                    (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) =>
                                                  Prod.snd r = true ∧
                                                    Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx ch
                                                      (root (Prod.fst r)) d l)
                                                (Ix.Cert.Aggr.Recursion.experiment
                                                  (Ix.Cert.Aggr.Recursion.RecSystem.verifier R)
                                                  (Ix.Cert.Aggr.Recursion.afterSetup
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default) TA
                                                      (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
                                                    adv)
                                                  root)
                                                [] ≤
                                              ∑ i : Bool,
                                                  Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                    (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default)
                                                    (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TA TV
                                                    (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                      (Cryptix.CertiFRI.Stark.System.withFixedCommit sysA default)
                                                      (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TA TV)
                                                    i
                                                    (NS +
                                                      (NS +
                                                          (Q +
                                                            Ix.Cert.Aggr.Recursion.RomVerifier.queries
                                                              (Ix.Cert.Aggr.Recursion.RecSystem.verifier R)) +
                                                        Ix.Cert.Aggr.Recursion.RomVerifier.queries
                                                          (Ix.Cert.Aggr.Recursion.RecSystem.verifier R))) +
                                                ∑ k : Fin d, κ (↑k) Q -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind
/-- info: @Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_depth_le_by_kind : ∀ {PA : Cryptix.CertiFRI.Stark.Profile}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (Cryptix.CertiFRI.Stark.System.withFixedCommit sysV default) TV)
      NV vV}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {execChildren :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop}
  {childrenR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
  {K : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup
      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
      κ₀ →
    Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
          Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
        Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
        (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
      ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
        (∀ (k : K), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (adv k) Q) →
          ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
            Class A adv root →
              ∀ (d : ℕ),
                ∃ (Valid : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Prop)
                  (children :
                  Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                    Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode),
                  (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                      Valid l n →
                        ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n
                            (children l n)) ∧
                    (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                        Ix.Cert.Aggr.Recursion.Accepts
                            (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                            l n →
                          Ix.Cert.Aggr.Recursion.RecSystem.Good
                              (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
                              l n →
                            ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = childrenR l n) ∧
                      (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                          Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = []) ∧
                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                            (fun (r : (K × A) × Bool) (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) =>
                              Prod.snd r = true ∧
                                Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx children (root (Prod.fst r)) d l)
                            (Ix.Cert.Aggr.Recursion.experiment
                              (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                              (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                            [] ≤
                          κ₀ Q + ∑ k : Fin d, κ (↑k) Q -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Aggr.RecursionPcdKinds.ix_consumer_depth_le_by_kind
/-- info: @WireBridge.AggrChildren.range_event_new_not_old : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idx : ℕ}
  {m : Ix.Cert.Aggr.Recursion.ByteNode},
  ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV m →
    ∀ {vk pre : List UInt8} {ls : List WireBridge.AggrChildren.RangeLeafPiece} {dd : Ix.Cert.IxVMBridge.Digest16},
      Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV (WireBridge.AggrChildren.rangeAssembledNode vk pre ls) →
        Ix.Cert.IxVMBridge.ClaimsFor idx dd
            (Prod.fst (Prod.snd (WireBridge.AggrChildren.rangeAssembledNode vk pre ls))) →
          ¬Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds dd →
            Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                (WireBridge.AggrChildren.vmBatches
                  [WireBridge.AggrChildren.AggrChild.aggr m, WireBridge.AggrChildren.AggrChild.range vk pre ls]) ∧
              ¬Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                  (WireBridge.AggrChildren.byteChildren
                    [WireBridge.AggrChildren.AggrChild.aggr m, WireBridge.AggrChildren.AggrChild.range vk pre ls]) -/
#guard_msgs (whitespace := lax) in
#check @WireBridge.AggrChildren.range_event_new_not_old
/-- info: @IxCCAiur.Compression.RunChain.not_forall_childAcceptedInCircuit_external : ∀ {dV dA : StarkWire.Digest32Words}
  {cs : List WireBridge.AggrChildren.AggrChild} {n : Ix.Cert.Aggr.Recursion.ByteNode} {out : List UInt8},
  WireBridge.AggrChildren.AggrChild.external n out ∈ cs →
    StarkWire.packDigest
          (StarkWire.blake3HashBytes (CompressWrapSpec.ofUInt8List (Array.toList (ByteArray.data (Prod.fst n))))) ≠
        dV →
      StarkWire.packDigest
            (StarkWire.blake3HashBytes (CompressWrapSpec.ofUInt8List (Array.toList (ByteArray.data (Prod.fst n))))) ≠
          dA →
        ¬∀ c ∈ WireBridge.AggrChildren.byteChildren cs, IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit dV dA c -/
#guard_msgs (whitespace := lax) in
#check @IxCCAiur.Compression.RunChain.not_forall_childAcceptedInCircuit_external
/-- info: @WireBridge.AggrChildren.not_ksLeafV_all_range : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (kA kV : Cryptix.CertiFRI.P3.Wire.Key)
  (sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idx : ℕ) (dV dA : StarkWire.Digest32Words)
  {vk pre : List UInt8} {ls : List WireBridge.AggrChildren.RangeLeafPiece},
  WireBridge.AggrChildren.RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre) ls →
    ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx
          (WireBridge.AggrChildren.rangeAssembledNode vk pre ls) →
      ∀ {ε : ℝ},
        ε < 1 →
          ¬Ix.Cert.Crypto.KnowledgeSoundAgainst
              (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx
                (WireBridge.AggrChildren.VmBatchNodeAccepted dV dA))
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV idx
                        (WireBridge.AggrChildren.VmBatchNodeAccepted dV dA))) =>
                True)
              ε -/
#guard_msgs (whitespace := lax) in
#check @WireBridge.AggrChildren.not_ksLeafV_all_range

end Refine.EndToEnd.Audit

