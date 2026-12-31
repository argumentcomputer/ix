import IxCCAiur.Compression.AggregatePure
import IxCCAiur.Compression.RecursionEntryPure
import IxCCAiur.Compression.CompressWrapCoreSpec
import Ix.Cert.Aggr.RecursionChain

/-! # The children of an aggregation step, by kind (`WireBridge.AggrChildren`)

The deployed aggregator (`MultiStark::ix_aggr`, 19 shapes) relates to the proofs below it in four
ways. `AggrChild` names them; `AggrChildAccepted dV dA` is what the circuit checks of each, with
the IxVM key digest `dV` and the aggregator's own key digest `dA` of the allowed blob.

* `vm n`: an IxVM batch verified whole by one child check, `aggr_load_sys(0)` then
  `aggr_verify_child` (shapes `0`, `2–9`, `13`, `14`, `18` with an IxVM child): the key bytes hash
  to `dV` and the decode/verify core accepts (`WholeVmAccepted`, `aggrVerifyChildBytes 0`).
* `range vk pre leaves`: an IxVM batch verified piecewise by a range tree (shapes `10–12`). The
  range root (shape `12`) holds the IxVM key bytes `vk` (hash `dV`) and the batch preamble `pre`
  (hash the statement's batch digest) and makes the batch-level checks (shard count, bounds, row
  budget, closure pairs and widths, balance, the one `verify_claim` claim); each range leaf (shape
  `10`) verifies the shard proofs of `[lo, hi)` against the same key and preamble; the joins
  (shape `11`) add adjacent residuals. `RangeAccepted` states this with the root's and the leaves'
  steps of the pure mirror and the tiling of `[0, k)` by the leaves' statements. The batch is never
  one child check: `rangeAssembledNode` is the node a whole verifier would read (the key, the
  claims of the preamble's headers, the canonical encoding of the preamble with the leaves' shard
  proofs). The leaves' key and preamble bytes are the root's: the circuit binds both by digest, so
  other bytes would be a BLAKE3 collision.
* `aggr n`: a recursive aggregation proof, `aggr_load_sys(1)` then `aggr_verify_child`: the key
  bytes hash to `dA` and the core accepts (`aggrVerifyChildBytes 1`).
* `external n out`: the external proof of shape `17` (`aggr_dynamic_link`). Its key is not one of
  the pinned digests: the circuit checks the uniform security envelope on the key's parameters,
  that the key's BLAKE3 address is the `vkDigest` of the node's output statement `out`, and that
  the core accepts (`ExternalAccepted`). What that key means is not fixed by the aggregator: the
  digest is exposed in the output statement, and the consumer of the root statement is
  responsible for it.

`VmBatchAccepted dV dA` is the one notion of an in-circuit-accepted IxVM batch: whole or
range-assembled. `vmBatches` lists the IxVM batches of a list of children as byte nodes (the
whole child itself, or the assembled node), and `VmBatchNodeAccepted dV dA n` says that `n` is the
batch of a child the circuit accepts as an IxVM batch.

Controls: `consumerFailsList_vmBatches_range` (a range-assembled batch with a false consumer
statement is in the event over `vmBatches`) and `not_consumerFailsList_byteChildren` (the event over
the byte-node children of the same range root, the earlier formulation, is false);
`ksLeafV_honest`, `not_ksLeafV_all`, `leafV_hypotheses_honest` instantiate the controls of
`RecursionChain` at the acceptance `VmBatchNodeAccepted`. -/

set_option autoImplicit false

namespace WireBridge.AggrChildren

open StarkWire CompressWrapPure RecursionEntryPure AggregatePure
open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionConsumer (ConsumerHolds)
open Ix.Cert.Aggr.RecursionChain (consumerFailsList ksLeaf leafAdv HonestRootExtractor)
open Ix.Cert.IxVMBridge (ClaimsFor Digest16)

/-! ## Bytes -/

/-- The bytes of a `ByteList` (each entry read modulo `256`). -/
def toBytes : ByteList → List UInt8
  | .nil => []
  | .cons b rest => b.toUInt8 :: toBytes rest

/-- The byte node of key, claims and proof byte lists. -/
def nodeOf (kb cb pb : List UInt8) : ByteNode := (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨pb.toArray⟩)

/-- The `ByteList` of a byte array. -/
def ofArr (a : ByteArray) : ByteList := CompressWrapSpec.ofUInt8List a.data.toList

/-! ## Range trees -/

/-- **One range leaf** (shape `10`): its output statement bytes (`aggr_parse_range`: batch digest,
`lo`, `hi`, residual) and its shard-proof bytes (a count, then that many shard proofs). -/
structure RangeLeafPiece where
  outputBytes : ByteList
  shardProofsBytes : ByteList
  deriving DecidableEq

/-- The step witness of a range leaf over the key bytes `vk` and preamble bytes `pre`. -/
def rangeLeafStep (vk pre : ByteList) (p : RangeLeafPiece) : AggrStepWitness :=
  { emptyStepWitness with
    shape := 10
    rangeVkBytes := vk
    rangePreambleBytes := pre
    outputBytes := p.outputBytes
    rangeShardProofsBytes := p.shardProofsBytes }

/-- **The leaves tile a range.** Walking the leaves' statements in order, each names the batch
`d` and starts where the previous one ended; the result is the end of the last one and the sum
of the residuals, or `none`. -/
def rangeTile (d : DigestBytes) : Nat → ExtGl → List RangeLeafPiece → Option (Nat × ExtGl)
  | lo, acc, [] => some (lo, acc)
  | lo, acc, p :: ps =>
    let s := aggrParseRange p.outputBytes
    if s.ok == 1 && digestBytesEq s.batchDigest d == 1 && glValBytes s.lo == lo then
      rangeTile d (glValBytes s.hi) (extAdd acc s.residual) ps
    else none

/-- **A batch accepted piecewise by a range tree.** There is a range-root step (shape `12`) the
pure mirror accepts, with allowed parameters pinning `dV` and `dA`, on the key bytes `vk` and the
preamble bytes `pre`; every leaf is a range-leaf step (shape `10`) the mirror accepts on the same
key and preamble; and the leaves' statements tile the range of the root's child statement
`(d, 0, k, r)` from `0` to its end `k`, with residuals summing to `r`. -/
def RangeAccepted (dV dA : Digest32Words) (vk pre : ByteList) (leaves : List RangeLeafPiece) :
    Prop :=
  ∃ (ap : AllowedParams) (allowedDigest outDigest : Digest32Words) (wR : AggrStepWitness),
    ap.ixvmVkDigest = dV ∧ ap.selfVkDigest = dA ∧
    wR.rangeVkBytes = vk ∧ wR.rangePreambleBytes = pre ∧
    verifyShapeRangeRoot 1 ap allowedDigest outDigest wR = 1 ∧
    (∀ p ∈ leaves, verifyShapeRangeLeaf 1 ap (packDigest (blake3HashBytes p.outputBytes))
      (rangeLeafStep vk pre p) = 1) ∧
    glValBytes (aggrParseRange wR.child0Preimage).lo = 0 ∧
    ∃ (hi : Nat) (acc : ExtGl),
      rangeTile (aggrParseRange wR.child0Preimage).batchDigest 0 extZero leaves = some (hi, acc) ∧
      hi = glValBytes (aggrParseRange wR.child0Preimage).hi ∧
      extEq acc (aggrParseRange wR.child0Preimage).residual = 1

/-- The shard proofs a leaf's proof bytes hold. -/
def leafShardProofs (p : RangeLeafPiece) : ShardProofList :=
  let c := readCount p.shardProofsBytes
  (readShardProofVecN c.rest c.val).val

/-- Concatenation of shard-proof lists. -/
def shardProofsAppend : ShardProofList → ShardProofList → ShardProofList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (shardProofsAppend xs ys)

/-- **The assembled batch**: the preamble's headers, messages and claimed values at `z₀`, with
the leaves' shard proofs in order. -/
def rangeAssembledBatch (vk pre : ByteList) (leaves : List RangeLeafPiece) : BatchProof :=
  let pp := aggrCheckPreamble (bytesToAddr pre) (readSystem vk).val.params.pinning pre
  { headers := pp.headers
    messages := pp.messages
    pinned := pp.pinned
    proofs := leaves.foldr (fun p acc => shardProofsAppend (leafShardProofs p) acc) .nil }

/-- **The node of a range-assembled batch**: the key bytes, the claims of the preamble's
headers, and the canonical encoding of the assembled batch at the key's pinning flag. -/
def rangeAssembledNode (vk pre : List UInt8) (leaves : List RangeLeafPiece) : ByteNode :=
  let vkL := CompressWrapSpec.ofUInt8List vk
  let preL := CompressWrapSpec.ofUInt8List pre
  let b := rangeAssembledBatch vkL preL leaves
  nodeOf vk (toBytes (encodeClaims (batchClaims b.headers)))
    (toBytes (encodeBatchProof (readSystem vkL).val.params.pinning b))

/-! ## The children -/

/-- **A child of an aggregation step, by kind.** -/
inductive AggrChild where
  /-- An IxVM batch verified whole by one child check of kind `0`. -/
  | vm (n : ByteNode)
  /-- An IxVM batch verified piecewise by a range tree: the IxVM key bytes and the preamble
  bytes of the range root, and the range leaves. -/
  | range (vk pre : List UInt8) (leaves : List RangeLeafPiece)
  /-- A recursive aggregation proof verified by one child check of kind `1`. -/
  | aggr (n : ByteNode)
  /-- The external proof of shape `17`, with the output statement bytes of the node. -/
  | external (n : ByteNode) (out : List UInt8)

/-- The child with the range leaves forgotten: what the node's own execution determines. -/
def AggrChild.skeleton : AggrChild → AggrChild
  | .range vk pre _ => .range vk pre []
  | c => c

/-- The IxVM batch of a child, as a byte node. -/
def AggrChild.batch? : AggrChild → Option ByteNode
  | .vm n => some n
  | .range vk pre leaves => some (rangeAssembledNode vk pre leaves)
  | _ => none

/-- The byte node of a child verified by one child check (no node for a range batch). -/
def AggrChild.byteNode? : AggrChild → Option ByteNode
  | .vm n => some n
  | .aggr n => some n
  | .external n _ => some n
  | .range _ _ _ => none

/-- The node of a child in the tree of proofs: the byte node of a child check, or the assembled
node of a range batch. -/
def AggrChild.node : AggrChild → ByteNode
  | .vm n => n
  | .range vk pre leaves => rangeAssembledNode vk pre leaves
  | .aggr n => n
  | .external n _ => n

/-- The IxVM batches of a list of children, whole or range-assembled. -/
def vmBatches (cs : List AggrChild) : List ByteNode := cs.filterMap AggrChild.batch?

/-- The byte nodes of the children verified by one child check each. -/
def byteChildren (cs : List AggrChild) : List ByteNode := cs.filterMap AggrChild.byteNode?

/-! ## What the circuit checks of each kind -/

/-- An IxVM batch verified whole: `aggr_load_sys(0)` and `aggr_verify_child` accept. -/
def WholeVmAccepted (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  aggrVerifyChildBytes 0 dV dA (ofArr n.1) (ofArr n.2.1) (ofArr n.2.2) = 1

/-- A recursive aggregation proof: `aggr_load_sys(1)` and `aggr_verify_child` accept. -/
def AggrAccepted (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  aggrVerifyChildBytes 1 dV dA (ofArr n.1) (ofArr n.2.1) (ofArr n.2.2) = 1

/-- **The external check of shape `17`**: the key bytes decode to a system that passes the
uniform security envelope, the output statement `out` parses as a dynamic-link statement whose
`vkDigest` is the BLAKE3 address of the key bytes, and the decode/verify core accepts the node
under that key. -/
def ExternalAccepted (n : ByteNode) (out : List UInt8) : Prop :=
  (readSystem (ofArr n.1)).ok = 1 ∧
    aggrAssertSecurityEnvelope (readSystem (ofArr n.1)).val.params = 1 ∧
    (aggrParseDynamicLink (CompressWrapSpec.ofUInt8List out)).ok = 1 ∧
    digestBytesEq (aggrParseDynamicLink (CompressWrapSpec.ofUInt8List out)).vkDigest
      (bytesToAddr (ofArr n.1)) = 1 ∧
    verifyBatchBytesCore 1 (ofArr n.1) (ofArr n.2.1) (ofArr n.2.2) = 1

/-- **An IxVM batch the circuit accepts**, whole or range-assembled. -/
def VmBatchAccepted (dV dA : Digest32Words) : AggrChild → Prop
  | .vm n => WholeVmAccepted dV dA n
  | .range vk pre leaves =>
    RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre) leaves
  | _ => False

/-- **What the circuit checks of a child**, by kind. -/
def AggrChildAccepted (dV dA : Digest32Words) : AggrChild → Prop
  | .vm n => WholeVmAccepted dV dA n
  | .range vk pre leaves =>
    RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre) leaves
  | .aggr n => AggrAccepted dV dA n
  | .external n out => ExternalAccepted n out

/-- **The node `n` is an IxVM batch the circuit accepts**: the batch of some child that
`VmBatchAccepted` holds of. -/
def VmBatchNodeAccepted (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  ∃ c : AggrChild, c.batch? = some n ∧ VmBatchAccepted dV dA c

theorem vmBatchAccepted_of_aggrChildAccepted {dV dA : Digest32Words} {c : AggrChild} {n : ByteNode}
    (hb : c.batch? = some n) (h : AggrChildAccepted dV dA c) : VmBatchAccepted dV dA c := by
  cases c with
  | vm m => exact h
  | range vk pre ls => exact h
  | aggr m => simp [AggrChild.batch?] at hb
  | external m o => simp [AggrChild.batch?] at hb

theorem mem_vmBatches {cs : List AggrChild} {n : ByteNode} :
    n ∈ vmBatches cs ↔ ∃ c ∈ cs, c.batch? = some n := by
  simp [vmBatches, List.mem_filterMap]

/-- The IxVM batches of whole IxVM children are their nodes. -/
theorem vmBatches_map_vm (ns : List ByteNode) : vmBatches (ns.map AggrChild.vm) = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    show n :: vmBatches (ns.map AggrChild.vm) = n :: ns
    rw [ih]

/-- Every IxVM batch of accepted children is accepted as an IxVM batch. -/
theorem vmBatchNodeAccepted_of_forall {dV dA : Digest32Words} {cs : List AggrChild}
    (h : ∀ c ∈ cs, AggrChildAccepted dV dA c) :
    ∀ n ∈ vmBatches cs, VmBatchNodeAccepted dV dA n := by
  intro n hn
  obtain ⟨c, hc, hb⟩ := mem_vmBatches.1 hn
  exact ⟨c, hb, vmBatchAccepted_of_aggrChildAccepted hb (h c hc)⟩

/-- **The range assembly (statement of the mirror-side lemma).** A batch accepted piecewise by a
range tree is accepted whole: the assembled node passes `aggr_load_sys(0)` and
`aggr_verify_child`. Taken as a hypothesis where the whole acceptance of a range batch is used. -/
structure RangeAssembly : Prop where
  whole : ∀ {dV dA : Digest32Words} {vk pre : List UInt8} {leaves : List RangeLeafPiece},
    RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk) (CompressWrapSpec.ofUInt8List pre)
      leaves → WholeVmAccepted dV dA (rangeAssembledNode vk pre leaves)

/-- Under the range assembly, every IxVM batch the circuit accepts, whole or range-assembled, is
accepted whole. -/
theorem wholeVmAccepted_of_vmBatchNodeAccepted (H : RangeAssembly) {dV dA : Digest32Words}
    {n : ByteNode} (h : VmBatchNodeAccepted dV dA n) : WholeVmAccepted dV dA n := by
  obtain ⟨c, hb, hc⟩ := h
  cases c with
  | vm m =>
    simp only [AggrChild.batch?, Option.some.injEq] at hb
    exact hb ▸ hc
  | range vk pre ls =>
    simp only [AggrChild.batch?, Option.some.injEq] at hb
    exact hb ▸ H.whole hc
  | aggr m => exact hc.elim
  | external m o => exact hc.elim

theorem skeleton_skeleton (c : AggrChild) : c.skeleton.skeleton = c.skeleton := by
  cases c <;> rfl

/-! ## Controls: range trees -/

/-- **A range-assembled batch with a false consumer statement is in the event.** If the children
`cs` contain a range batch whose assembled node is an IxVM node carrying the claim of
`verify_claim(dd)` with `¬ ConsumerHolds dd`, the consumer event over `vmBatches cs` holds. -/
theorem consumerFailsList_vmBatches_range {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idx : ℕ}
    {cs : List AggrChild} {vk pre : List UInt8} {ls : List RangeLeafPiece} {dd : Digest16}
    (hmem : AggrChild.range vk pre ls ∈ cs) (hV : IsVmNode kA kV (rangeAssembledNode vk pre ls))
    (hcl : ClaimsFor idx dd (rangeAssembledNode vk pre ls).2.1) (hnot : ¬ ConsumerHolds dd) :
    consumerFailsList kA kV idx (vmBatches cs) :=
  Or.inl ⟨_, mem_vmBatches.2 ⟨_, hmem, rfl⟩, dd, hV, hcl, hnot⟩

/-- **The byte-node children of a range root miss its batch.** A range root's children verified by
one child check each are its recursive range child `m`; if `m` is not an IxVM node, the consumer
event over them is false, whatever the range batch's statement. -/
theorem not_consumerFailsList_byteChildren {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idx : ℕ}
    {m : ByteNode} (hm : ¬ IsVmNode kA kV m) (vk pre : List UInt8) (ls : List RangeLeafPiece) :
    ¬ consumerFailsList kA kV idx (byteChildren [.aggr m, .range vk pre ls]) := by
  have hb : byteChildren [.aggr m, .range vk pre ls] = [m] := rfl
  rw [hb]
  rintro (⟨n, hn, -, hV, -⟩ | ⟨nB, hnB, -, -, -, -, hVB, -⟩)
  · rw [List.mem_singleton] at hn
    exact hm (hn ▸ hV)
  · rw [List.mem_singleton] at hnB
    exact hm (hnB ▸ hVB)

/-- **The range control.** For a range root with recursive child `m` (not an IxVM node) and a
range batch whose assembled node fails its consumer statement, the event over `vmBatches`
holds and the event over the byte-node children does not. -/
theorem range_event_new_not_old {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idx : ℕ} {m : ByteNode}
    (hm : ¬ IsVmNode kA kV m) {vk pre : List UInt8} {ls : List RangeLeafPiece} {dd : Digest16}
    (hV : IsVmNode kA kV (rangeAssembledNode vk pre ls))
    (hcl : ClaimsFor idx dd (rangeAssembledNode vk pre ls).2.1) (hnot : ¬ ConsumerHolds dd) :
    consumerFailsList kA kV idx (vmBatches [.aggr m, .range vk pre ls]) ∧
      ¬ consumerFailsList kA kV idx (byteChildren [.aggr m, .range vk pre ls]) :=
  ⟨consumerFailsList_vmBatches_range (by simp) hV hcl hnot,
    not_consumerFailsList_byteChildren hm vk pre ls⟩

/-! ## Controls: the leaf heuristic over accepted IxVM batches -/

section Leaf

open Ix.Cert.Crypto (Setting KsSpec KnowledgeSoundAgainst KnowledgeSoundWith)
open Ix.Cert.Aggr.RecursionPcdIx (VmChildStatement)
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)

/-- **Satisfiable.** The leaf assumption over accepted IxVM batches holds at error `0` against
the honest leaf adversaries. -/
theorem ksLeafV_honest {Ω : Type} [Fintype Ω] (S : Setting Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (dV dA : Digest32Words) :
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (VmBatchNodeAccepted dV dA))
      (ksLeaf S kA kV sysV TV idx (VmBatchNodeAccepted dV dA)).HonestAdversary 0 :=
  Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest _ _ _ _ _ _ _

/-- **Refutable by a range batch.** If some range-assembled batch the circuit accepts piecewise is
an IxVM node whose statement is false, the leaf assumption over accepted IxVM batches fails
against all adversaries at every error below `1`. -/
theorem not_ksLeafV_all_range {Ω : Type} [Fintype Ω] [Nonempty Ω] (S : Setting Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (dV dA : Digest32Words) {vk pre : List UInt8} {ls : List RangeLeafPiece}
    (hacc : RangeAccepted dV dA (CompressWrapSpec.ofUInt8List vk)
      (CompressWrapSpec.ofUInt8List pre) ls)
    (hbad : ¬ VmChildStatement kA kV sysV TV idx (rangeAssembledNode vk pre ls))
    {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (VmBatchNodeAccepted dV dA))
      (fun _ => True) ε :=
  Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all S kA kV sysV TV idx _
    [rangeAssembledNode vk pre ls]
    (fun c hc _ => by
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨.range vk pre ls, rfl, hacc⟩)
    ⟨_, List.mem_singleton_self _, hbad⟩ hε

/-- **Joint satisfiability.** The root assumption, the leaf assumption over accepted IxVM
batches and the closure hold jointly at error `0` for the honest classes of
`RecursionChain.leaf_hypotheses_honest`, with no hypothesis on which batches the circuit
accepts. -/
theorem leafV_hypotheses_honest {Ω : Type} [Fintype Ω] (Kr : KsSpec Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (dV dA : Digest32Words) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) :
    KnowledgeSoundWith Kr (fun A => ∃ E, HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E)
        (HonestRootExtractor Kr kA kV sysV TV idx childrenOf) 0 ∧
      KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx (VmBatchNodeAccepted dV dA))
        (ksLeaf Kr.setting kA kV sysV TV idx (VmBatchNodeAccepted dV dA)).HonestAdversary 0 ∧
      ∀ A E, (∃ E', HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E') →
        HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E →
        (ksLeaf Kr.setting kA kV sysV TV idx (VmBatchNodeAccepted dV dA)).HonestAdversary
          (leafAdv Kr kA kV sysV TV idx (VmBatchNodeAccepted dV dA) childrenOf A E) :=
  Ix.Cert.Aggr.RecursionChain.leaf_hypotheses_honest Kr kA kV sysV TV idx _ childrenOf

end Leaf

end WireBridge.AggrChildren
