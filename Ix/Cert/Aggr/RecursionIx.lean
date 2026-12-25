import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.Shapes
import CryptixProofs.CertiFRI.P3.KeyChecks

set_option autoImplicit false

/-! # The aggregation and IxVM nodes of the tree (`Ix.Cert.Aggr.RecursionIx`)

Definitions and facts about the two-key tree of `Ix.Cert.Aggr.RecursionPinned` at the aggregation
key `kA` (the program `MultiStark.aggregateProgram`, entry `MultiStark::ix_aggr`, digest
`pinnedAggregateDigest`) and the IxVM key `kV`, both with fixed traces.

* `IsAggrNode`, `IsVmNode`: the family of a node's key.
* `LeafHolds kV sysV TV n`: `BatchStatementHoldsFieldPlainBase` for the IxVM key's fixed traces at
  the node's decoded preamble: there are tables over the base field `Goldilocks` whose fixed
  columns are the fixed traces, every constraint vanishes on every row in `ZMod p`, and the lookup
  messages balance in the field against the claims. It is the statement
  `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight` concludes for
  one proof, the form the IxVM bridge consumes; a valid extracted witness gives it
  (`leafHolds_of_good`).
* `checked_hyps`: CertiFRI's key checker of generated keys (`Profile.keyChecksPinned` at the binary
  preset) gives every hypothesis of CertiFRI's keyed and two-key knowledge theorems.
* `verifyBatchBytes_family`: on the bytes of a member of a key's family, `verifyBatchBytes` accepts
  only what the pinned byte-level verifier of the key's Aiur profile accepts with keyed BLAKE3.

## The children of an aggregation execution

* `ChildArgsDecode preparedA dec childrenOf`: on every accepting `ix_aggr` execution, `childrenOf`
  is the list, in call order, of the byte strings its `Aggregation::aggr_verify_child` calls
  consume, read by the decoder `dec`. The decoder is not defined: the observed source semantics
  does not record `hint` values, through which the program reads its IO channels (see the
  docstring). Controls: `not_childArgsDecode_nil`, `not_childArgsDecode_of_ne`; the count
  `length_childrenOf_of_childArgsDecode` is a consequence.
* `AggregateExecution`: the valid aggregation witness of a node is an accepting `ix_aggr`
  execution whose children are the node's. It says nothing about how the circuit's child
  verification relates to any other verifier.
-/

namespace Ix.Cert.Aggr.RecursionIx

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)

/-- The node is under the aggregation key: its key is `keyWith kA d` for some root `d`. -/
def IsAggrNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some true

/-- The node is under the IxVM key and not under the aggregation key. -/
def IsVmNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some false

/-- **The statement of an IxVM node**: the decoded preamble of its proof satisfies
`BatchStatementHoldsFieldPlainBase` for the IxVM template system `sysV` and fixed traces `TV`,
with base-field tables read in `ZMod p` through `Goldilocks.toZMod`, at the bounds of the key's
Aiur profile. -/
def LeafHolds (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (n : ByteNode) : Prop :=
  BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
    (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble

/-! ## The children of an aggregation execution -/

/-- The source name of the aggregator's child check, `Aggregation::aggr_verify_child(sys, key)`. -/
def childCheckName : String := "Aggregation::aggr_verify_child"

/-- The child checks among the calls of an execution, in call order. -/
def childChecks (cs : List (Aiur.Generic.SourceSemantics.Call Fp)) :
    List (Aiur.Generic.SourceSemantics.Call Fp) :=
  cs.filter (·.name == childCheckName)

/-- The nodes a decoder `dec` reads off the child checks of the calls `cs`: the `i`-th is
`dec cs i`, for `i` below the number of child checks. -/
def decodedChildren (dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)) : List ByteNode :=
  (List.range (childChecks cs).length).map (dec cs)

/-- **The children of an aggregation execution are the byte strings its child checks consume.**
For every accepting execution of `MultiStark::ix_aggr` (on any public inputs) with calls `cs`,
`childrenOf cs` is the list, in call order, of the nodes `dec cs i`: for the `i`-th call of
`Aggregation::aggr_verify_child` in `cs`, the key bytes the preceding `Aggregation::aggr_load_sys`
read from channel `1`, the claims bytes the child check read from channel `2`, and the proof bytes
`StarkVerifier::verify_batch_at` read from channel `0`, as `(key, claims, proof)`.

The decoder `dec` is the part that is not defined here. The observed source semantics
(`Aiur.Generic.SourceSemantics.ObsFn`) records each call's name, arguments and entry heap, but a
`hint` (the only way the program reads an IO channel) returns an unrecorded value. The key and
claims bytes do appear in the calls, as the `Bytes::Stream` arguments of
`SystemDeserialize::read_system` and `StarkVerifier::read_claims`, so reading them needs a decoder
of stream values in the entry heap; the proof bytes never do: `ProofDeserialize::read_batch` reads
them through hints and passes on only the parsed batch, so reading them back needs the inverse of
`read_batch` on CertiFRI's pinned wire format (or a source semantics that records each hint value
with its channel and index). With such a decoder fixed, this Prop pins `childrenOf`; for any fixed
`dec` it rejects a child map that drops a child check (`not_childArgsDecode_nil`) or returns any
other list, of the right length or not (`not_childArgsDecode_of_ne`). The number of children
equal to the number of child checks (`length_childrenOf_of_childArgsDecode`) is a consequence,
not the content. -/
def ChildArgsDecode (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) : Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs → childrenOf cs = decodedChildren dec cs

/-- The number of children of an accepting execution is the number of its child checks. -/
theorem length_childrenOf_of_childArgsDecode
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : ChildArgsDecode preparedA dec childrenOf) {args : List (Aiur.SourceValue Fp)}
    {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs) :
    (childrenOf cs).length = (childChecks cs).length := by
  rw [h args value heap cs hobs, decodedChildren, List.length_map, List.length_range]

/-- **Control.** A child map that returns, on some accepting execution, any list other than the
decoded one (for instance an unrelated list of the same length) violates `ChildArgsDecode`. -/
theorem not_childArgsDecode_of_ne
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs)
    (hne : childrenOf cs ≠ decodedChildren dec cs) :
    ¬ ChildArgsDecode preparedA dec childrenOf :=
  fun h => hne (h args value heap cs hobs)

/-- **Control.** The child map with no children violates `ChildArgsDecode` as soon as some
accepting execution makes a child check. -/
theorem not_childArgsDecode_nil
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs)
    (hc : ∃ c ∈ cs, c.name = childCheckName) :
    ¬ ChildArgsDecode preparedA dec fun _ => [] := by
  refine not_childArgsDecode_of_ne hobs fun h => ?_
  obtain ⟨c, hc, hn⟩ := hc
  have hmem : c ∈ childChecks cs := List.mem_filter.2 ⟨hc, by simp [hn]⟩
  have hlen := congrArg List.length h
  simp only [List.length_nil, decodedChildren, List.length_map, List.length_range] at hlen
  exact List.ne_nil_of_mem hmem (List.eq_nil_of_length_eq_zero hlen.symm)

/-- **The aggregator's executions determine the children.** For the prepared aggregation program
`preparedA` and the recursive system `R` of the tree, with `isAggr` the nodes under the
aggregation key:

* `leaf`: a node not under the aggregation key has no children;
* `execution`: the valid witness extracted from a log for an aggregation node is an accepting
  execution of `MultiStark::ix_aggr` on the public inputs `argsOf` of the node's claims, with calls
  `cs`, and the node's children are `childrenOf cs`.

With `ChildArgsDecode preparedA dec childrenOf`, the children are the byte strings the child checks
of that execution consume. Nothing here says that the circuit's child verification agrees with
any other verifier. -/
structure AggregateExecution
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness on an accepted node is an accepting execution of
  `MultiStark::ix_aggr` that determines the node's children. -/
  execution : ∀ l n, isAggr n → Accepts R.verifier l n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧ R.children l n = childrenOf cs

/-- A valid extracted witness of an IxVM node gives its statement. -/
theorem leafHolds_of_good {PA : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {l : Log ByteAns} {n : ByteNode} (hV : IsVmNode kA kV n)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA sysV TA TV l n) : LeafHolds kV sysV TV n :=
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds (hG false hV)

/-- **CertiFRI's key checker of a generated key gives the hypotheses of its keyed knowledge
theorems.** `Profile.keyChecksPinned .binary key T false true` at the key's Aiur profile, with
`sys` the pinned system of the key's template, gives the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` (and of its
two-key form) on the template `key`, the system `sys` and the fixed traces `T`; the `plain` flag
gives `Admissible.constraintsPlainOk`. -/
theorem checked_hyps {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hchk : (aiurProfile key).keyChecksPinned .binary key T false true = true)
    (hs : (templateKey key).toPinnedSystem = some sys) :
    key.wireOk = true ∧ (keyWith key default).check = true ∧
      (keyWith key default).toPinnedSystem = some sys ∧ fixedTraceOk sys T = true ∧
      (aiurProfile key).multiArity = false ∧ (aiurProfile key).fri.logBlowup = 2 ∧
      128 ≤ (aiurProfile key).fri.numQueries ∧ (aiurProfile key).fri.queryPowBits = 20 ∧
      (aiurProfile key).fri.commitPowBits ≤ 64 ∧ sys.admissible = true ∧
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile key).bounds sys =
        true ∧
      Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true ∧
      Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true := by
  obtain ⟨sys', hks', hw, hck, hT, hsys⟩ := Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinned_spec hchk
  have hks : (keyWith key default).toPinnedSystem = some sys := hs
  obtain rfl : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  obtain ⟨-, hfri, hadm, hpin, hmain, -, hpl⟩ := Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsys
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Cryptix.CertiFRI.Stark.Preset.friOk_binary hfri
  exact ⟨hw, hck, hks, hT, hma, hbl, hqn, hqpow, hcpow, hadm, hpin, hmain, hpl rfl⟩

/-- `verifyBatchBytes` on the bytes of a member of a key's family accepts only what the pinned
byte-level verifier of the key's Aiur profile accepts with keyed BLAKE3. -/
theorem verifyBatchBytes_family {key : Key} (hkey : keyOk key = true)
    (hw : key.wireOk = true) (hck : (keyWith key default).check = true) (d : Digest)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
      (encodeKey (keyWith key d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes =
        true := by
  obtain ⟨hpin, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have h' := verifyBatchBytes_pinnedOf hdec (by simpa [keyWith] using hpin) h
  rwa [aiurProfile_keyWith hbs d] at h'

/-- Ix's batch policy does not read the commitment root of the key. -/
private theorem batchPolicyOk_keyWith_root (k : Key) (d : Digest) (mb pb : ByteArray) :
    batchPolicyOk (keyWith k d) mb pb = batchPolicyOk k mb pb := rfl

/-- **A node the deployed verifier accepts passes the gate of the tree's verifier.**
`verifyBatchBytes` on the bytes of a member of a key's family accepts only nodes that pass
`familyGate` at that key: the family membership is the hypothesis, the pinned byte-level
verifier accepts with keyed BLAKE3 (`verifyBatchBytes_family`), and the deployed verifier checks
Ix's batch policy itself (`verifyBatchBytes_pinned_eq_true`). The policy check added to
`familyGate` therefore refuses no node the deployed verifier accepts. -/
theorem familyGate_of_verifyBatchBytes {key : Key} (hkey : keyOk key = true)
    (hw : key.wireOk = true) (hck : (keyWith key default).check = true) (d : Digest)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true) :
    familyGate (aiurProfile key) key proofMessagesBytes
      (encodeKey (keyWith key d), claimsBytes, proofBytes) = true := by
  refine familyGate_eq_true_iff.mpr ⟨⟨d, rfl⟩,
    ⟨_, verifyBatchBytes_family hkey hw hck d claimsBytes proofBytes maxLogDeg? h⟩, ?_⟩
  obtain ⟨hpin, -⟩ := keyOk_checks hkey
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have hpol := (verifyBatchBytes_pinned_eq_true hdec (by simpa [keyWith] using hpin) h).2.1
  rwa [batchPolicyOk_keyWith_root] at hpol

end Ix.Cert.Aggr.RecursionIx
