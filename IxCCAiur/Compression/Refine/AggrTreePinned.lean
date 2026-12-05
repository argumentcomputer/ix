import IxCCAiur.Compression.AggregateSpec
import IxCCAiur.Compression.WireBridge.RecursiveClosed

/-!
# Pinned Child-Proof Bridge & Aggregation Tree Theorem

Connects the pure 19-shape aggregation tree builder (`AggregateSpec.buildPureAcceptedAggrTree`)
to CertiFRI's weak pinned byte verifier (`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak`)
via `WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived` and
`WireBridge.restDerivedBQ_weak_of_root`.

Key definitions and theorems (in `namespace AggregateSpec`):
- `ChildPinnedAdmissible`: concrete byte-level and pinned-key admissibility conditions on a
  `ChildProofWitness` (40-bit stream bounds, single-claim check, key decoding, `Pinned.keyOk`,
  `FixedTables.programKeyBoundsOk`, and `KeyBounds.claimLenOk`).
- `PinnedChildProof` & `pinnedChildProof_of_pure`: upgrades any `PureVerifiedChild w` satisfying
  `ChildPinnedAdmissible w` to `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak = true`.
- `PinnedAcceptedAggrTree`: 19-shape accepted aggregation witness tree carrying concrete
  `PinnedChildProof` at every child proof, `ShardsAllAccepted` at every Shape 10 range leaf,
  and `SecurityEnvelopeOk` + exact `Address.blake3Pure` key digest equality at every Shape 17
  external dynamic link.
- `PureAcceptedAggrTree.toPinnedAcceptedAggrTree`: upgrades any `PureAcceptedAggrTree` whose
  child witnesses satisfy `ChildPinnedAdmissible` to a `PinnedAcceptedAggrTree`.
- `verifyAggregateRoot_to_acceptedAggrTree`: given `verifyAggregateRoot allowedDigest outClaimDigest t = 1`,
  an `AggrTreeBuildCtx`, and `AllTreeChildrenPinnedAdmissible t`, constructs a `PinnedAcceptedAggrTree`,
  `Aggr.AggrDerivation19`, and `Aggr.AggrNodeHolds`.

What this does and does not show. Every recursive step is built from the circuit checks, with
no lifting hypothesis per node; but the theorem holds for every `ctx : AggrTreeBuildCtx`, and
nothing in the tree constructs one. Its fields are the assumptions: decoders from digests to
statements, `AggrTreeCommitments` (the decoded address, eval, linked and catalog sets are the
ones the canonical trees, node hashes and Merkle paths commit to: binding properties of BLAKE3
that no theorem here proves), `AggrTreeWireStmts` and the leaf facts `AggrTreeLeafProps`. Until
2026-12-05 `AggrTreeCommitments` also had `addrSet_distinct`, which contradicts
`addrSet_nodeHash` (`aggrNodeHash z z` and `z` get the same set), so no `ctx` could exist and
the theorem was vacuous; that field is gone. That the remaining fields can be satisfied
together is not shown.
-/

set_option autoImplicit false

namespace AggregateSpec

open StarkWire CompressWrapPure CompressWrapSpec AggregatePure

private theorem validBytes_of_canonicalBytes : ∀ {xs : ByteList},
    VerifierEntries.canonicalBytes xs → ValidBytes xs
  | .nil, _ => trivial
  | .cons _ _, ⟨hb, hr⟩ => ⟨hb, validBytes_of_canonicalBytes hr⟩

/-- Plain BLAKE3 equivalence between `Address.blake3Pure` on `byteListToByteArray bs`
and `digestBytesToAddress (bytesToAddr bs)` on any valid byte stream of length `≤ 1024 * 2^64`. -/
theorem address_blake3Pure_eq_bytesToAddr {bs : ByteList} (hv : ValidBytes bs)
    (hlen : byteListLen bs ≤ 1024 * 2 ^ 64) :
    _root_.Address.blake3Pure (byteListToByteArray bs) = digestBytesToAddress (bytesToAddr bs) := by
  have hpure := blake3HashBytes_eq_pure hv hlen
  unfold digestBytesToAddress bytesToAddr digestBytesToUInt8List
  rw [digest32ToDigestBytes_toUInt8List, byteListToUInt8List, List.append_nil]
  change _root_.Address.blake3Pure (byteListToByteArray bs) =
    ⟨⟨(digest32ToBytes (blake3HashBytes bs)).toList.toArray⟩⟩
  rw [hpure]
  unfold _root_.Address.blake3Pure Blake3.Pure.hash byteListToByteArray
  change (⟨⟨(Blake3.Pure.digest (byteListToUInt8List bs)).toArray⟩⟩ : _root_.Address) = _
  generalize Blake3.Pure.digest (byteListToUInt8List bs) = v
  cases v
  simp

/-- Concrete byte-level and pinned-key admissibility conditions for a `ChildProofWitness`:
the key, claims, and proof streams fit the 40-bit stream bound, the claims stream carries
at most one claim within the key's lookup bound, and the key decodes and passes `Pinned.keyOk`
and `FixedTables.programKeyBoundsOk`. -/
structure ChildPinnedAdmissible (w : ChildProofWitness) : Prop where
  streamsFit : VerifierEntries.streamsFit w.vkBytes w.claimsBytes w.proofBytes = true
  claimsAtMostOne : WireBridge.claimsAtMostOneOk (readSystem w.vkBytes).val
    (readClaims w.claimsBytes).val = 1
  keyPinned : ∃ vkKey : CertiFri.P3.Wire.Key,
    CertiFri.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey ∧
    Ix.Cert.MultiStark.Pinned.keyOk vkKey = true
  boundsOk : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (byteListToByteArray w.vkBytes) = true

/-- Helper constructing `ChildPinnedAdmissible` from the aggregator's single-claim check
`aggrOnlyClaim` and `KeyBounds.claimLenOk` on any `PureVerifiedChild`. -/
theorem ChildPinnedAdmissible.of_onlyClaim {w : ChildProofWitness} {vkKey : CertiFri.P3.Wire.Key}
    (hp : PureVerifiedChild w)
    (hfit : VerifierEntries.streamsFit w.vkBytes w.claimsBytes w.proofBytes = true)
    (hone : (aggrOnlyClaim (readClaims w.claimsBytes).val).ok = 1)
    (hdec : CertiFri.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk vkKey = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (byteListToByteArray w.vkBytes) = true)
    (hclLen : Ix.Cert.MultiStark.KeyBounds.claimLenOk vkKey
      (u64ListLen (aggrOnlyClaim (readClaims w.claimsBytes).val).claim) = true) :
    ChildPinnedAdmissible w := by
  have hf := hfit
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have hvkValid : ValidBytes w.vkBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.1.1).2
  have hclValid : ValidBytes w.claimsBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.1.2).2
  have hprValid : ValidBytes w.proofBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.2).2
  have hkb : WireBridge.ofBytes (byteListToByteArray w.vkBytes).data.toList = w.vkBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hvkValid
  have hcb : WireBridge.ofBytes (byteListToByteArray w.claimsBytes).data.toList = w.claimsBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hclValid
  have hpb : WireBridge.ofBytes (byteListToByteArray w.proofBytes).data.toList = w.proofBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hprValid
  set stmt := computeStatementDigest w.vkBytes w.claimsBytes
  have hroot : verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
      (WireBridge.ofBytes (byteListToByteArray w.vkBytes).data.toList)
      (WireBridge.ofBytes (byteListToByteArray w.claimsBytes).data.toList)
      (WireBridge.ofBytes (byteListToByteArray w.proofBytes).data.toList) = 1 := by
    rw [hkb, hcb, hpb]; exact hp.root_ok
  obtain ⟨hrel, -, -, -⟩ := WireBridge.verifyRootBytesWithFloor_decoders hroot hdec
  rw [hkb] at hrel
  exact ⟨hfit, WireBridge.claimsAtMostOneOk_of_onlyClaim hrel hone rfl hclLen,
    ⟨vkKey, hdec, hkey⟩, hbounds⟩

/-- A child Multi-STARK proof witness certified both by the pure mirror (`PureVerifiedChild`)
and by CertiFRI's weak pinned byte verifier (`Pinned.verifyBatchBytesPinnedWeak = true`). -/
structure PinnedChildProof (w : ChildProofWitness) : Prop where
  pure : PureVerifiedChild w
  keyPinned : ∃ vkKey : CertiFri.P3.Wire.Key,
    CertiFri.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey ∧
    Ix.Cert.MultiStark.Pinned.keyOk vkKey = true
  boundsOk : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (byteListToByteArray w.vkBytes) = true
  pinnedWeak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak
    (byteListToByteArray w.vkBytes)
    (byteListToByteArray w.claimsBytes)
    (byteListToByteArray w.proofBytes) = true

/-- Concrete mirror-to-CertiFRI child-proof bridge: every `PureVerifiedChild w` satisfying
`ChildPinnedAdmissible w` passes `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak`. -/
theorem pinnedChildProof_of_pure {w : ChildProofWitness}
    (hp : PureVerifiedChild w) (ha : ChildPinnedAdmissible w) :
    PinnedChildProof w := by
  obtain ⟨vkKey, hdec, hkey⟩ := ha.keyPinned
  have hf := ha.streamsFit
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have hvkValid : ValidBytes w.vkBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.1.1).2
  have hclValid : ValidBytes w.claimsBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.1.2).2
  have hprValid : ValidBytes w.proofBytes :=
    validBytes_of_canonicalBytes ((VerifierEntries.inputFits_iff _).mp hf.2).2
  let kb := byteListToByteArray w.vkBytes
  let cb := byteListToByteArray w.claimsBytes
  let pb := byteListToByteArray w.proofBytes
  have hkb : WireBridge.ofBytes kb.data.toList = w.vkBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hvkValid
  have hcb : WireBridge.ofBytes cb.data.toList = w.claimsBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hclValid
  have hpb : WireBridge.ofBytes pb.data.toList = w.proofBytes := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]; exact ofUInt8List_byteListToUInt8List hprValid
  set stmt := computeStatementDigest w.vkBytes w.claimsBytes
  have hroot : verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
      (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1 := by
    rw [hkb, hcb, hpb]; exact hp.root_ok
  have hfit : VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = true := by
    rw [hkb, hcb, hpb]; exact ha.streamsFit
  have hone : WireBridge.claimsAtMostOneOk (readSystem (WireBridge.ofBytes kb.data.toList)).val
      (readClaims (WireBridge.ofBytes cb.data.toList)).val = 1 := by
    rw [hkb, hcb]; exact ha.claimsAtMostOne
  have hdec' : CertiFri.P3.Wire.decodeKey kb = some vkKey := hdec
  have hrest := WireBridge.restDerivedBQ_weak_of_root hroot hfit hdec' hkey ha.boundsOk
  have hstrict : WireBridge.verifyRootBytesStrictDerivedWeak 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7 kb cb pb = true := by
    simp only [WireBridge.verifyRootBytesStrictDerivedWeak, WireBridge.verifyRootBytesStrictDerivedQ,
      hdec', hroot, hone, hrest, beq_self_eq_true, Bool.and_self]
  exact ⟨hp, ⟨vkKey, hdec, hkey⟩, ha.boundsOk,
    WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived hstrict hdec' hkey ha.boundsOk⟩

/-- Inductive 19-shape accepted aggregation witness tree carrying concrete `PinnedChildProof`
(`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak = true`) at every child proof,
`ShardsAllAccepted` at every Shape 10 range leaf, and `SecurityEnvelopeOk` + exact
`Address.blake3Pure` key digest equality at every Shape 17 external dynamic link. -/
inductive PinnedAcceptedAggrTree
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop) :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry → Type where
  | leaf {mode S A Ax EvalA} {w : ChildProofWitness} :
      PinnedChildProof w →
      _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  | bindingLeaf {b : _root_.Address} {w : ChildProofWitness} :
      PinnedChildProof w →
      sem.BindingValid b →
      PinnedAcceptedAggrTree sem batchClaim (.bindingStmt b)
  | evalDischargerLeaf {b : _root_.Address} {Ax : _root_.Address → Prop}
      {e : Ix.DynamicLink.EvalAssumption} {w : ChildProofWitness} :
      PinnedChildProof w →
      sem.EvalValid b Ax e →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt b Ax e)
  | wrap {stmt} {w : ChildProofWitness} :
      (isAggrChild : Bool) →
      PinnedChildProof w →
      PinnedAcceptedAggrTree sem batchClaim stmt →
      PinnedAcceptedAggrTree sem batchClaim stmt
  | pairFlat {mode SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      _root_.Aggr.JoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  | pairStructural {mode SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      _root_.Aggr.StructuralJoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  | rangeLeaf {batchId lo hi : Nat} {sys : SysKey} {headers : ShardHeaderList}
      {proofs : ShardProofList} {pinned : OpenedRound} {input : ByteList} {lch fch z0 : ExtGl} :
      lo ≤ hi →
      shardProofListLen proofs = hi - lo →
      ShardsAllAccepted sys (shardHeaderListTake (hi - lo) headers) proofs pinned lo input lch fch z0 →
      PinnedAcceptedAggrTree sem batchClaim
        (.rangeStmt batchId lo hi
          (_root_.Aggr.rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi))
  | rangeJoin {batchId lo mid hi : Nat} {rL rR : Ix.Cert.MultiStark.K} {wL wR : ChildProofWitness} :
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim (.rangeStmt batchId lo mid rL) →
      PinnedAcceptedAggrTree sem batchClaim (.rangeStmt batchId mid hi rR) →
      PinnedAcceptedAggrTree sem batchClaim
        (.rangeStmt batchId lo hi (sem.residualMonoid.add rL rR))
  | rangeRoot {batchId : Nat} {r : Ix.Cert.MultiStark.K} {mode S A Ax EvalA} {w : ChildProofWitness} :
      mode.isLinked = false →
      PinnedChildProof w →
      PinnedAcceptedAggrTree sem batchClaim (.rangeStmt batchId 0 (sem.shardCount batchId) r) →
      sem.residualMonoid.add (sem.messagesAcc batchId) r = sem.residualMonoid.zero →
      batchClaim batchId mode S A Ax EvalA →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  | dischargeBinding {b S A Ax} {wC wB : ChildProofWitness} :
      (isAggrChild : Bool) →
      PinnedChildProof wC → PinnedChildProof wB →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv (.assumedBinding b) S A Ax (fun _ => False) (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.bindingStmt b) →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv (.validated b) S A Ax (fun _ => False) (fun _ => False))
  | crossBinding {modeL modeR : _root_.Aggr.ValidatorMode _root_.Address} {k : _root_.Address}
      {SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv modeL SL AL AxL (fun _ => False) (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv modeR SR AR AxR (fun _ => False) (fun _ => False)) →
      modeL.isBindingDischarged = true →
      modeR.isBindingDischarged = true →
      (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) →
      (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) →
      _root_.Aggr.StructuralJoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv (.literalClass k) Sout Aout AxOut (fun _ => False) (fun _ => False))
  | catalogJoin {membersL membersR membersOut :
        (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
      {stmtL stmtR} {wL wR : ChildProofWitness} :
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim stmtL →
      PinnedAcceptedAggrTree sem batchClaim stmtR →
      ((∃ mode S Ax, stmtL = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersL m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtL = .catalogStmt membersL) →
      ((∃ mode S Ax, stmtR = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersR m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtR = .catalogStmt membersR) →
      (∀ m, membersOut m ↔ membersL m ∨ membersR m) →
      PinnedAcceptedAggrTree sem batchClaim (.catalogStmt membersOut)
  | dynamicLink {stmt : Ix.DynamicLink.DynamicLinkStatement} {wExt : ChildProofWitness} :
      PinnedChildProof wExt →
      Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams (readSystem wExt.vkBytes).val.params) →
      _root_.Address.blake3Pure (byteListToByteArray wExt.vkBytes) = stmt.circuit.vkDigest →
      (bridgeCert? : Option { wB : ChildProofWitness // PinnedChildProof wB }) →
      (stmt.bridge?.isSome → bridgeCert?.isSome) →
      sem.DynamicLinkValid stmt →
      PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt stmt)
  | dischargeEvalStep {mode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore EvalAfter Linked e₀} {wC wD : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wD →
      mode.canDischargeEval = true →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore Linked) →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore EvalAfter e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A AxOut EvalAfter Linked)
  | dischargeEvalAll {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore e₀} {wC wD : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wD →
      mode.dischargeAllEvals = some outMode →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv outMode S A AxOut (fun _ => False) (fun _ => False))
  | dischargeEvalLinkedFinal {mode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore Linked e₀} {wC wD : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wD →
      mode.isLinked = true →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore Linked) →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A AxOut (fun _ => False) Linked)
  | dischargeEvalViaDynamicLink {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax EvalBefore EvalAfter LinkedBefore LinkedAfter stmt e₀ entry} {wC wDL : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wDL →
      mode.toLinkedMode = some outMode →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalBefore LinkedBefore) →
      PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt stmt) →
      _root_.Aggr.EvalRemoveRel EvalBefore EvalAfter e₀ →
      sem.LinkedRecords stmt mode.bindingOf e₀ entry →
      _root_.Aggr.LinkedMergeRel LinkedBefore entry LinkedAfter →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv outMode S A Ax EvalAfter LinkedAfter)

/-- Count of Shape 18 Mode 3a external dynamic-link discharge steps in a `PinnedAcceptedAggrTree`. -/
def PinnedAcceptedAggrTree.dynamicLinkDischarges
    {sem batchClaim stmt} : PinnedAcceptedAggrTree sem batchClaim stmt → Nat
  | .leaf _ _ | .bindingLeaf _ _ | .evalDischargerLeaf _ _ | .rangeLeaf _ _ _
  | .dynamicLink _ _ _ _ _ _ => 0
  | .wrap _ _ t | .rangeRoot _ _ t _ _ => t.dynamicLinkDischarges
  | .pairFlat _ _ _ _ _ tL tR _ _ | .pairStructural _ _ _ _ _ tL tR _ _
  | .rangeJoin _ _ tL tR | .dischargeBinding _ _ _ tL tR
  | .crossBinding _ _ tL tR _ _ _ _ _ _ | .catalogJoin _ _ tL tR _ _ _
  | .dischargeEvalStep _ _ _ tL tR _ _ | .dischargeEvalAll _ _ _ tL tR _ _
  | .dischargeEvalLinkedFinal _ _ _ tL tR _ _ =>
      tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .dischargeEvalViaDynamicLink _ _ _ tC tDL _ _ _ =>
      1 + tC.dynamicLinkDischarges + tDL.dynamicLinkDischarges

/-- Every `PinnedAcceptedAggrTree` refines unconditionally into `Aggr.AggrDerivation19`. -/
theorem PinnedAcceptedAggrTree.toDerivation19
    {sem batchClaim stmt} (t : PinnedAcceptedAggrTree sem batchClaim stmt) :
    _root_.Aggr.AggrDerivation19 sem batchClaim stmt := by
  induction t with
  | leaf _ hL => exact .leaf hL
  | bindingLeaf _ hB => exact .bindingLeaf hB
  | evalDischargerLeaf _ hE => exact .evalDischargerLeaf hE
  | wrap _ _ _ ih => exact .wrap ih
  | pairFlat _ _ hUnl _ _ _ _ hJ hA ihL ihR => exact .pairFlat hUnl ihL ihR hJ hA
  | pairStructural _ _ hUnl _ _ _ _ hJ hA ihL ihR => exact .pairStructural hUnl ihL ihR hJ hA
  | rangeLeaf hle _ _ => exact .rangeLeaf hle
  | rangeJoin _ _ _ _ ihL ihR => exact .rangeJoin ihL ihR
  | rangeRoot hUnl _ _ hZ hC ih => exact .rangeRoot hUnl ih hZ hC
  | dischargeBinding _ _ _ _ _ ihC ihB => exact .dischargeBinding ihC ihB
  | crossBinding _ _ _ _ hDL hDR hCL hCR hJ hA ihL ihR =>
      exact .crossBinding ihL ihR hDL hDR hCL hCR hJ hA
  | catalogJoin _ _ _ _ hSL hSR hU ihL ihR => exact .catalogJoin ihL ihR hSL hSR hU
  | dynamicLink _ _ _ _ _ hDL => exact .dynamicLink hDL
  | dischargeEvalStep _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalStep hM ihC ihD hR hA
  | dischargeEvalAll _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalAll hM ihC ihD hR hA
  | dischargeEvalLinkedFinal _ _ hLnk _ _ hR hA ihC ihD =>
      exact .dischargeEvalLinkedFinal hLnk ihC ihD hR hA
  | dischargeEvalViaDynamicLink _ _ hToLnk _ _ hR hRec hMerge ihC ihDL =>
      exact .dischargeEvalViaDynamicLink hToLnk ihC ihDL hR hRec hMerge

private def pinnedStmtIsUnlinked :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry → Prop
  | .checkEnv mode _ _ _ _ _ => mode.isLinked = false
  | _ => True

private theorem pinnedAcceptedAggrTree_unlinked_zero_aux {sem batchClaim stmt}
    (t : PinnedAcceptedAggrTree sem batchClaim stmt) :
    pinnedStmtIsUnlinked stmt → t.dynamicLinkDischarges = 0 := by
  induction t with
  | leaf _ _ | bindingLeaf _ _ | evalDischargerLeaf _ _ | rangeLeaf _ _ _
  | dynamicLink _ _ _ _ _ _ =>
    intro _; rfl
  | wrap _ _ _ ih => intro h; exact ih h
  | pairFlat _ _ hUnl _ _ _ _ _ _ ihL ihR =>
    intro _; simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | pairStructural _ _ hUnl _ _ _ _ _ _ ihL ihR =>
    intro _; simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | rangeJoin _ _ _ _ ihL ihR =>
    intro _; simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihL trivial, ihR trivial]
  | rangeRoot _ _ _ _ _ ih => intro _; exact ih trivial
  | dischargeBinding _ _ _ _ _ ihC ihB =>
    intro _; simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihC rfl, ihB trivial]
  | crossBinding _ _ _ _ hDL hDR _ _ _ _ ihL ihR =>
    intro _
    have hUL : ∀ m : _root_.Aggr.ValidatorMode _root_.Address, m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm; cases m <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hm ⊢
    simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihL (hUL _ hDL), ihR (hUL _ hDR)]
  | @catalogJoin _ _ _ stmtL stmtR _ _ _ _ _ _ hSL hSR _ ihL ihR =>
    intro _
    have hUL : ∀ m : _root_.Aggr.ValidatorMode _root_.Address, m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm; cases m <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hm ⊢
    have hL : pinnedStmtIsUnlinked stmtL := by
      rcases hSL with ⟨_, _, _, rfl, hDis, _⟩ | rfl
      · exact hUL _ hDis
      · trivial
    have hR : pinnedStmtIsUnlinked stmtR := by
      rcases hSR with ⟨_, _, _, rfl, hDis, _⟩ | rfl
      · exact hUL _ hDis
      · trivial
    simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihL hL, ihR hR]
  | dischargeEvalStep _ _ _ _ _ _ _ ihC ihD =>
    intro hUnl; simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalAll _ _ hTrans _ _ _ _ ihC ihD =>
    intro _
    have hUnl := (_root_.Aggr.validatorMode_dischargeAllEvals_unlinked hTrans).1
    simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalLinkedFinal _ _ hLnk _ _ _ _ _ _ =>
    intro hUnl; change _ = false at hUnl; rw [hLnk] at hUnl; cases hUnl
  | dischargeEvalViaDynamicLink _ _ hToLnk _ _ _ _ _ _ _ =>
    intro hUnl
    have hLnk := (_root_.Aggr.validatorMode_toLinkedMode_props hToLnk).1
    change _ = false at hUnl; rw [hLnk] at hUnl; cases hUnl

/-- Every `PinnedAcceptedAggrTree` rooted at an unlinked validator (`3, 4, 5, 10, 11, 14, 15`)
contains zero Shape 18 Mode 3a external dynamic-circuit discharges. -/
theorem PinnedAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges
    {sem batchClaim mode S A Ax EvalA Linked}
    (hUnl : mode.isLinked = false)
    (t : PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    t.dynamicLinkDischarges = 0 :=
  pinnedAcceptedAggrTree_unlinked_zero_aux t hUnl

/-- Concrete upgrade from `PureAcceptedAggrTree` to `PinnedAcceptedAggrTree`: upgrades every
child proof via `pinnedChildProof_of_pure` and discharges Shape 17's `Address.blake3Pure`
key digest equality via `address_blake3Pure_eq_bytesToAddr`. -/
def PureAcceptedAggrTree.toPinnedAcceptedAggrTree
    {sem batchClaim stmt}
    (t : PureAcceptedAggrTree sem batchClaim stmt)
    (hadm : ∀ w ∈ t.childWitnesses, ChildPinnedAdmissible w) :
    PinnedAcceptedAggrTree sem batchClaim stmt :=
  match t with
  | .leaf hc hL =>
      .leaf (pinnedChildProof_of_pure hc (hadm _ (by simp [childWitnesses]))) hL
  | .bindingLeaf hc hB =>
      .bindingLeaf (pinnedChildProof_of_pure hc (hadm _ (by simp [childWitnesses]))) hB
  | .evalDischargerLeaf hc hE =>
      .evalDischargerLeaf (pinnedChildProof_of_pure hc (hadm _ (by simp [childWitnesses]))) hE
  | .wrap isA hc sub =>
      .wrap isA (pinnedChildProof_of_pure hc (hadm _ (by simp [childWitnesses])))
        (sub.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
  | .pairFlat lA rA hU hL hR tL tR hJ hAx =>
      .pairFlat lA rA hU
        (pinnedChildProof_of_pure hL (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hR (hadm _ (by simp [childWitnesses])))
        (tL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tR.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hJ hAx
  | .pairStructural lA rA hU hL hR tL tR hJ hAx =>
      .pairStructural lA rA hU
        (pinnedChildProof_of_pure hL (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hR (hadm _ (by simp [childWitnesses])))
        (tL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tR.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hJ hAx
  | .rangeLeaf hle hlen hSh =>
      .rangeLeaf hle hlen hSh
  | .rangeJoin hL hR tL tR =>
      .rangeJoin
        (pinnedChildProof_of_pure hL (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hR (hadm _ (by simp [childWitnesses])))
        (tL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tR.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
  | .rangeRoot hU hc sub hZ hBC =>
      .rangeRoot hU (pinnedChildProof_of_pure hc (hadm _ (by simp [childWitnesses])))
        (sub.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw])) hZ hBC
  | .dischargeBinding isA hC hB tC tB =>
      .dischargeBinding isA
        (pinnedChildProof_of_pure hC (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hB (hadm _ (by simp [childWitnesses])))
        (tC.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tB.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
  | .crossBinding hL hR tL tR hDL hDR hCL hCR hJ hAx =>
      .crossBinding
        (pinnedChildProof_of_pure hL (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hR (hadm _ (by simp [childWitnesses])))
        (tL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tR.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hDL hDR hCL hCR hJ hAx
  | .catalogJoin hL hR tL tR hSL hSR hU =>
      .catalogJoin
        (pinnedChildProof_of_pure hL (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hR (hadm _ (by simp [childWitnesses])))
        (tL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tR.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hSL hSR hU
  | @PureAcceptedAggrTree.dynamicLink _ _ stmt wExt hExt hEnv hVk br? hBr hDL =>
      have hadmExt : ChildPinnedAdmissible wExt :=
        hadm wExt (by cases br? <;> simp [childWitnesses])
      have hvkPure : _root_.Address.blake3Pure (byteListToByteArray wExt.vkBytes) =
          stmt.circuit.vkDigest := by
        have hf := hadmExt.streamsFit
        simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
        have hfitVk := (VerifierEntries.inputFits_iff _).mp hf.1.1
        rw [address_blake3Pure_eq_bytesToAddr (validBytes_of_canonicalBytes hfitVk.2) (by omega), hVk]
      match br?, hBr, hadm with
      | none, hBr', _ =>
          .dynamicLink (pinnedChildProof_of_pure hExt hadmExt) hEnv hvkPure none hBr' hDL
      | some ⟨wB, hB⟩, hBr', hadm' =>
          have hadmB : ChildPinnedAdmissible wB := hadm' wB (by simp [childWitnesses])
          .dynamicLink (pinnedChildProof_of_pure hExt hadmExt) hEnv hvkPure
            (some ⟨wB, pinnedChildProof_of_pure hB hadmB⟩) hBr' hDL
  | .dischargeEvalStep hC hD hM tC tD hR hAx =>
      .dischargeEvalStep
        (pinnedChildProof_of_pure hC (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hD (hadm _ (by simp [childWitnesses])))
        hM
        (tC.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tD.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hR hAx
  | .dischargeEvalAll hC hD hM tC tD hR hAx =>
      .dischargeEvalAll
        (pinnedChildProof_of_pure hC (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hD (hadm _ (by simp [childWitnesses])))
        hM
        (tC.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tD.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hR hAx
  | .dischargeEvalLinkedFinal hC hD hLnk tC tD hR hAx =>
      .dischargeEvalLinkedFinal
        (pinnedChildProof_of_pure hC (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hD (hadm _ (by simp [childWitnesses])))
        hLnk
        (tC.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tD.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hR hAx
  | .dischargeEvalViaDynamicLink hC hDL hToLnk tC tDL hR hRec hMerge =>
      .dischargeEvalViaDynamicLink
        (pinnedChildProof_of_pure hC (hadm _ (by simp [childWitnesses])))
        (pinnedChildProof_of_pure hDL (hadm _ (by simp [childWitnesses])))
        hToLnk
        (tC.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        (tDL.toPinnedAcceptedAggrTree fun w hw => hadm w (by simp [childWitnesses, hw]))
        hR hRec hMerge

/-- Every child Multi-STARK proof witness invoked anywhere in an `AggrTreeWitness` satisfies
`ChildPinnedAdmissible`. -/
def AllTreeChildrenPinnedAdmissible (t : AggrTreeWitness) : Prop :=
  ∀ w, TreeUsesChild t w → ChildPinnedAdmissible w

/-- Concrete aggregation tree soundness with CertiFRI pinned child-proof certification:
given `verifyAggregateRoot allowedDigest outClaimDigest t = 1`, the semantic bridge context `ctx`,
and `AllTreeChildrenPinnedAdmissible t`, constructs a `PinnedAcceptedAggrTree` across all 19
shapes (`0..18`), deriving `Aggr.AggrDerivation19` and `Aggr.AggrNodeHolds` without any free
builder or child-lifting hypotheses. -/
theorem verifyAggregateRoot_to_acceptedAggrTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness}
    (hok : verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest)
    (hadm : AllTreeChildrenPinnedAdmissible t) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PinnedAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) := by
  have hacc := verifyAggregateRoot_sound allowedDigest hok
  let hpure := buildPureAcceptedAggrTree ctx hacc
  let hpinned := hpure.toPinnedAcceptedAggrTree fun w hw =>
    hadm w (buildPureAcceptedAggrTree_childWitnesses ctx hacc w hw)
  have hderiv := hpinned.toDerivation19
  exact ⟨hacc, ⟨hpinned⟩, hderiv, _root_.Aggr.aggrDerivation19_invariant hderiv⟩

section NonVacuity

/-- Boolean check that all hypotheses of `pinnedChildProof_of_pure` (`PureVerifiedChild.root_ok`
and `ChildPinnedAdmissible`) hold simultaneously on a real Multi-STARK batch fixture. -/
def pinnedChildHypotheses (f : WireBridge.MirrorFixture.Fixture) : Bool :=
  let kb := WireBridge.ofBytes f.key.data.toList
  let cb := WireBridge.ofBytes f.claims.data.toList
  let pb := WireBridge.ofBytes f.proof.data.toList
  let stmt := computeStatementDigest kb cb
  VerifierEntries.streamsFit kb cb pb
    && (verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
          stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7 kb cb pb == 1)
    && (WireBridge.claimsAtMostOneOk (readSystem kb).val (readClaims cb).val == 1)
    && match CertiFri.P3.Wire.decodeKey f.key with
      | some k => Ix.Cert.MultiStark.Pinned.keyOk k
      | none => false
    && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk f.key

#guard WireBridge.MirrorFixture.fixtures.all pinnedChildHypotheses

#guard WireBridge.MirrorFixture.fixtures.all fun f =>
  !pinnedChildHypotheses (WireBridge.MirrorFixture.changedPin f)

end NonVacuity

section AxiomFences

/-- info: 'AggregateSpec.pinnedChildProof_of_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.pinnedChildProof_of_pure

/-- info: 'AggregateSpec.PinnedAcceptedAggrTree.toDerivation19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.PinnedAcceptedAggrTree.toDerivation19

/-- info: 'AggregateSpec.PinnedAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.PinnedAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges

/-- info: 'AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree

end AxiomFences

end AggregateSpec
