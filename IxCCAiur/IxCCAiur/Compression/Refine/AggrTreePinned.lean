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
no lifting hypothesis per node; and `canonicalAggrDecodersOn tbl` constructs an explicit computable
inhabitant of both `AggrTreeCommitments tbl` (`canonicalAggrDecodersOn_commitments`) and
`AggrTreeWireStmts tbl` (`canonicalAggrDecodersOn_wireStmts`) over any finite witness-local preimage
table `tbl : List ByteArray` satisfying `Blake3BindingOn tbl` (collision-freeness and
zero-preimage-freeness on `tbl`, with zero global BLAKE3 injectivity assumption!), yielding
`AggrTreeBuildCtx.ofCanonical` and the disjunctive `acceptedAggrTree_of_canonical_or_collision`
(plus concrete unconditional non-vacuity inhabitation proofs on `Address.blake3Pure`). -/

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
  keyPinned : ∃ vkKey : Cryptix.CertiFRI.P3.Wire.Key,
    Cryptix.CertiFRI.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey ∧
    Ix.Cert.MultiStark.Pinned.keyOk vkKey = true ∧
    Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom vkKey = false ∧
    WireBridge.keyRowWeightsMirrorOk vkKey = true
  boundsOk : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (byteListToByteArray w.vkBytes) = true

/-- Helper constructing `ChildPinnedAdmissible` from the aggregator's single-claim check
`aggrOnlyClaim` and `KeyBounds.claimLenOk` on any `PureVerifiedChild`. -/
theorem ChildPinnedAdmissible.of_onlyClaim {w : ChildProofWitness} {vkKey : Cryptix.CertiFRI.P3.Wire.Key}
    (hp : PureVerifiedChild w)
    (hfit : VerifierEntries.streamsFit w.vkBytes w.claimsBytes w.proofBytes = true)
    (hone : (aggrOnlyClaim (readClaims w.claimsBytes).val).ok = 1)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk vkKey = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom vkKey = false)
    (hwt : WireBridge.keyRowWeightsMirrorOk vkKey = true)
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
    ⟨vkKey, hdec, hkey, hunseg, hwt⟩, hbounds⟩

/-- A child Multi-STARK proof witness certified both by the pure mirror (`PureVerifiedChild`)
and by CertiFRI's weak pinned byte verifier (`Pinned.verifyBatchBytesPinnedWeak = true`). -/
structure PinnedChildProof (w : ChildProofWitness) : Prop where
  pure : PureVerifiedChild w
  keyPinned : ∃ vkKey : Cryptix.CertiFRI.P3.Wire.Key,
    Cryptix.CertiFRI.P3.Wire.decodeKey (byteListToByteArray w.vkBytes) = some vkKey ∧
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
  obtain ⟨vkKey, hdec, hkey, hunseg, hwt⟩ := ha.keyPinned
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
  have hdec' : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some vkKey := hdec
  have hrest := WireBridge.restDerivedBQ_weak_of_root hroot hfit hdec' hkey ha.boundsOk
  have hstrict : WireBridge.verifyRootBytesStrictDerivedWeak 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7 kb cb pb = true := by
    simp only [WireBridge.verifyRootBytesStrictDerivedWeak, WireBridge.verifyRootBytesStrictDerivedQ,
      hdec', hroot, hone, hrest, beq_self_eq_true, Bool.and_self]
  exact ⟨hp, ⟨vkKey, hdec, hkey⟩, ha.boundsOk,
    WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived hstrict hdec' hkey hunseg hwt ha.boundsOk⟩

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
      {SL AxL SR AxR Sout AxOut} {wL wR : ChildProofWitness} :
      PinnedChildProof wL → PinnedChildProof wR →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv modeL SL (fun _ => False) AxL (fun _ => False) (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv modeR SR (fun _ => False) AxR (fun _ => False) (fun _ => False)) →
      modeL.isBindingDischarged = true →
      modeR.isBindingDischarged = true →
      (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) →
      (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) →
      (∀ x, Sout x ↔ SL x ∨ SR x) →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv (.literalClass k) Sout (fun _ => False) AxOut (fun _ => False) (fun _ => False))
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
      Ix.Cert.Aggr.Shape17SecurityEnvelopeOk (toStarkParams (readSystem wExt.vkBytes).val.params) →
      _root_.Address.blake3Pure (byteListToByteArray wExt.vkBytes) = stmt.circuit.vkDigest →
      (bridgeCert? : Option { wB : ChildProofWitness // PinnedChildProof wB }) →
      (stmt.bridge?.isSome → bridgeCert?.isSome) →
      sem.DynamicLinkValid stmt →
      PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt stmt)
  | dischargeEvalStep {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore EvalAfter e₀} {wC wD : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wD →
      mode.toMode2Partial = some outMode →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore EvalAfter e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv outMode S A AxOut EvalAfter (fun _ => False))
  | dischargeEvalAll {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore e₀} {wC wD : ChildProofWitness} :
      PinnedChildProof wC → PinnedChildProof wD →
      mode.dischargeAllEvals = some outMode →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      PinnedAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PinnedAcceptedAggrTree sem batchClaim (.checkEnv outMode S A AxOut (fun _ => False) (fun _ => False))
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
  | .dischargeEvalStep _ _ _ tL tR _ _ | .dischargeEvalAll _ _ _ tL tR _ _ =>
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
  | dischargeEvalStep _ _ hStep _ _ _ _ ihC ihD =>
    intro _
    have hUnl := (_root_.Aggr.validatorMode_toMode2Partial_props hStep).1
    simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalAll _ _ hTrans _ _ _ _ ihC ihD =>
    intro _
    have hUnl := (_root_.Aggr.validatorMode_dischargeAllEvals_unlinked hTrans).1
    simp [PinnedAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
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

/-- Scoped concrete aggregation tree soundness with CertiFRI pinned child-proof certification,
parameterized by an arbitrary `leafScope : ChildProofWitness → Prop` (e.g. `TreeUsesChild t`),
discharged via `hscope : ∀ w, TreeUsesChild t w → leafScope w`. -/
theorem verifyAggregateRoot_to_acceptedAggrTree_on
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    {leafScope : ChildProofWitness → Prop}
    (hok : verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl leafScope)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t)
    (hscope : ∀ w, TreeUsesChild t w → leafScope w) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PinnedAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) := by
  have hacc := verifyAggregateRoot_sound allowedDigest hok
  let hpure := buildPureAcceptedAggrTree_on ctx hacc hcov hscope
  let hpinned := hpure.toPinnedAcceptedAggrTree fun w hw =>
    hadm w (buildPureAcceptedAggrTree_childWitnesses_on ctx hacc hcov hscope w hw)
  have hderiv := hpinned.toDerivation19
  exact ⟨hacc, ⟨hpinned⟩, hderiv, _root_.Aggr.aggrDerivation19_invariant hderiv⟩

theorem verifyAggregateRoot_to_acceptedAggrTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    (hok : verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PinnedAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) :=
  verifyAggregateRoot_to_acceptedAggrTree_on hok ctx hcov hadm (fun _ _ => trivial)

/-! ## Witness-Local Constructive Inhabitation of `AggrTreeCommitments` & `AggrTreeWireStmts`

Over any finite witness-local preimage table `tbl : List ByteArray` satisfying finite-domain
BLAKE3 binding (`Blake3BindingOn tbl`: no collision among entries in `tbl` and no 33/65-byte
Merkle preimage in `tbl` hashing to `0^32`), we construct a computable, lossless
`canonicalAggrDecodersOn tbl : AggrTreeDecoders` (decoding `evalLeafOf`, `linkedEntryOf`,
`catalogMemberOf`, and `stmtOfDigest` directly from `tbl`, preserving `pubInputs`/`pubOutputs`
in `dynLinkOf`, and using the full 256-bit `digestBytesToNat256` for `batchIdOf`) and prove ALL
9 commitment fields of `AggrTreeCommitments tbl` and ALL 8 wire-format agreement fields of
`AggrTreeWireStmts tbl`, yielding `AggrTreeBuildCtx.ofCanonical` and the disjunctive
collision-witness theorem `acceptedAggrTree_of_canonical_or_collision`. -/

section CanonicalInhabitation

/-- Witness-local finite-domain BLAKE3 binding on a finite preimage table `tbl`:
no two distinct byte arrays in `tbl` collide under `Address.blake3Pure` (matching
`¬ Ix.Cert.Aggr.RunHashedCollision tbl []`), and no 33-byte leaf or 65-byte node
Merkle preimage in `tbl` hashes to `0^32` (`dummyDigestBytes`).
Unlike global injectivity on infinite `ByteArray` (which is provably `False` by pigeonhole),
`Blake3BindingOn tbl` is decidable and genuinely inhabitable on concrete `Address.blake3Pure`. -/
structure Blake3BindingOn (tbl : List ByteArray) : Prop where
  no_collision : ∀ a ∈ tbl, ∀ b ∈ tbl,
    _root_.Address.blake3Pure a = _root_.Address.blake3Pure b → a = b
  no_zero_merkle : ∀ a ∈ tbl, (a.size = 33 ∨ a.size = 65) →
    _root_.Address.blake3Pure a ≠ digestBytesToAddress dummyDigestBytes

/-- Concrete witness that `Blake3BindingOn tbl` fails: either a concrete `Address.blake3Pure`
collision between two distinct preimages in `tbl` (`Ix.Cert.Aggr.RunHashedCollision tbl []`),
or a concrete 33/65-byte Merkle preimage in `tbl` hashing to `0^32` (`dummyDigestBytes`). -/
def Blake3CollisionWitness (tbl : List ByteArray) : Prop :=
  Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision tbl [] ∨
  ∃ a ∈ tbl, (a.size = 33 ∨ a.size = 65) ∧
    _root_.Address.blake3Pure a = digestBytesToAddress dummyDigestBytes

theorem blake3BindingOn_or_collision (tbl : List ByteArray) :
    Blake3BindingOn tbl ∨ Blake3CollisionWitness tbl := by
  by_cases hcol : Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision tbl []
  · exact Or.inr (Or.inl hcol)
  · by_cases hzero : ∃ a ∈ tbl, (a.size = 33 ∨ a.size = 65) ∧
        _root_.Address.blake3Pure a = digestBytesToAddress dummyDigestBytes
    · exact Or.inr (Or.inr hzero)
    · refine Or.inl ⟨?_, ?_⟩
      · intro a ha b hb heq
        by_contra hne
        exact hcol ⟨a, ha, b, by simpa using hb, hne, heq⟩
      · intro a ha hsz heq
        exact hzero ⟨a, ha, hsz, heq⟩

theorem blake3BindingOn_mono {tbl₁ tbl₂ : List ByteArray}
    (hsub : PreimagesIn tbl₁ tbl₂) (hB : Blake3BindingOn tbl₂) :
    Blake3BindingOn tbl₁ where
  no_collision a ha b hb heq := hB.no_collision a (hsub a ha) b (hsub b hb) heq
  no_zero_merkle a ha hsz := hB.no_zero_merkle a (hsub a ha) hsz

/-- Computable finite checker for `Blake3BindingOn tbl` that evaluates `Address.blake3Pure`
at most once per element of `tbl`. -/
def blake3BindingOnB (tbl : List ByteArray) : Bool :=
  let entries := tbl.map fun ba => (ba, _root_.Address.blake3Pure ba)
  let dummy := digestBytesToAddress dummyDigestBytes
  entries.all fun (a, ha) =>
    (!(a.size == 33 || a.size == 65) || decide (ha ≠ dummy)) &&
    entries.all fun (b, hb) => decide (ha = hb → a = b)

theorem blake3BindingOn_of_bool {tbl : List ByteArray}
    (h : blake3BindingOnB tbl = true) : Blake3BindingOn tbl := by
  unfold blake3BindingOnB at h
  dsimp only at h
  rw [List.all_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro a ha b hb heq
    have h1 := h (a, _root_.Address.blake3Pure a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 (b, _root_.Address.blake3Pure b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    exact (of_decide_eq_true h2) heq
  · intro a ha hsz
    have h1 := h (a, _root_.Address.blake3Pure a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_true_eq] at h1
    rcases h1.1 with ⟨h33, h65⟩ | hne
    · rcases hsz with h | h
      · exact absurd h h33
      · exact absurd h h65
    · exact hne

/-- Normalize every byte in a `ByteList` modulo `256`. -/
def normByteList : ByteList → ByteList
  | .nil => .nil
  | .cons b rest => .cons (b % 256) (normByteList rest)

private theorem validBytes_normByteList : ∀ bs : ByteList, ValidBytes (normByteList bs)
  | .nil => trivial
  | .cons b rest => ⟨Nat.mod_lt b (by decide), validBytes_normByteList rest⟩

private theorem byteListLen_normByteList :
    ∀ bs : ByteList, byteListLen (normByteList bs) = byteListLen bs
  | .nil => rfl
  | .cons _ rest => by simp [normByteList, byteListLen, byteListLen_normByteList rest]

private theorem byteListToUInt8List_normByteList :
    ∀ bs : ByteList, byteListToUInt8List (normByteList bs) = byteListToUInt8List bs
  | .nil => rfl
  | .cons b rest => by
    simp only [normByteList, byteListToUInt8List, List.cons.injEq]
    refine ⟨?_, byteListToUInt8List_normByteList rest⟩
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [UInt8.ofNat]

private theorem takeU32Aux_normByteList :
    ∀ (rem : Nat) (s : ByteList) (shift acc got : Nat),
      let r1 := takeU32Aux rem (normByteList s) shift acc got
      let r2 := takeU32Aux rem s shift acc got
      r1.word = r2.word ∧ r1.got = r2.got ∧ r1.rest = normByteList r2.rest
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, .nil, _, _, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, .cons b rest, shift, acc, got => by
    simp only [normByteList, takeU32Aux, Nat.mod_mod]
    exact takeU32Aux_normByteList rem rest (shift * 256) (acc + b % 256 * shift) (got + 1)

private theorem takeBlock64_normByteList (s : ByteList) :
    let r1 := takeBlock64 (normByteList s)
    let r2 := takeBlock64 s
    r1.block = r2.block ∧ r1.len = r2.len ∧ r1.rest = normByteList r2.rest := by
  unfold takeBlock64
  simp only [takeU32Word_eq_takeU32Aux]
  obtain ⟨w0, g0, r0⟩ := takeU32Aux_normByteList 4 s 1 0 0
  have h1 := takeU32Aux_normByteList 4 (takeU32Aux 4 s 1 0 0).rest 1 0 0
  rw [← r0] at h1; obtain ⟨w1, g1, r1⟩ := h1
  have h2 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 s 1 0 0).rest 1 0 0).rest 1 0 0
  rw [← r1] at h2; obtain ⟨w2, g2, r2⟩ := h2
  have h3 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0
  rw [← r2] at h3; obtain ⟨w3, g3, r3⟩ := h3
  set s4 := (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0).rest
  have h4 := takeU32Aux_normByteList 4 s4 1 0 0; rw [← r3] at h4; obtain ⟨w4, g4, r4⟩ := h4
  have h5 := takeU32Aux_normByteList 4 (takeU32Aux 4 s4 1 0 0).rest 1 0 0; rw [← r4] at h5; obtain ⟨w5, g5, r5⟩ := h5
  have h6 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 s4 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r5] at h6; obtain ⟨w6, g6, r6⟩ := h6
  have h7 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s4 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r6] at h7; obtain ⟨w7, g7, r7⟩ := h7
  set s8 := (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s4 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0).rest
  have h8 := takeU32Aux_normByteList 4 s8 1 0 0; rw [← r7] at h8; obtain ⟨w8, g8, r8⟩ := h8
  have h9 := takeU32Aux_normByteList 4 (takeU32Aux 4 s8 1 0 0).rest 1 0 0; rw [← r8] at h9; obtain ⟨w9, g9, r9⟩ := h9
  have h10 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 s8 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r9] at h10; obtain ⟨w10, g10, r10⟩ := h10
  have h11 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s8 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r10] at h11; obtain ⟨w11, g11, r11⟩ := h11
  set s12 := (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s8 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0).rest
  have h12 := takeU32Aux_normByteList 4 s12 1 0 0; rw [← r11] at h12; obtain ⟨w12, g12, r12⟩ := h12
  have h13 := takeU32Aux_normByteList 4 (takeU32Aux 4 s12 1 0 0).rest 1 0 0; rw [← r12] at h13; obtain ⟨w13, g13, r13⟩ := h13
  have h14 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 s12 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r13] at h14; obtain ⟨w14, g14, r14⟩ := h14
  have h15 := takeU32Aux_normByteList 4 (takeU32Aux 4 (takeU32Aux 4 (takeU32Aux 4 s12 1 0 0).rest 1 0 0).rest 1 0 0).rest 1 0 0; rw [← r14] at h15; obtain ⟨w15, g15, r15⟩ := h15
  rw [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, r15]
  exact ⟨rfl, rfl, rfl⟩

private theorem blake3HashBlocksFuel_normByteList (keyCv : Digest32) (baseFlag : UInt32) :
    ∀ (fuel : Nat) (bs : ByteList) (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32)
      (layer : LayerStack),
      blake3HashBlocksFuel keyCv baseFlag fuel (normByteList bs) blockNo ctrLo ctrHi cv layer =
      blake3HashBlocksFuel keyCv baseFlag fuel bs blockNo ctrLo ctrHi cv layer
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, bs, blockNo, ctrLo, ctrHi, cv, layer => by
    unfold blake3HashBlocksFuel
    dsimp only
    obtain ⟨hb, hl, hr⟩ := takeBlock64_normByteList bs
    rw [hb, hl, hr]
    cases hrest : (takeBlock64 bs).rest with
    | nil => rfl
    | cons b rest =>
      dsimp only [normByteList]
      simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      split
      · exact blake3HashBlocksFuel_normByteList keyCv baseFlag fuel (.cons b rest) _ _ _ _ _
      · exact blake3HashBlocksFuel_normByteList keyCv baseFlag fuel (.cons b rest) _ _ _ _ _

private theorem blake3HashBytes_normByteList (bs : ByteList) :
    blake3HashBytes (normByteList bs) = blake3HashBytes bs := by
  unfold blake3HashBytes blake3HashBytesWithCv
  dsimp only
  rw [byteListLen_normByteList, blake3HashBlocksFuel_normByteList]

/-- `Address.blake3Pure (byteListToByteArray bs) = digestBytesToAddress (bytesToAddr bs)` holds
for arbitrary (not necessarily `ValidBytes`) byte lists of length `≤ 1024 * 2^64`. -/
theorem address_blake3Pure_eq_bytesToAddr_any {bs : ByteList}
    (hlen : byteListLen bs ≤ 1024 * 2 ^ 64) :
    _root_.Address.blake3Pure (byteListToByteArray bs) = digestBytesToAddress (bytesToAddr bs) := by
  have hnorm := address_blake3Pure_eq_bytesToAddr (validBytes_normByteList bs)
    (by rw [byteListLen_normByteList]; exact hlen)
  have hba : byteListToByteArray (normByteList bs) = byteListToByteArray bs := by
    unfold byteListToByteArray
    rw [byteListToUInt8List_normByteList]
  rw [hba] at hnorm
  unfold bytesToAddr at hnorm ⊢
  rwa [blake3HashBytes_normByteList] at hnorm

private theorem byteListToUInt8List_digestBytesOnto (d : DigestBytes) (tail : ByteList) :
    byteListToUInt8List (digestBytesOnto d tail) =
      digestBytesToUInt8List d ++ byteListToUInt8List tail := by
  rcases d with ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩,
    ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩, ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩⟩
  rfl

private theorem byteListLen_digestBytesOnto (d : DigestBytes) (tail : ByteList) :
    byteListLen (digestBytesOnto d tail) = 32 + byteListLen tail := by
  rcases d with ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩,
    ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩, ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩⟩
  simp only [digestBytesOnto, u64BytesOnto, byteListLen]
  omega

private theorem digestBytesToUInt8List_length (d : DigestBytes) :
    (digestBytesToUInt8List d).length = 32 := by
  rcases d with ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩,
    ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩, ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩⟩
  rfl

private theorem digestBytesToAddress_eq_of_uInt8List_eq {a b : DigestBytes}
    (h : digestBytesToUInt8List a = digestBytesToUInt8List b) :
    digestBytesToAddress a = digestBytesToAddress b := by
  unfold digestBytesToAddress
  rw [h]

private theorem leafPreimage_size (d : DigestBytes) :
    (byteListToByteArray (.cons 0 (digestBytesOnto d .nil))).size = 33 := by
  unfold byteListToByteArray
  change (byteListToUInt8List (.cons 0 (digestBytesOnto d .nil))).length = 33
  rw [byteListToUInt8List_length]
  simp only [byteListLen, byteListLen_digestBytesOnto]

private theorem nodePreimage_size (l r : DigestBytes) :
    (byteListToByteArray (.cons 1 (digestBytesOnto l (digestBytesOnto r .nil)))).size = 65 := by
  unfold byteListToByteArray
  change (byteListToUInt8List (.cons 1 (digestBytesOnto l (digestBytesOnto r .nil)))).length = 65
  rw [byteListToUInt8List_length]
  simp only [byteListLen, byteListLen_digestBytesOnto]

private theorem aggrLeafHash_addr_eq (d : DigestBytes) :
    digestBytesToAddress (aggrLeafHash d) =
      _root_.Address.blake3Pure (byteListToByteArray (.cons 0 (digestBytesOnto d .nil))) := by
  unfold aggrLeafHash
  exact (address_blake3Pure_eq_bytesToAddr_any (by
    simp only [byteListLen, byteListLen_digestBytesOnto]; decide)).symm

private theorem aggrNodeHash_addr_eq (l r : DigestBytes) :
    digestBytesToAddress (aggrNodeHash l r) =
      _root_.Address.blake3Pure
        (byteListToByteArray (.cons 1 (digestBytesOnto l (digestBytesOnto r .nil)))) := by
  unfold aggrNodeHash
  exact (address_blake3Pure_eq_bytesToAddr_any (by
    simp only [byteListLen, byteListLen_digestBytesOnto]; decide)).symm

private theorem aggrLeafHash_addr_inj_on {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {d₁ d₂ : DigestBytes}
    (h1 : aggrLeafPreimage d₁ ∈ tbl) (h2 : aggrLeafPreimage d₂ ∈ tbl)
    (h : digestBytesToAddress (aggrLeafHash d₁) = digestBytesToAddress (aggrLeafHash d₂)) :
    digestBytesToAddress d₁ = digestBytesToAddress d₂ := by
  rw [aggrLeafHash_addr_eq, aggrLeafHash_addr_eq] at h
  have hba := hB.no_collision _ h1 _ h2 h
  have hlist : byteListToUInt8List (.cons 0 (digestBytesOnto d₁ .nil)) =
      byteListToUInt8List (.cons 0 (digestBytesOnto d₂ .nil)) := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa only [aggrLeafPreimage, byteListToByteArray] using hc
  simp only [byteListToUInt8List, byteListToUInt8List_digestBytesOnto, List.append_nil,
    List.cons.injEq] at hlist
  exact digestBytesToAddress_eq_of_uInt8List_eq hlist.2

private theorem aggrNodeHash_addr_inj_on {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {l₁ r₁ l₂ r₂ : DigestBytes}
    (h1 : aggrNodePreimage l₁ r₁ ∈ tbl) (h2 : aggrNodePreimage l₂ r₂ ∈ tbl)
    (h : digestBytesToAddress (aggrNodeHash l₁ r₁) = digestBytesToAddress (aggrNodeHash l₂ r₂)) :
    digestBytesToAddress l₁ = digestBytesToAddress l₂ ∧
    digestBytesToAddress r₁ = digestBytesToAddress r₂ := by
  rw [aggrNodeHash_addr_eq, aggrNodeHash_addr_eq] at h
  have hba := hB.no_collision _ h1 _ h2 h
  have hlist : byteListToUInt8List (.cons 1 (digestBytesOnto l₁ (digestBytesOnto r₁ .nil))) =
      byteListToUInt8List (.cons 1 (digestBytesOnto l₂ (digestBytesOnto r₂ .nil))) := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa only [aggrNodePreimage, byteListToByteArray] using hc
  simp only [byteListToUInt8List, byteListToUInt8List_digestBytesOnto, List.append_nil,
    List.cons.injEq] at hlist
  have hlen : (digestBytesToUInt8List l₁).length = (digestBytesToUInt8List l₂).length := by
    rw [digestBytesToUInt8List_length, digestBytesToUInt8List_length]
  obtain ⟨hl, hr⟩ := List.append_inj hlist.2 hlen
  exact ⟨digestBytesToAddress_eq_of_uInt8List_eq hl, digestBytesToAddress_eq_of_uInt8List_eq hr⟩

private theorem aggrLeafHash_ne_aggrNodeHash_on {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {d l r : DigestBytes}
    (h1 : aggrLeafPreimage d ∈ tbl) (h2 : aggrNodePreimage l r ∈ tbl) :
    digestBytesToAddress (aggrLeafHash d) ≠ digestBytesToAddress (aggrNodeHash l r) := by
  intro h
  rw [aggrLeafHash_addr_eq, aggrNodeHash_addr_eq] at h
  have hba := hB.no_collision _ h1 _ h2 h
  have hsz := congrArg ByteArray.size hba
  change (byteListToByteArray (.cons 0 (digestBytesOnto d .nil))).size =
    (byteListToByteArray (.cons 1 (digestBytesOnto l (digestBytesOnto r .nil)))).size at hsz
  rw [leafPreimage_size, nodePreimage_size] at hsz
  cases hsz

/-- Witness-local canonical Merkle-tree leaf inclusion relation on 32-byte `Address`es restricted
to 33-byte leaf and 65-byte node preimages belonging to the finite table `tbl`. -/
inductive AggrLeafInOn (tbl : List ByteArray) : _root_.Address → _root_.Address → Prop where
  | leaf {a : _root_.Address} (d : DigestBytes) :
      aggrLeafPreimage d ∈ tbl →
      a = digestBytesToAddress (aggrLeafHash d) →
      AggrLeafInOn tbl a (digestBytesToAddress d)
  | left {a : _root_.Address} {l r : DigestBytes} {x : _root_.Address} :
      aggrNodePreimage l r ∈ tbl →
      a = digestBytesToAddress (aggrNodeHash l r) →
      AggrLeafInOn tbl (digestBytesToAddress l) x →
      AggrLeafInOn tbl a x
  | right {a : _root_.Address} {l r : DigestBytes} {x : _root_.Address} :
      aggrNodePreimage l r ∈ tbl →
      a = digestBytesToAddress (aggrNodeHash l r) →
      AggrLeafInOn tbl (digestBytesToAddress r) x →
      AggrLeafInOn tbl a x

private theorem not_aggrLeafInOn_dummy {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (x : _root_.Address) :
    ¬ AggrLeafInOn tbl (digestBytesToAddress dummyDigestBytes) x := by
  intro h
  cases h with
  | leaf d hmem heq =>
    rw [aggrLeafHash_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (Or.inl (leafPreimage_size d)) heq.symm
  | left hmem heq _ =>
    rw [aggrNodeHash_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (Or.inr (nodePreimage_size _ _)) heq.symm
  | right hmem heq _ =>
    rw [aggrNodeHash_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (Or.inr (nodePreimage_size _ _)) heq.symm

private theorem aggrLeafInOn_leaf_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (d : DigestBytes) (hmem : aggrLeafPreimage d ∈ tbl) (x : _root_.Address) :
    AggrLeafInOn tbl (digestBytesToAddress (aggrLeafHash d)) x ↔ x = digestBytesToAddress d := by
  constructor
  · intro h
    cases h with
    | leaf d' hmem' heq => exact (aggrLeafHash_addr_inj_on hB hmem hmem' heq).symm
    | left hmem' heq _ => exact False.elim (aggrLeafHash_ne_aggrNodeHash_on hB hmem hmem' heq)
    | right hmem' heq _ => exact False.elim (aggrLeafHash_ne_aggrNodeHash_on hB hmem hmem' heq)
  · rintro rfl
    exact .leaf d hmem rfl

private theorem aggrLeafInOn_node_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (l r : DigestBytes) (hmem : aggrNodePreimage l r ∈ tbl) (x : _root_.Address) :
    AggrLeafInOn tbl (digestBytesToAddress (aggrNodeHash l r)) x ↔
      AggrLeafInOn tbl (digestBytesToAddress l) x ∨ AggrLeafInOn tbl (digestBytesToAddress r) x := by
  constructor
  · intro h
    cases h with
    | leaf d hmem' heq => exact False.elim (aggrLeafHash_ne_aggrNodeHash_on hB hmem' hmem heq.symm)
    | left hmem' heq hl' =>
      obtain ⟨hlEq, _⟩ := aggrNodeHash_addr_inj_on hB hmem hmem' heq
      exact Or.inl (hlEq.symm ▸ hl')
    | right hmem' heq hr' =>
      obtain ⟨_, hrEq⟩ := aggrNodeHash_addr_inj_on hB hmem hmem' heq
      exact Or.inr (hrEq.symm ▸ hr')
  · rintro (hl | hr)
    · exact .left hmem rfl hl
    · exact .right hmem rfl hr

private theorem aggrLeafInOn_of_merklePath {tbl : List ByteArray} {r h : DigestBytes}
    {x : _root_.Address}
    (hp : AggrMerklePathToOn tbl r h) (hx : AggrLeafInOn tbl (digestBytesToAddress h) x) :
    AggrLeafInOn tbl (digestBytesToAddress r) x := by
  induction hp with
  | refl => exact hx
  | stepLeft _ hmem _ ih => exact ih (.right hmem rfl hx)
  | stepRight _ hmem _ ih => exact ih (.left hmem rfl hx)

private theorem aggrPairHashes_len_le :
    ∀ xs : DigestBytesList, 2 * digestBytesListLen (aggrPairHashes xs) ≤ digestBytesListLen xs + 1
  | .nil => by simp [aggrPairHashes, digestBytesListLen]
  | .cons _ .nil => by simp [aggrPairHashes, digestBytesListLen]
  | .cons _ (.cons _ tail) => by
    have ih := aggrPairHashes_len_le tail
    simp only [aggrPairHashes, digestBytesListLen] at ih ⊢
    omega

private theorem aggrPairHashes_ne_nil :
    ∀ {xs : DigestBytesList}, xs ≠ .nil → aggrPairHashes xs ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ .nil, _ => by simp [aggrPairHashes]
  | .cons _ (.cons _ _), _ => by simp [aggrPairHashes]

private theorem aggrLeafHashes_len :
    ∀ xs : DigestBytesList, digestBytesListLen (aggrLeafHashes xs) = digestBytesListLen xs
  | .nil => rfl
  | .cons _ rest => by simp [aggrLeafHashes, digestBytesListLen, aggrLeafHashes_len rest]

private theorem aggrLeafHashes_ne_nil :
    ∀ {xs : DigestBytesList}, xs ≠ .nil → aggrLeafHashes xs ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ _, _ => by simp [aggrLeafHashes]

private theorem aggrLeafInOn_pairHashes_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (x : _root_.Address) :
    ∀ nodes : DigestBytesList,
      PreimagesIn (aggrPairHashesPreimages nodes) tbl →
      ((∃ h, digestBytesListMem h (aggrPairHashes nodes) ∧ AggrLeafInOn tbl (digestBytesToAddress h) x) ↔
       (∃ h, digestBytesListMem h nodes ∧ AggrLeafInOn tbl (digestBytesToAddress h) x))
  | .nil, _ => by simp [aggrPairHashes, digestBytesListMem, digestBytesListToList]
  | .cons left .nil, hsub => by
    have hmem : aggrNodePreimage left dummyDigestBytes ∈ tbl := hsub _ List.mem_cons_self
    simp only [aggrPairHashes, digestBytesListMem, digestBytesListToList, List.mem_singleton,
      exists_eq_left, aggrLeafInOn_node_iff hB left dummyDigestBytes hmem]
    exact ⟨fun h => h.resolve_right (not_aggrLeafInOn_dummy hB x), Or.inl⟩
  | .cons left (.cons right tail), hsub => by
    have hmem : aggrNodePreimage left right ∈ tbl := hsub _ List.mem_cons_self
    have hrest : PreimagesIn (aggrPairHashesPreimages tail) tbl :=
      fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    have ih := aggrLeafInOn_pairHashes_iff hB x tail hrest
    simp only [aggrPairHashes, digestBytesListMem, digestBytesListToList, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨h, hmem', hx⟩
      rcases hmem' with rfl | hmem'
      · rcases (aggrLeafInOn_node_iff hB left right hmem x).mp hx with hl | hr
        · exact ⟨left, Or.inl rfl, hl⟩
        · exact ⟨right, Or.inr (Or.inl rfl), hr⟩
      · obtain ⟨h', hmem'', hx'⟩ := ih.mp ⟨h, hmem', hx⟩
        exact ⟨h', Or.inr (Or.inr hmem''), hx'⟩
    · rintro ⟨h, hmem', hx⟩
      rcases hmem' with heq | hmem'
      · rw [heq] at hx
        exact ⟨aggrNodeHash left right, Or.inl rfl, .left hmem rfl hx⟩
      · rcases hmem' with heq | hmem'
        · rw [heq] at hx
          exact ⟨aggrNodeHash left right, Or.inl rfl, .right hmem rfl hx⟩
        · obtain ⟨h', hmem'', hx'⟩ := ih.mpr ⟨h, hmem', hx⟩
          exact ⟨h', Or.inr hmem'', hx'⟩

private theorem aggrLeafInOn_reduceHashesFuel_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (x : _root_.Address) :
    ∀ (fuel : Nat) (nodes : DigestBytesList),
      nodes ≠ .nil → digestBytesListLen nodes ≤ fuel →
      PreimagesIn (aggrReduceHashesPreimages fuel nodes) tbl →
      (AggrLeafInOn tbl (digestBytesToAddress (aggrReduceHashesFuel fuel nodes)) x ↔
        ∃ h, digestBytesListMem h nodes ∧ AggrLeafInOn tbl (digestBytesToAddress h) x)
  | 0, .nil, hne, _, _ => absurd rfl hne
  | 0, .cons _ _, _, hle, _ => by simp [digestBytesListLen] at hle
  | fuel + 1, .nil, hne, _, _ => absurd rfl hne
  | fuel + 1, .cons root .nil, _, _, _ => by
    change AggrLeafInOn tbl (digestBytesToAddress root) x ↔
      ∃ h, h ∈ [root] ∧ AggrLeafInOn tbl (digestBytesToAddress h) x
    exact ⟨fun hx => ⟨root, List.mem_singleton_self _, hx⟩,
      fun ⟨_, hm, hx⟩ => by rw [List.mem_singleton.mp hm] at hx; exact hx⟩
  | fuel + 1, .cons a (.cons b tail), _, hle, hsub => by
    unfold aggrReduceHashesFuel
    dsimp only
    have hlenPair : digestBytesListLen (aggrPairHashes (.cons a (.cons b tail))) ≤ fuel := by
      have hp := aggrPairHashes_len_le (.cons a (.cons b tail))
      simp only [digestBytesListLen] at hp hle
      omega
    have hnePair : aggrPairHashes (.cons a (.cons b tail)) ≠ .nil :=
      aggrPairHashes_ne_nil (by simp)
    have hsubPair : PreimagesIn (aggrPairHashesPreimages (.cons a (.cons b tail))) tbl :=
      preimagesIn_append_left hsub
    have hsubRed : PreimagesIn
        (aggrReduceHashesPreimages fuel (aggrPairHashes (.cons a (.cons b tail)))) tbl :=
      preimagesIn_append_right hsub
    rw [aggrLeafInOn_reduceHashesFuel_iff hB x fuel _ hnePair hlenPair hsubRed,
      aggrLeafInOn_pairHashes_iff hB x _ hsubPair]

private theorem aggrLeafInOn_leafHashes_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    (x : _root_.Address) :
    ∀ leaves : DigestBytesList,
      PreimagesIn (aggrLeafHashesPreimages leaves) tbl →
      ((∃ h, digestBytesListMem h (aggrLeafHashes leaves) ∧ AggrLeafInOn tbl (digestBytesToAddress h) x) ↔
       (∃ d, digestBytesListMem d leaves ∧ digestBytesToAddress d = x))
  | .nil, _ => by simp [aggrLeafHashes, digestBytesListMem, digestBytesListToList]
  | .cons d rest, hsub => by
    have hmem : aggrLeafPreimage d ∈ tbl := hsub _ List.mem_cons_self
    have hrest : PreimagesIn (aggrLeafHashesPreimages rest) tbl :=
      fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    have ih := aggrLeafInOn_leafHashes_iff hB x rest hrest
    simp only [aggrLeafHashes, digestBytesListMem, digestBytesListToList, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨h, hmem', hx⟩
      rcases hmem' with rfl | hmem'
      · exact ⟨d, Or.inl rfl, ((aggrLeafInOn_leaf_iff hB d hmem x).mp hx).symm⟩
      · obtain ⟨d', hmem'', heq⟩ := ih.mp ⟨h, hmem', hx⟩
        exact ⟨d', Or.inr hmem'', heq⟩
    · rintro ⟨d', hmem', heq⟩
      rcases hmem' with heq' | hmem'
      · rw [heq'] at heq
        exact ⟨aggrLeafHash d, Or.inl rfl, (aggrLeafInOn_leaf_iff hB d hmem x).mpr heq.symm⟩
      · obtain ⟨h, hmem'', hx⟩ := ih.mpr ⟨d', hmem', heq⟩
        exact ⟨h, Or.inr hmem'', hx⟩

/-- Exact table-scoped Merkle membership equivalence for `aggrCanonicalRoot` under
`Blake3BindingOn tbl` (zero global BLAKE3 injectivity assumption). -/
theorem aggrLeafInOn_canonicalRoot_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {leaves : DigestBytesList}
    (hne : leaves ≠ .nil)
    (hpre : PreimagesIn (aggrCanonicalTreePreimages leaves) tbl)
    (x : _root_.Address) :
    AggrLeafInOn tbl (digestBytesToAddress (aggrCanonicalRoot leaves)) x ↔
      ∃ d, digestBytesListMem d leaves ∧ digestBytesToAddress d = x := by
  unfold aggrCanonicalRoot
  have hleavesPre : PreimagesIn (aggrLeafHashesPreimages leaves) tbl :=
    preimagesIn_append_left hpre
  have hredPre : PreimagesIn
      (aggrReduceHashesPreimages (digestBytesListLen leaves + 1) (aggrLeafHashes leaves)) tbl :=
    preimagesIn_append_right hpre
  rw [aggrLeafInOn_reduceHashesFuel_iff hB x _ _ (aggrLeafHashes_ne_nil hne)
    (by rw [aggrLeafHashes_len]; omega) hredPre]
  exact aggrLeafInOn_leafHashes_iff hB x leaves hleavesPre

/-! ### Valid-Byte & Length Bounds for the 8 Serialized Claim Parsers -/

private theorem ite_bad_ok {α : Type} {c : Bool} {b a : α} {ok : α → Nat}
    (hb : ok b = 0) (h : ok (if c = true then b else a) = 1) : c = false ∧ ok a = 1 := by
  cases hc : c
  · exact ⟨rfl, by simpa [hc] using h⟩
  · simp [hc, hb] at h

private theorem readU8_ok_01 (s : ByteList) : (readU8 s).ok = 0 ∨ (readU8 s).ok = 1 := by
  rw [readU8_eq_readLeNatAux]
  exact readLeNatAux_ok_zero_or_one 1 s 1 0

private theorem readU32LE_ok_01 (s : ByteList) : (readU32LE s).ok = 0 ∨ (readU32LE s).ok = 1 := by
  rw [readU32LE_eq_readLeNatAux]
  exact readLeNatAux_ok_zero_or_one 4 s 1 0

private theorem readOptAddr_ok_01 (s : ByteList) :
    (readOptAddr s).ok = 0 ∨ (readOptAddr s).ok = 1 := by
  unfold readOptAddr
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl

private theorem readU64VecN_ok_01 :
    ∀ (n : Nat) (s : ByteList), (readU64VecN s n).ok = 0 ∨ (readU64VecN s n).ok = 1
  | 0, _ => Or.inr rfl
  | n + 1, s => by
    unfold readU64VecN
    dsimp only
    split
    · exact Or.inl rfl
    · exact readU64VecN_ok_01 n _

private theorem validBytes_u64BytesOnto_of {u : U64Bytes} {rest : ByteList}
    (hu : ValidU64Bytes u) (hr : ValidBytes rest) : ValidBytes (u64BytesOnto u rest) :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.2, hr⟩

private theorem validBytes_digestBytesOnto_of {d : DigestBytes} {rest : ByteList}
    (hd : ValidDigestBytes d) (hr : ValidBytes rest) : ValidBytes (digestBytesOnto d rest) :=
  validBytes_u64BytesOnto_of hd.1 (validBytes_u64BytesOnto_of hd.2.1
    (validBytes_u64BytesOnto_of hd.2.2.1 (validBytes_u64BytesOnto_of hd.2.2.2 hr)))

private theorem validBytes_append_of :
    ∀ {xs ys : ByteList}, ValidBytes xs → ValidBytes ys → ValidBytes (byteListAppend xs ys)
  | .nil, _, _, hy => hy
  | .cons _ _, _, ⟨hb, hxs⟩, hy => ⟨hb, validBytes_append_of hxs hy⟩

private theorem readU8_valid_len {s : ByteList} (hok : (readU8 s).ok = 1) :
    (ValidBytes (readU8 s).rest → ValidBytes s) ∧
    byteListLen s = byteListLen (readU8 s).rest + 1 := by
  obtain ⟨hv, hs, hlen⟩ := readU8_sound s hok
  exact ⟨fun hr => by rw [hs]; exact ⟨hv, hr⟩, hlen.symm⟩

private theorem readU32LE_valid_len {s : ByteList} (hok : (readU32LE s).ok = 1) :
    (ValidBytes (readU32LE s).rest → ValidBytes s) ∧
    byteListLen s = byteListLen (readU32LE s).rest + 4 ∧
    (readU32LE s).val < 2 ^ 32 := by
  obtain ⟨c, _, hvc, hs, hlen, _, hlt⟩ := readU32LE_sound s hok
  exact ⟨fun hr => by rw [hs]; exact validBytes_append_of hvc hr, hlen.symm, hlt⟩

private theorem readU64LE_valid_len {s : ByteList} (hok : (readU64LE s).ok = 1) :
    (ValidBytes (readU64LE s).rest → ValidBytes s) ∧
    byteListLen s = byteListLen (readU64LE s).rest + 8 := by
  obtain ⟨hv, hs, hlen⟩ := readU64LE_sound s hok
  exact ⟨fun hr => by rw [hs]; exact validBytes_u64BytesOnto_of hv hr, hlen.symm⟩

private theorem readDigest_valid_len {s : ByteList} (hok : (readDigest s).ok = 1) :
    (ValidBytes (readDigest s).rest → ValidBytes s) ∧
    byteListLen s = byteListLen (readDigest s).rest + 32 := by
  obtain ⟨hv, hs, hlen⟩ := readDigest_sound s hok
  exact ⟨fun hr => by rw [hs]; exact validBytes_digestBytesOnto_of hv hr, hlen.symm⟩

private theorem readOptAddr_valid_len {s : ByteList} (hok : (readOptAddr s).ok = 1) :
    (ValidBytes (readOptAddr s).rest → ValidBytes s) ∧
    byteListLen (readOptAddr s).rest + 1 ≤ byteListLen s ∧
    byteListLen s ≤ byteListLen (readOptAddr s).rest + 33 := by
  unfold readOptAddr at hok ⊢
  dsimp only at hok ⊢
  by_cases ht0 : (readU8 s).ok = 0
  · simp [ht0] at hok
  · have ht1 := (readU8_ok_01 s).resolve_left ht0
    have htf : ((readU8 s).ok == 0) = false := beq_false_of_ne ht0
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨hvt, hlt⟩ := readU8_valid_len ht1
    by_cases hv0 : (readU8 s).val = 0
    · simp only [hv0, beq_self_eq_true, ↓reduceIte] at hok ⊢
      exact ⟨hvt, by omega, by omega⟩
    · have hv0f : ((readU8 s).val == 0) = false := beq_false_of_ne hv0
      simp only [hv0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hv1 : (readU8 s).val = 1
      · simp only [hv1, beq_self_eq_true, ↓reduceIte] at hok ⊢
        by_cases ha0 : (readDigest (readU8 s).rest).ok = 0
        · simp [ha0] at hok
        · have ha1 := (readDigest_ok_zero_or_one _).resolve_left ha0
          have haf : ((readDigest (readU8 s).rest).ok == 0) = false := beq_false_of_ne ha0
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨hva, hla⟩ := readDigest_valid_len ha1
          exact ⟨fun hr => hvt (hva hr), by omega, by omega⟩
      · have hv1f : ((readU8 s).val == 1) = false := beq_false_of_ne hv1
        simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok
        cases hok

private theorem readU64VecN_valid_len :
    ∀ (n : Nat) (s : ByteList), (readU64VecN s n).ok = 1 →
      (ValidBytes (readU64VecN s n).rest → ValidBytes s) ∧
      byteListLen s = byteListLen (readU64VecN s n).rest + 8 * n
  | 0, s, _ => ⟨id, by simp [readU64VecN]⟩
  | n + 1, s, hok => by
    unfold readU64VecN at hok ⊢
    dsimp only at hok ⊢
    by_cases hr0 : (readU64LE s).ok = 0
    · simp [hr0] at hok
    · have hr1 := (readU64LE_ok_zero_or_one s).resolve_left hr0
      have hrf : ((readU64LE s).ok == 0) = false := beq_false_of_ne hr0
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hvr, hlr⟩ := readU64LE_valid_len hr1
      obtain ⟨hvt, hlt⟩ := readU64VecN_valid_len n (readU64LE s).rest hok
      exact ⟨fun hr => hvr (hvt hr), by omega⟩

private theorem readU8_vl {s : ByteList} (r : ParseNat) (hr : readU8 s = r) (hne : r.ok ≠ 0) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 1 := by
  subst hr; exact readU8_valid_len ((readU8_ok_01 s).resolve_left hne)

private theorem readU8_vlb {s : ByteList} (r : ParseNat) (hr : readU8 s = r)
    (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 1 :=
  readU8_vl r hr (by simpa [beq_eq_false_iff_ne] using h0)

private theorem readU32LE_vlb {s : ByteList} (r : ParseNat) (hr : readU32LE s = r)
    (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 4 ∧ r.val < 2 ^ 32 := by
  subst hr; exact readU32LE_valid_len ((readU32LE_ok_01 s).resolve_left (by simpa [beq_eq_false_iff_ne] using h0))

private theorem readU64LE_vl {s : ByteList} (r : ParseU64) (hr : readU64LE s = r) (hne : r.ok ≠ 0) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 8 := by
  subst hr; exact readU64LE_valid_len ((readU64LE_ok_zero_or_one s).resolve_left hne)

private theorem readU64LE_vlb {s : ByteList} (r : ParseU64) (hr : readU64LE s = r)
    (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 8 :=
  readU64LE_vl r hr (by simpa [beq_eq_false_iff_ne] using h0)

private theorem readDigest_vlb {s : ByteList} (r : ParseDigest) (hr : readDigest s = r)
    (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 32 := by
  subst hr; exact readDigest_valid_len ((readDigest_ok_zero_or_one s).resolve_left (by simpa [beq_eq_false_iff_ne] using h0))

private theorem readOptAddr_vlb {s : ByteList} (r : ParseOptAddr) (hr : readOptAddr s = r)
    (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧
    byteListLen r.rest + 1 ≤ byteListLen s ∧ byteListLen s ≤ byteListLen r.rest + 33 := by
  subst hr; exact readOptAddr_valid_len ((readOptAddr_ok_01 s).resolve_left (by simpa [beq_eq_false_iff_ne] using h0))

private theorem readU64VecN_vlb {s : ByteList} {n : Nat} (r : ParseU64List)
    (hr : readU64VecN s n = r) (h0 : (r.ok == 0) = false) :
    (ValidBytes r.rest → ValidBytes s) ∧ byteListLen s = byteListLen r.rest + 8 * n := by
  subst hr; exact readU64VecN_valid_len n s ((readU64VecN_ok_01 n s).resolve_left (by simpa [beq_eq_false_iff_ne] using h0))

private theorem aggrParseCheckEnv_valid_len {bs : ByteList} (hok : (aggrParseCheckEnv bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs ≤ 165 ∧
    (readU8 bs).val = 229 ∧
    (readU8 (readU8 bs).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 bs).rest).rest).val = 3 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 4 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 5) := by
  unfold aggrParseCheckEnv at hok; dsimp only at hok
  set rTag := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl rTag rfl h1.1
  set rFmt := readU8 rTag.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl rFmt rfl h2.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h3
  obtain ⟨hv3, hl3⟩ := readU8_vl rVal rfl h3.1
  set rSpec := readDigest rVal.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv4, hl4⟩ := readDigest_vlb rSpec rfl h4
  set rBind := readDigest rSpec.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rBind rfl h5
  set rAx := readOptAddr rBind.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv6, _, hl6u⟩ := readOptAddr_vlb rAx rfl h6
  set rRoot := readDigest rAx.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv7, hl7⟩ := readDigest_vlb rRoot rfl h7
  set rAsm := readOptAddr rRoot.rest
  obtain ⟨h8, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv8, _, hl8u⟩ := readOptAddr_vlb rAsm rfl h8
  cases hrest : rAsm.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    have hnilLen : byteListLen ByteList.nil = 0 := rfl
    rw [hrest, hnilLen] at hl8u
    refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (by rw [hrest]; trivial)))))))),
      by omega, h1.2, h2.2, ?_⟩
    rcases h3.2 with (h33 | h34) | h35
    · exact Or.inl h33
    · exact Or.inr (Or.inl h34)
    · exact Or.inr (Or.inr h35)

private theorem aggrParseCheck_valid_len {bs : ByteList} (hok : (aggrParseCheck bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs ≤ 165 ∧
    (readU8 bs).val = 228 ∧
    (readU8 (readU8 bs).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 bs).rest).rest).val = 3 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 4) := by
  unfold aggrParseCheck at hok; dsimp only at hok
  set rTag := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl rTag rfl h1.1
  set rFmt := readU8 rTag.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl rFmt rfl h2.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h3
  obtain ⟨hv3, hl3⟩ := readU8_vl rVal rfl h3.1
  set rSpec := readDigest rVal.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv4, hl4⟩ := readDigest_vlb rSpec rfl h4
  set rBind := readDigest rSpec.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rBind rfl h5
  set rAx := readOptAddr rBind.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv6, _, hl6u⟩ := readOptAddr_vlb rAx rfl h6
  set rConst := readDigest rAx.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv7, hl7⟩ := readDigest_vlb rConst rfl h7
  set rAsm := readOptAddr rConst.rest
  obtain ⟨h8, hok⟩ := ite_bad_ok (ok := ParseCheckEnvOut.ok) rfl hok
  obtain ⟨hv8, _, hl8u⟩ := readOptAddr_vlb rAsm rfl h8
  cases hrest : rAsm.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    have hnilLen : byteListLen ByteList.nil = 0 := rfl
    rw [hrest, hnilLen] at hl8u
    exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (by rw [hrest]; trivial)))))))),
      by omega, h1.2, h2.2, h3.2⟩

private theorem aggrParseBinding_valid_len {bs : ByteList} (hok : (aggrParseBinding bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs = 68 ∧
    (readU8 bs).val = 232 ∧ (readU8 (readU8 bs).rest).val = 2 := by
  unfold aggrParseBinding at hok; dsimp only at hok
  set r0 := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl r0 rfl h1.1
  set r1 := readU8 r0.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl r1 rfl h2.1
  set rFmt := readU8 r1.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h3
  obtain ⟨hv3, hl3⟩ := readU8_vl rFmt rfl h3.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h4
  obtain ⟨hv4, hl4⟩ := readU8_vl rVal rfl h4.1
  set rSpec := readDigest rVal.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rSpec rfl h5
  set rBind := readDigest rSpec.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseBindingOut.ok) rfl hok
  obtain ⟨hv6, hl6⟩ := readDigest_vlb rBind rfl h6
  cases hrest : rBind.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    have hnilLen : byteListLen ByteList.nil = 0 := rfl
    rw [hrest, hnilLen] at hl6
    exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (by rw [hrest]; trivial)))))),
      by omega, h1.2, h2.2⟩

private theorem aggrParseCatalog_valid_len {bs : ByteList} (hok : (aggrParseCatalog bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs = 36 ∧
    (readU8 bs).val = 232 ∧ (readU8 (readU8 bs).rest).val = 0 := by
  unfold aggrParseCatalog at hok; dsimp only at hok
  set r0 := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseCatalogOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl r0 rfl h1.1
  set r1 := readU8 r0.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseCatalogOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl r1 rfl h2.1
  set rFmt := readU8 r1.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseCatalogOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h3
  obtain ⟨hv3, hl3⟩ := readU8_vl rFmt rfl h3.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseCatalogOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h4
  obtain ⟨hv4, hl4⟩ := readU8_vl rVal rfl h4.1
  set rMem := readDigest rVal.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseCatalogOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rMem rfl h5
  cases hrest : rMem.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    have hnilLen : byteListLen ByteList.nil = 0 := rfl
    rw [hrest, hnilLen] at hl5
    exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (by rw [hrest]; trivial))))),
      by omega, h1.2, h2.2⟩

private theorem aggrParseRange_valid_len {bs : ByteList} (hok : (aggrParseRange bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs = 73 ∧ (readU8 bs).val = 82 := by
  unfold aggrParseRange at hok; dsimp only at hok
  set rTag := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl rTag rfl h1.1
  set rd := readDigest rTag.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  obtain ⟨hv2, hl2⟩ := readDigest_vlb rd rfl h2
  set rLo := readU64LE rd.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h3
  obtain ⟨hv3, hl3⟩ := readU64LE_vl rLo rfl h3.1
  set rHi := readU64LE rLo.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h4
  obtain ⟨hv4, hl4⟩ := readU64LE_vl rHi rfl h4.1
  set r0 := readU64LE rHi.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5
  obtain ⟨hv5, hl5⟩ := readU64LE_vl r0 rfl h5.1
  set r1 := readU64LE r0.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h6
  obtain ⟨hv6, hl6⟩ := readU64LE_vl r1 rfl h6.1
  set r2 := readU64LE r1.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseRangeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h7
  obtain ⟨hv7, hl7⟩ := readU64LE_vl r2 rfl h7.1
  cases hrest : r2.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    have hnilLen : byteListLen ByteList.nil = 0 := rfl
    rw [hrest, hnilLen] at hl7
    exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (by rw [hrest]; trivial))))))),
      by omega, h1.2⟩

private theorem aggrParseDynamicLink_valid_len {bs : ByteList}
    (hok : (aggrParseDynamicLink bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs ≤ 1024 * 2 ^ 64 ∧
    (readU8 bs).val = 232 ∧ (readU8 (readU8 bs).rest).val = 13 := by
  unfold aggrParseDynamicLink at hok; dsimp only at hok
  set r0 := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl r0 rfl h1.1
  set r1 := readU8 r0.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl r1 rfl h2.1
  set rVk := readDigest r1.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv3, hl3⟩ := readDigest_vlb rVk rfl h3
  set rEntry := readU64LE rVk.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv4, hl4⟩ := readU64LE_vlb rEntry rfl h4
  set rNin := readU32LE rEntry.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv5, hl5, h5lt⟩ := readU32LE_vlb rNin rfl h5
  set rIn := readU64VecN rNin.rest rNin.val
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv6, hl6⟩ := readU64VecN_vlb rIn rfl h6
  set rNout := readU32LE rIn.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv7, hl7, h7lt⟩ := readU32LE_vlb rNout rfl h7
  set rOut := readU64VecN rNout.rest rNout.val
  obtain ⟨h8, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv8, hl8⟩ := readU64VecN_vlb rOut rfl h8
  set rBtag := readU8 rOut.rest
  obtain ⟨h9, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
  obtain ⟨hv9, hl9⟩ := readU8_vlb rBtag rfl h9
  by_cases hbt0 : rBtag.val = 0
  · simp only [hbt0, beq_self_eq_true, ↓reduceIte] at hok
    cases hrest : rBtag.rest with
    | cons _ _ => rw [hrest] at hok; cases hok
    | nil =>
      have hnilLen : byteListLen ByteList.nil = 0 := rfl
      rw [hrest, hnilLen] at hl9
      exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (by rw [hrest]; trivial))))))))),
        by omega, h1.2, h2.2⟩
  · simp only [beq_false_of_ne hbt0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hbt1 : rBtag.val = 1
    · simp only [hbt1, beq_self_eq_true, ↓reduceIte] at hok
      set rSpec := readDigest rBtag.rest
      obtain ⟨h10, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
      obtain ⟨hv10, hl10⟩ := readDigest_vlb rSpec rfl h10
      set rBind := readDigest rSpec.rest
      obtain ⟨h11, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
      obtain ⟨hv11, hl11⟩ := readDigest_vlb rBind rfl h11
      set rTgt := readDigest rBind.rest
      obtain ⟨h12, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
      obtain ⟨hv12, hl12⟩ := readDigest_vlb rTgt rfl h12
      set rCodec := readU64LE rTgt.rest
      obtain ⟨h13, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
      obtain ⟨hv13, hl13⟩ := readU64LE_vlb rCodec rfl h13
      set rCert := readDigest rCodec.rest
      obtain ⟨h14, hok⟩ := ite_bad_ok (ok := ParseDynamicLinkOut.ok) rfl hok
      obtain ⟨hv14, hl14⟩ := readDigest_vlb rCert rfl h14
      cases hrest : rCert.rest with
      | cons _ _ => rw [hrest] at hok; cases hok
      | nil =>
        have hnilLen : byteListLen ByteList.nil = 0 := rfl
        rw [hrest, hnilLen] at hl14
        exact ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (hv10 (hv11 (hv12 (hv13 (hv14
          (by rw [hrest]; trivial)))))))))))))), by omega, h1.2, h2.2⟩
    · simp only [beq_false_of_ne hbt1, Bool.false_eq_true, ↓reduceIte] at hok
      cases hok

private theorem aggrParseEvalAssumed_valid_len {bs : ByteList}
    (hok : (aggrParseEvalAssumed bs).ok = 1) :
    ValidBytes bs ∧ byteListLen bs ≤ 235 ∧
    ((readU8 bs).val = 228 ∨ (readU8 bs).val = 229) ∧
    (readU8 (readU8 bs).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 bs).rest).rest).val = 10 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 11 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 12 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 13 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 16 ∨
     (readU8 (readU8 (readU8 bs).rest).rest).val = 17) := by
  unfold aggrParseEvalAssumed at hok; dsimp only at hok
  set rTag := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl rTag rfl h1.1
  set rFmt := readU8 rTag.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl rFmt rfl h2.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv3, hl3⟩ := readU8_vlb rVal rfl h3
  set rSpec := readDigest rVal.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv4, hl4⟩ := readDigest_vlb rSpec rfl h4
  set rBind := readDigest rSpec.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rBind rfl h5
  set rAx := readOptAddr rBind.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv6, _, hl6u⟩ := readOptAddr_vlb rAx rfl h6
  set rTgt := readDigest rAx.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv7, hl7⟩ := readDigest_vlb rTgt rfl h7
  set rAsm := readOptAddr rTgt.rest
  obtain ⟨h8, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
  obtain ⟨hv8, _, hl8u⟩ := readOptAddr_vlb rAsm rfl h8
  by_cases hvUnl : rVal.val = 10 ∨ rVal.val = 11 ∨ rVal.val = 16 ∨ rVal.val = 17
  · have hb : (rVal.val == 10 || rVal.val == 11 || rVal.val == 16 || rVal.val == 17) = true := by
      rcases hvUnl with h | h | h | h <;> simp [h]
    simp only [hb, ↓reduceIte] at hok
    set rEval := readDigest rAsm.rest
    obtain ⟨h9, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
    obtain ⟨hv9, hl9⟩ := readDigest_vlb rEval rfl h9
    cases hrest : rEval.rest with
    | cons _ _ => rw [hrest] at hok; cases hok
    | nil =>
      have hnilLen : byteListLen ByteList.nil = 0 := rfl
      rw [hrest, hnilLen] at hl9
      refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (by rw [hrest]; trivial))))))))),
        by omega, h1.2, h2.2, ?_⟩
      rcases hvUnl with h10 | h11 | h16 | h17
      · exact Or.inl h10
      · exact Or.inr (Or.inl h11)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h17))))
  · have hbf : (rVal.val == 10 || rVal.val == 11 || rVal.val == 16 || rVal.val == 17) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨fun h => hvUnl (Or.inl h), fun h => hvUnl (Or.inr (Or.inl h))⟩,
        fun h => hvUnl (Or.inr (Or.inr (Or.inl h)))⟩,
        fun h => hvUnl (Or.inr (Or.inr (Or.inr h)))⟩
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hv1213 : rVal.val = 12 ∨ rVal.val = 13
    · have hb : (rVal.val == 12 || rVal.val == 13) = true := by rcases hv1213 with h | h <;> simp [h]
      simp only [hb, ↓reduceIte] at hok
      set rEvalOpt := readOptAddr rAsm.rest
      obtain ⟨h9, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
      obtain ⟨hv9, _, hl9u⟩ := readOptAddr_vlb rEvalOpt rfl h9
      cases hev : rEvalOpt.val with
      | none => rw [hev] at hok; cases hok
      | some evalRoot =>
        rw [hev] at hok; dsimp only at hok
        set rLnk := readDigest rEvalOpt.rest
        obtain ⟨h10, hok⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hok
        obtain ⟨hv10, hl10⟩ := readDigest_vlb rLnk rfl h10
        cases hrest : rLnk.rest with
        | cons _ _ => rw [hrest] at hok; cases hok
        | nil =>
          have hnilLen : byteListLen ByteList.nil = 0 := rfl
          rw [hrest, hnilLen] at hl10
          refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (hv10 (by rw [hrest]; trivial)))))))))),
            by omega, h1.2, h2.2, ?_⟩
          rcases hv1213 with h12 | h13
          · exact Or.inr (Or.inr (Or.inl h12))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h13)))
    · have hbf2 : (rVal.val == 12 || rVal.val == 13) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => hv1213 (Or.inl h), fun h => hv1213 (Or.inr h)⟩
      simp only [hbf2, Bool.false_eq_true, ↓reduceIte] at hok
      cases hok

private theorem aggrParseEvalDischargeOut_valid_len {bs : ByteList} {t c0 : Nat}
    (hok : (aggrParseEvalDischargeOut bs t c0).ok = 1) :
    ValidBytes bs ∧ 101 ≤ byteListLen bs ∧ byteListLen bs ≤ 235 ∧
    (c0 = 10 ∨ c0 = 11 ∨ c0 = 12 ∨ c0 = 13 ∨ c0 = 16 ∨ c0 = 17) ∧
    (readU8 bs).val = t ∧ (readU8 (readU8 bs).rest).val = 4 ∧
    ((c0 = 10 ∨ c0 = 12 ∨ c0 = 16) →
      ((readU8 (readU8 (readU8 bs).rest).rest).val = 12 ∨
       (readU8 (readU8 (readU8 bs).rest).rest).val = 14 ∨
       (readU8 (readU8 (readU8 bs).rest).rest).val = 16) ∧
      aggrParseEvalDischargeOut bs t 10 = aggrParseEvalDischargeOut bs t c0) ∧
    ((c0 = 11 ∨ c0 = 13 ∨ c0 = 17) →
      ((readU8 (readU8 (readU8 bs).rest).rest).val = 13 ∨
       (readU8 (readU8 (readU8 bs).rest).rest).val = 15 ∨
       (readU8 (readU8 (readU8 bs).rest).rest).val = 17) ∧
      aggrParseEvalDischargeOut bs t 11 = aggrParseEvalDischargeOut bs t c0) := by
  have hok0 := hok
  unfold aggrParseEvalDischargeOut at hok; dsimp only at hok
  obtain ⟨hc0, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  have hc0' : c0 = 10 ∨ c0 = 11 ∨ c0 = 12 ∨ c0 = 13 ∨ c0 = 16 ∨ c0 = 17 := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hc0
    rcases hc0 with ((((h | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  set rTag := readU8 bs
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  obtain ⟨hv1, hl1⟩ := readU8_vl rTag rfl h1.1
  set rFmt := readU8 rTag.rest
  obtain ⟨h2, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2
  obtain ⟨hv2, hl2⟩ := readU8_vl rFmt rfl h2.1
  set rVal := readU8 rFmt.rest
  obtain ⟨h3, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv3, hl3⟩ := readU8_vlb rVal rfl h3
  set rSpec := readDigest rVal.rest
  obtain ⟨h4, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv4, hl4⟩ := readDigest_vlb rSpec rfl h4
  set rBind := readDigest rSpec.rest
  obtain ⟨h5, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv5, hl5⟩ := readDigest_vlb rBind rfl h5
  set rAx := readOptAddr rBind.rest
  obtain ⟨h6, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv6, hl6l, hl6u⟩ := readOptAddr_vlb rAx rfl h6
  set rTgt := readDigest rAx.rest
  obtain ⟨h7, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv7, hl7⟩ := readDigest_vlb rTgt rfl h7
  set rAsm := readOptAddr rTgt.rest
  obtain ⟨h8, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
  obtain ⟨hv8, hl8l, hl8u⟩ := readOptAddr_vlb rAsm rfl h8
  have h10_12 : rVal.val = 12 → aggrParseEvalDischargeOut bs t 10 = aggrParseEvalDischargeOut bs t 12 := by
    intro h12
    have h12' : (readU8 (readU8 (readU8 bs).rest).rest).val = 12 := h12
    unfold aggrParseEvalDischargeOut; dsimp only
    simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    change (if (rTag.ok == 0 || rTag.val != t) = true then _ else _) =
           (if (rTag.ok == 0 || rTag.val != t) = true then _ else _)
    simp only [beq_false_of_ne h1.1, h1.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _) =
           (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _)
    simp only [beq_false_of_ne h2.1, h2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rVal.ok == 0) = true then _ else _) = (if (rVal.ok == 0) = true then _ else _)
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    change (if (rSpec.ok == 0) = true then _ else _) = (if (rSpec.ok == 0) = true then _ else _)
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    change (if (rBind.ok == 0) = true then _ else _) = (if (rBind.ok == 0) = true then _ else _)
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    change (if (rAx.ok == 0) = true then _ else _) = (if (rAx.ok == 0) = true then _ else _)
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    change (if (rTgt.ok == 0) = true then _ else _) = (if (rTgt.ok == 0) = true then _ else _)
    simp only [h7, Bool.false_eq_true, ↓reduceIte]
    change (if (rAsm.ok == 0) = true then _ else _) = (if (rAsm.ok == 0) = true then _ else _)
    simp only [h8, Bool.false_eq_true, ↓reduceIte, h12']
    rfl
  have h10_16 : (rVal.val = 14 ∨ rVal.val = 16) → aggrParseEvalDischargeOut bs t 10 = aggrParseEvalDischargeOut bs t 16 := by
    intro h1416
    have h1416' : (readU8 (readU8 (readU8 bs).rest).rest).val = 14 ∨
        (readU8 (readU8 (readU8 bs).rest).rest).val = 16 := h1416
    unfold aggrParseEvalDischargeOut; dsimp only
    simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    change (if (rTag.ok == 0 || rTag.val != t) = true then _ else _) =
           (if (rTag.ok == 0 || rTag.val != t) = true then _ else _)
    simp only [beq_false_of_ne h1.1, h1.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _) =
           (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _)
    simp only [beq_false_of_ne h2.1, h2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rVal.ok == 0) = true then _ else _) = (if (rVal.ok == 0) = true then _ else _)
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    change (if (rSpec.ok == 0) = true then _ else _) = (if (rSpec.ok == 0) = true then _ else _)
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    change (if (rBind.ok == 0) = true then _ else _) = (if (rBind.ok == 0) = true then _ else _)
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    change (if (rAx.ok == 0) = true then _ else _) = (if (rAx.ok == 0) = true then _ else _)
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    change (if (rTgt.ok == 0) = true then _ else _) = (if (rTgt.ok == 0) = true then _ else _)
    simp only [h7, Bool.false_eq_true, ↓reduceIte]
    change (if (rAsm.ok == 0) = true then _ else _) = (if (rAsm.ok == 0) = true then _ else _)
    simp only [h8, Bool.false_eq_true, ↓reduceIte]
    rcases h1416' with h14 | h16
    · simp only [h14]; rfl
    · simp only [h16]; rfl
  have h11_13 : rVal.val = 13 → aggrParseEvalDischargeOut bs t 11 = aggrParseEvalDischargeOut bs t 13 := by
    intro h13
    have h13' : (readU8 (readU8 (readU8 bs).rest).rest).val = 13 := h13
    unfold aggrParseEvalDischargeOut; dsimp only
    simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    change (if (rTag.ok == 0 || rTag.val != t) = true then _ else _) =
           (if (rTag.ok == 0 || rTag.val != t) = true then _ else _)
    simp only [beq_false_of_ne h1.1, h1.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _) =
           (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _)
    simp only [beq_false_of_ne h2.1, h2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rVal.ok == 0) = true then _ else _) = (if (rVal.ok == 0) = true then _ else _)
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    change (if (rSpec.ok == 0) = true then _ else _) = (if (rSpec.ok == 0) = true then _ else _)
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    change (if (rBind.ok == 0) = true then _ else _) = (if (rBind.ok == 0) = true then _ else _)
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    change (if (rAx.ok == 0) = true then _ else _) = (if (rAx.ok == 0) = true then _ else _)
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    change (if (rTgt.ok == 0) = true then _ else _) = (if (rTgt.ok == 0) = true then _ else _)
    simp only [h7, Bool.false_eq_true, ↓reduceIte]
    change (if (rAsm.ok == 0) = true then _ else _) = (if (rAsm.ok == 0) = true then _ else _)
    simp only [h8, Bool.false_eq_true, ↓reduceIte, h13']
    rfl
  have h11_17 : (rVal.val = 15 ∨ rVal.val = 17) → aggrParseEvalDischargeOut bs t 11 = aggrParseEvalDischargeOut bs t 17 := by
    intro h1517
    have h1517' : (readU8 (readU8 (readU8 bs).rest).rest).val = 15 ∨
        (readU8 (readU8 (readU8 bs).rest).rest).val = 17 := h1517
    unfold aggrParseEvalDischargeOut; dsimp only
    simp only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    change (if (rTag.ok == 0 || rTag.val != t) = true then _ else _) =
           (if (rTag.ok == 0 || rTag.val != t) = true then _ else _)
    simp only [beq_false_of_ne h1.1, h1.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _) =
           (if (rFmt.ok == 0 || rFmt.val != 4) = true then _ else _)
    simp only [beq_false_of_ne h2.1, h2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    change (if (rVal.ok == 0) = true then _ else _) = (if (rVal.ok == 0) = true then _ else _)
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    change (if (rSpec.ok == 0) = true then _ else _) = (if (rSpec.ok == 0) = true then _ else _)
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    change (if (rBind.ok == 0) = true then _ else _) = (if (rBind.ok == 0) = true then _ else _)
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    change (if (rAx.ok == 0) = true then _ else _) = (if (rAx.ok == 0) = true then _ else _)
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    change (if (rTgt.ok == 0) = true then _ else _) = (if (rTgt.ok == 0) = true then _ else _)
    simp only [h7, Bool.false_eq_true, ↓reduceIte]
    change (if (rAsm.ok == 0) = true then _ else _) = (if (rAsm.ok == 0) = true then _ else _)
    simp only [h8, Bool.false_eq_true, ↓reduceIte]
    rcases h1517' with h15 | h17
    · simp only [h15]; rfl
    · simp only [h17]; rfl
  let ba := if c0 == 10 || c0 == 12 || c0 == 16 then 0 else 1
  by_cases hlnk : rVal.val = 12 + ba
  · simp only [ba, hlnk, beq_self_eq_true, ↓reduceIte] at hok
    obtain ⟨hNotP, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
    set rEvalOpt := readOptAddr rAsm.rest
    obtain ⟨h9, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
    obtain ⟨hv9, hl9l, hl9u⟩ := readOptAddr_vlb rEvalOpt rfl h9
    set rLnk := readDigest rEvalOpt.rest
    obtain ⟨h10, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
    obtain ⟨hv10, hl10⟩ := readDigest_vlb rLnk rfl h10
    cases hrest : rLnk.rest with
    | cons _ _ => rw [hrest] at hok; cases hok
    | nil =>
      have hnilLen : byteListLen ByteList.nil = 0 := rfl
      rw [hrest, hnilLen] at hl10
      refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (hv10 (by rw [hrest]; trivial)))))))))),
        by omega, by omega, hc0', h1.2, h2.2, ?_, ?_⟩
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl (by simpa [ba] using hlnk), rfl⟩
        · have h12 : rVal.val = 12 := by simpa [ba] using hlnk
          exact ⟨Or.inl h12, h10_12 h12⟩
        · simp at hNotP
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl (by simpa [ba] using hlnk), rfl⟩
        · have h13 : rVal.val = 13 := by simpa [ba] using hlnk
          exact ⟨Or.inl h13, h11_13 h13⟩
        · simp at hNotP
  · simp only [ba, beq_false_of_ne hlnk, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨hNotL, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
    by_cases hm2p : rVal.val = 16 + ba
    · simp only [ba, hm2p, beq_self_eq_true, ↓reduceIte] at hok
      set rEval := readDigest rAsm.rest
      obtain ⟨h9, hok⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hok
      obtain ⟨hv9, hl9⟩ := readDigest_vlb rEval rfl h9
      cases hrest : rEval.rest with
      | cons _ _ => rw [hrest] at hok; cases hok
      | nil =>
        have hnilLen : byteListLen ByteList.nil = 0 := rfl
        rw [hrest, hnilLen] at hl9
        refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (hv9 (by rw [hrest]; trivial))))))))),
          by omega, by omega, hc0', h1.2, h2.2, ?_, ?_⟩
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inr (by simpa [ba] using hm2p)), rfl⟩
          · simp at hNotL
          · have h16 : rVal.val = 16 := by simpa [ba] using hm2p
            exact ⟨Or.inr (Or.inr h16), h10_16 (Or.inr h16)⟩
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inr (by simpa [ba] using hm2p)), rfl⟩
          · simp at hNotL
          · have h17 : rVal.val = 17 := by simpa [ba] using hm2p
            exact ⟨Or.inr (Or.inr h17), h11_17 (Or.inr h17)⟩
    · simp only [ba, beq_false_of_ne hm2p, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hm2f : rVal.val = 14 + ba
      · simp only [ba, hm2f, beq_self_eq_true, ↓reduceIte] at hok
        cases hrest : rAsm.rest with
        | cons _ _ => rw [hrest] at hok; cases hok
        | nil =>
          have hnilLen : byteListLen ByteList.nil = 0 := rfl
          rw [hrest, hnilLen] at hl8l hl8u
          refine ⟨hv1 (hv2 (hv3 (hv4 (hv5 (hv6 (hv7 (hv8 (by rw [hrest]; trivial)))))))),
            by omega, by omega, hc0', h1.2, h2.2, ?_, ?_⟩
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inl (by simpa [ba] using hm2f)), rfl⟩
            · simp at hNotL
            · have h14 : rVal.val = 14 := by simpa [ba] using hm2f
              exact ⟨Or.inr (Or.inl h14), h10_16 (Or.inl h14)⟩
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inl (by simpa [ba] using hm2f)), rfl⟩
            · simp at hNotL
            · have h15 : rVal.val = 15 := by simpa [ba] using hm2f
              exact ⟨Or.inr (Or.inl h15), h11_17 (Or.inl h15)⟩
      · simp only [ba, beq_false_of_ne hm2f, Bool.false_eq_true, ↓reduceIte] at hok
        cases hok

private theorem packDigest_inj {d₁ d₂ : Digest32} (h : packDigest d₁ = packDigest d₂) :
    d₁ = d₂ := by
  rcases d₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases d₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [packDigest, Digest32Words.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  congr 1 <;> exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by assumption))

private theorem validBytes_ofUInt8List : ∀ xs : List UInt8, ValidBytes (ofUInt8List xs)
  | [] => trivial
  | b :: rest => ⟨UInt8.toNat_lt b, validBytes_ofUInt8List rest⟩

private theorem validBytes_byteArrayToByteList (ba : ByteArray) :
    ValidBytes (byteArrayToByteList ba) :=
  validBytes_ofUInt8List ba.data.toList

private theorem byteListToUInt8List_ofUInt8List :
    ∀ xs : List UInt8, byteListToUInt8List (ofUInt8List xs) = xs
  | [] => rfl
  | b :: rest => by
    simp only [ofUInt8List, byteListToUInt8List, List.cons.injEq]
    exact ⟨UInt8.ofNat_toNat, byteListToUInt8List_ofUInt8List rest⟩

private theorem byteListToByteArray_byteArrayToByteList (ba : ByteArray) :
    byteListToByteArray (byteArrayToByteList ba) = ba := by
  cases ba with
  | mk arr =>
    unfold byteListToByteArray byteArrayToByteList
    rw [byteListToUInt8List_ofUInt8List]

private theorem ofUInt8List_byteListToUInt8List_eq_norm :
    ∀ bs : ByteList, ofUInt8List (byteListToUInt8List bs) = normByteList bs
  | .nil => rfl
  | .cons b rest => by
    simp only [byteListToUInt8List, ofUInt8List, normByteList, ByteList.cons.injEq]
    refine ⟨?_, ofUInt8List_byteListToUInt8List_eq_norm rest⟩
    exact UInt8.toNat_ofNat'

private theorem byteArrayToByteList_byteListToByteArray_eq_norm (bs : ByteList) :
    byteArrayToByteList (byteListToByteArray bs) = normByteList bs := by
  unfold byteArrayToByteList byteListToByteArray
  simpa using ofUInt8List_byteListToUInt8List_eq_norm bs

private theorem normByteList_eq_of_valid : ∀ {bs : ByteList}, ValidBytes bs → normByteList bs = bs
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hrest⟩ => by
    simp only [normByteList, Nat.mod_eq_of_lt hb, normByteList_eq_of_valid hrest]

private theorem byteArrayToByteList_byteListToByteArray_of_valid {bs : ByteList}
    (hv : ValidBytes bs) :
    byteArrayToByteList (byteListToByteArray bs) = bs := by
  rw [byteArrayToByteList_byteListToByteArray_eq_norm, normByteList_eq_of_valid hv]

private theorem list_find_some_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {a : α}, a ∈ xs → p a = true →
      ∃ b, xs.find? p = some b ∧ b ∈ xs ∧ p b = true
  | [], _, h, _ => by cases h
  | x :: xs, a, hmem, hpa => by
    unfold List.find?
    cases hpx : p x with
    | true => exact ⟨x, rfl, List.mem_cons_self, hpx⟩
    | false =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [hpa] at hpx; cases hpx
      · obtain ⟨b, hfind, hbmem, hpb⟩ := list_find_some_of_mem p htail hpa
        exact ⟨b, hfind, List.mem_cons_of_mem x hbmem, hpb⟩

private theorem byteList_eq_of_packDigest_blake3_eq_on {tbl : List ByteArray}
    (hB : Blake3BindingOn tbl) {bs₁ bs₂ : ByteList}
    (hv₁ : ValidBytes bs₁) (hl₁ : byteListLen bs₁ ≤ 1024 * 2 ^ 64)
    (hm₁ : byteListToByteArray bs₁ ∈ tbl)
    (hv₂ : ValidBytes bs₂) (hl₂ : byteListLen bs₂ ≤ 1024 * 2 ^ 64)
    (hm₂ : byteListToByteArray bs₂ ∈ tbl)
    (heq : packDigest (blake3HashBytes bs₁) = packDigest (blake3HashBytes bs₂)) :
    bs₁ = bs₂ := by
  have hb3 : blake3HashBytes bs₁ = blake3HashBytes bs₂ := packDigest_inj heq
  have haddr : digestBytesToAddress (bytesToAddr bs₁) = digestBytesToAddress (bytesToAddr bs₂) := by
    unfold bytesToAddr; rw [hb3]
  rw [← address_blake3Pure_eq_bytesToAddr_any hl₁, ← address_blake3Pure_eq_bytesToAddr_any hl₂] at haddr
  have hba := hB.no_collision _ hm₁ _ hm₂ haddr
  have hlist : byteListToUInt8List bs₁ = byteListToUInt8List bs₂ := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa only [byteListToByteArray] using hc
  exact byteList_eq_of_toUInt8List_eq hv₁ hv₂ hlist

private theorem byteList_eq_of_bytesToAddr_eq_on {tbl : List ByteArray}
    (hB : Blake3BindingOn tbl) {bs₁ bs₂ : ByteList}
    (hv₁ : ValidBytes bs₁) (hl₁ : byteListLen bs₁ ≤ 1024 * 2 ^ 64)
    (hm₁ : byteListToByteArray bs₁ ∈ tbl)
    (hv₂ : ValidBytes bs₂) (hl₂ : byteListLen bs₂ ≤ 1024 * 2 ^ 64)
    (hm₂ : byteListToByteArray bs₂ ∈ tbl)
    (heq : digestBytesToAddress (bytesToAddr bs₁) = digestBytesToAddress (bytesToAddr bs₂)) :
    bs₁ = bs₂ := by
  rw [← address_blake3Pure_eq_bytesToAddr_any hl₁, ← address_blake3Pure_eq_bytesToAddr_any hl₂] at heq
  have hba := hB.no_collision _ hm₁ _ hm₂ heq
  have hlist : byteListToUInt8List bs₁ = byteListToUInt8List bs₂ := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa only [byteListToByteArray] using hc
  exact byteList_eq_of_toUInt8List_eq hv₁ hv₂ hlist

/-! ### Lossless Table-Backed Canonical `AggrTreeDecoders` Construction & Proofs -/

/-- Normalized 64-bit little-endian natural number value of `U64Bytes` (all 8 bytes mod 256,
strictly `< 2^64`). -/
def u64BytesToNatNorm (x : U64Bytes) : Nat :=
  (x.b0 % 256 + 256 * (x.b1 % 256) + 65536 * (x.b2 % 256) + 16777216 * (x.b3 % 256)) +
  4294967296 * (x.b4 % 256 + 256 * (x.b5 % 256) + 65536 * (x.b6 % 256) + 16777216 * (x.b7 % 256))

/-- Lossless 64-bit `UInt64` value of `U64Bytes` (preserves all 64 bits without reducing mod `p_GL`). -/
def u64BytesToUInt64 (x : U64Bytes) : UInt64 :=
  UInt64.ofNat (u64BytesToNatNorm x)

/-- Full 256-bit lossless natural-number value of a 32-byte `DigestBytes`
(`d0 + 2^64 * d1 + 2^128 * d2 + 2^192 * d3`). Injective on `ValidDigestBytes`. -/
def digestBytesToNat256 (d : DigestBytes) : Nat :=
  u64BytesToNatNorm d.d0 +
  2 ^ 64 * u64BytesToNatNorm d.d1 +
  2 ^ 128 * u64BytesToNatNorm d.d2 +
  2 ^ 192 * u64BytesToNatNorm d.d3

private theorem u64BytesToNatNorm_lt (x : U64Bytes) : u64BytesToNatNorm x < 2 ^ 64 := by
  unfold u64BytesToNatNorm
  have h0 := Nat.mod_lt x.b0 (by decide : 0 < 256)
  have h1 := Nat.mod_lt x.b1 (by decide : 0 < 256)
  have h2 := Nat.mod_lt x.b2 (by decide : 0 < 256)
  have h3 := Nat.mod_lt x.b3 (by decide : 0 < 256)
  have h4 := Nat.mod_lt x.b4 (by decide : 0 < 256)
  have h5 := Nat.mod_lt x.b5 (by decide : 0 < 256)
  have h6 := Nat.mod_lt x.b6 (by decide : 0 < 256)
  have h7 := Nat.mod_lt x.b7 (by decide : 0 < 256)
  omega

private theorem u64BytesToUInt64_inj {x y : U64Bytes}
    (hx : ValidU64Bytes x) (hy : ValidU64Bytes y)
    (heq : u64BytesToUInt64 x = u64BytesToUInt64 y) : x = y := by
  have hnat : u64BytesToNatNorm x = u64BytesToNatNorm y := by
    have hto := congrArg UInt64.toNat heq
    simp only [u64BytesToUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (u64BytesToNatNorm_lt x), Nat.mod_eq_of_lt (u64BytesToNatNorm_lt y)] at hto
    exact hto
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp only [ValidU64Bytes] at hx hy
  rcases hx with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hy with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  simp only [u64BytesToNatNorm, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1,
    Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt ha5,
    Nat.mod_eq_of_lt ha6, Nat.mod_eq_of_lt ha7, Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb1,
    Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3, Nat.mod_eq_of_lt hb4, Nat.mod_eq_of_lt hb5,
    Nat.mod_eq_of_lt hb6, Nat.mod_eq_of_lt hb7] at hnat
  congr 1 <;> omega

/-- Full 256-bit injectivity of `digestBytesToNat256` on valid 32-byte digests. -/
theorem digestBytesToNat256_inj {d₁ d₂ : DigestBytes}
    (h1 : ValidDigestBytes d₁) (h2 : ValidDigestBytes d₂)
    (heq : digestBytesToNat256 d₁ = digestBytesToNat256 d₂) : d₁ = d₂ := by
  have h01 : u64BytesToNatNorm d₁.d0 = u64BytesToNatNorm d₂.d0 ∧
      u64BytesToNatNorm d₁.d1 = u64BytesToNatNorm d₂.d1 ∧
      u64BytesToNatNorm d₁.d2 = u64BytesToNatNorm d₂.d2 ∧
      u64BytesToNatNorm d₁.d3 = u64BytesToNatNorm d₂.d3 := by
    unfold digestBytesToNat256 at heq
    have l0 := u64BytesToNatNorm_lt d₁.d0; have r0 := u64BytesToNatNorm_lt d₂.d0
    have l1 := u64BytesToNatNorm_lt d₁.d1; have r1 := u64BytesToNatNorm_lt d₂.d1
    have l2 := u64BytesToNatNorm_lt d₁.d2; have r2 := u64BytesToNatNorm_lt d₂.d2
    have l3 := u64BytesToNatNorm_lt d₁.d3; have r3 := u64BytesToNatNorm_lt d₂.d3
    omega
  rcases d₁ with ⟨a0, a1, a2, a3⟩
  rcases d₂ with ⟨b0, b1, b2, b3⟩
  congr 1
  · exact u64BytesToUInt64_inj h1.1 h2.1 (by unfold u64BytesToUInt64; rw [h01.1])
  · exact u64BytesToUInt64_inj h1.2.1 h2.2.1 (by unfold u64BytesToUInt64; rw [h01.2.1])
  · exact u64BytesToUInt64_inj h1.2.2.1 h2.2.2.1 (by unfold u64BytesToUInt64; rw [h01.2.2.1])
  · exact u64BytesToUInt64_inj h1.2.2.2 h2.2.2.2 (by unfold u64BytesToUInt64; rw [h01.2.2.2])

/-- Convert a `U64List` faithfully into an `Array UInt64`. -/
def u64ListToListUInt64 : U64List → List UInt64
  | .nil => []
  | .cons w rest => u64BytesToUInt64 w :: u64ListToListUInt64 rest

/-- Convert a `U64List` faithfully into an `Array UInt64`. -/
def u64ListToArray (xs : U64List) : Array UInt64 :=
  (u64ListToListUInt64 xs).toArray

/-- Decode a parsed `0xE8 0x0E` `EvalAssumption` faithfully into `Ix.DynamicLink.EvalAssumption`. -/
def evalAssumptionOfParsed (p : ParseEvalAssumptionOut) : Ix.DynamicLink.EvalAssumption :=
  { lhs := digestBytesToAddress p.lhs
    rhs := digestBytesToAddress p.rhs
    typ := digestBytesToAddress p.typ
    circuit? := match p.circuit with
      | .noCircuitRef => none
      | .someCircuitRef vk entry =>
          some { vkDigest := digestBytesToAddress vk
                 entryIdx := u64BytesToUInt64 entry } }

/-- Parse a canonical 210-byte `0xE8 0x0F` `LinkedCircuitEntry` preimage (`aggrLinkedEntryAddr`). -/
def parseLinkedEntry (bytes : ByteList) : Option Ix.DynamicLink.LinkedCircuitEntry :=
  let r0 := readU8 bytes
  if r0.ok == 0 || r0.val != 232 then none else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 15 then none else
  let rVk := readDigest r1.rest
  if rVk.ok == 0 then none else
  let rEntry := readU64LE rVk.rest
  if rEntry.ok == 0 then none else
  let rCodec := readU64LE rEntry.rest
  if rCodec.ok == 0 then none else
  let rTgt := readDigest rCodec.rest
  if rTgt.ok == 0 then none else
  let rCert := readDigest rTgt.rest
  if rCert.ok == 0 then none else
  let rTyp := readDigest rCert.rest
  if rTyp.ok == 0 then none else
  let rSpec := readDigest rTyp.rest
  if rSpec.ok == 0 then none else
  let rBind := readDigest rSpec.rest
  if rBind.ok == 0 then none else
  match rBind.rest with
  | .cons _ _ => none
  | .nil =>
    some
      { vkDigest := digestBytesToAddress rVk.val
        entryIdx := u64BytesToUInt64 rEntry.val
        codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 rCodec.val)
        targetConst := digestBytesToAddress rTgt.val
        certConst := digestBytesToAddress rCert.val
        evalType := digestBytesToAddress rTyp.val
        spec := digestBytesToAddress rSpec.val
        binding := digestBytesToAddress rBind.val }

private theorem aggrParseEvalAssumption_reconstruct {bs : ByteList}
    (hok : (aggrParseEvalAssumption bs).ok = 1) :
    let p := aggrParseEvalAssumption bs
    ValidDigestBytes p.lhs ∧ ValidDigestBytes p.rhs ∧ ValidDigestBytes p.typ ∧
    match p.circuit with
    | .noCircuitRef =>
        bs = .cons 232 (.cons 14 (digestBytesOnto p.lhs (digestBytesOnto p.rhs
          (digestBytesOnto p.typ (.cons 0 .nil)))))
    | .someCircuitRef vk entry =>
        ValidDigestBytes vk ∧ ValidU64Bytes entry ∧
        bs = .cons 232 (.cons 14 (digestBytesOnto p.lhs (digestBytesOnto p.rhs
          (digestBytesOnto p.typ (.cons 1 (digestBytesOnto vk (u64BytesOnto entry .nil))))))) := by
  unfold aggrParseEvalAssumption at hok ⊢; dsimp only at hok ⊢
  set r0 := readU8 bs
  obtain ⟨h0, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h0
  have hr0 := readU8_sound bs ((readU8_ok_01 bs).resolve_left h0.1)
  set r1 := readU8 r0.rest
  obtain ⟨h1, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1
  have hr1 := readU8_sound r0.rest ((readU8_ok_01 r0.rest).resolve_left h1.1)
  set rLhs := readDigest r1.rest
  obtain ⟨hLhs, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  have hrLhs := readDigest_sound r1.rest ((readDigest_ok_zero_or_one r1.rest).resolve_left (by simpa [beq_iff_eq] using hLhs))
  set rRhs := readDigest rLhs.rest
  obtain ⟨hRhs, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  have hrRhs := readDigest_sound rLhs.rest ((readDigest_ok_zero_or_one rLhs.rest).resolve_left (by simpa [beq_iff_eq] using hRhs))
  set rTyp := readDigest rRhs.rest
  obtain ⟨hTyp, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  have hrTyp := readDigest_sound rRhs.rest ((readDigest_ok_zero_or_one rRhs.rest).resolve_left (by simpa [beq_iff_eq] using hTyp))
  set rCtag := readU8 rTyp.rest
  obtain ⟨hCt, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
  have hrCt := readU8_sound rTyp.rest ((readU8_ok_01 rTyp.rest).resolve_left (by simpa [beq_iff_eq] using hCt))
  have hb0 : (r0.ok == 0 || r0.val != 232) = false := by
    simp [beq_false_of_ne h0.1, h0.2]
  have hb1 : (r1.ok == 0 || r1.val != 14) = false := by
    simp [beq_false_of_ne h1.1, h1.2]
  simp only [hb0, hb1, hLhs, hRhs, hTyp, hCt, Bool.false_eq_true, ↓reduceIte]
  by_cases hc0 : rCtag.val = 0
  · simp only [hc0, beq_self_eq_true, ↓reduceIte] at hok ⊢
    cases hrest : rCtag.rest with
    | cons _ _ => rw [hrest] at hok; cases hok
    | nil =>
      refine ⟨hrLhs.1, hrRhs.1, hrTyp.1, ?_⟩
      change bs = .cons 232 (.cons 14 (digestBytesOnto rLhs.val (digestBytesOnto rRhs.val
        (digestBytesOnto rTyp.val (.cons 0 .nil)))))
      rw [hr0.2.1, h0.2, hr1.2.1, h1.2, hrLhs.2.1, hrRhs.2.1, hrTyp.2.1, hrCt.2.1, hc0, hrest]
  · simp only [beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hc1 : rCtag.val = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hok ⊢
      set rVk := readDigest rCtag.rest
      obtain ⟨hVk, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
      have hrVk := readDigest_sound rCtag.rest ((readDigest_ok_zero_or_one rCtag.rest).resolve_left (by simpa [beq_iff_eq] using hVk))
      set rEnt := readU64LE rVk.rest
      obtain ⟨hEnt, hok⟩ := ite_bad_ok (ok := ParseEvalAssumptionOut.ok) rfl hok
      have hrEnt := readU64LE_sound rVk.rest ((readU64LE_ok_zero_or_one rVk.rest).resolve_left (by simpa [beq_iff_eq] using hEnt))
      simp only [hVk, hEnt, Bool.false_eq_true, ↓reduceIte]
      cases hrest : rEnt.rest with
      | cons _ _ => rw [hrest] at hok; cases hok
      | nil =>
        refine ⟨hrLhs.1, hrRhs.1, hrTyp.1, hrVk.1, hrEnt.1, ?_⟩
        change bs = .cons 232 (.cons 14 (digestBytesOnto rLhs.val (digestBytesOnto rRhs.val
          (digestBytesOnto rTyp.val (.cons 1 (digestBytesOnto rVk.val (u64BytesOnto rEnt.val .nil)))))))
        rw [hr0.2.1, h0.2, hr1.2.1, h1.2, hrLhs.2.1, hrRhs.2.1, hrTyp.2.1, hrCt.2.1, hc1,
          hrVk.2.1, hrEnt.2.1, hrest]
    · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hok
      cases hok

private theorem evalAssumption_parse_inj {ba₁ ba₂ : ByteArray}
    (h1 : (aggrParseEvalAssumption (byteArrayToByteList ba₁)).ok = 1)
    (h2 : (aggrParseEvalAssumption (byteArrayToByteList ba₂)).ok = 1)
    (heq : evalAssumptionOfParsed (aggrParseEvalAssumption (byteArrayToByteList ba₁)) =
      evalAssumptionOfParsed (aggrParseEvalAssumption (byteArrayToByteList ba₂))) :
    ba₁ = ba₂ := by
  have hr1 := aggrParseEvalAssumption_reconstruct h1
  have hr2 := aggrParseEvalAssumption_reconstruct h2
  set p1 := aggrParseEvalAssumption (byteArrayToByteList ba₁)
  set p2 := aggrParseEvalAssumption (byteArrayToByteList ba₂)
  obtain ⟨hvL1, hvR1, hvT1, hrec1⟩ := hr1
  obtain ⟨hvL2, hvR2, hvT2, hrec2⟩ := hr2
  have hL : p1.lhs = p2.lhs :=
    digestBytesToAddress_inj hvL1 hvL2 (congrArg Ix.DynamicLink.EvalAssumption.lhs heq)
  have hR : p1.rhs = p2.rhs :=
    digestBytesToAddress_inj hvR1 hvR2 (congrArg Ix.DynamicLink.EvalAssumption.rhs heq)
  have hT : p1.typ = p2.typ :=
    digestBytesToAddress_inj hvT1 hvT2 (congrArg Ix.DynamicLink.EvalAssumption.typ heq)
  have hC := congrArg Ix.DynamicLink.EvalAssumption.circuit? heq
  dsimp only [evalAssumptionOfParsed] at hC
  have hbs : byteArrayToByteList ba₁ = byteArrayToByteList ba₂ := by
    cases hc1 : p1.circuit with
    | noCircuitRef =>
      cases hc2 : p2.circuit with
      | noCircuitRef =>
        rw [hc1] at hrec1; rw [hc2] at hrec2
        rw [hrec1, hrec2, hL, hR, hT]
      | someCircuitRef _ _ => rw [hc1, hc2] at hC; cases hC
    | someCircuitRef vk1 ent1 =>
      cases hc2 : p2.circuit with
      | noCircuitRef => rw [hc1, hc2] at hC; cases hC
      | someCircuitRef vk2 ent2 =>
        rw [hc1] at hrec1; rw [hc2] at hrec2; rw [hc1, hc2] at hC
        simp only [Option.some.injEq, Ix.DynamicLink.CircuitRef.mk.injEq] at hC
        obtain ⟨hvVk1, hvEnt1, hrec1⟩ := hrec1
        obtain ⟨hvVk2, hvEnt2, hrec2⟩ := hrec2
        have hVk : vk1 = vk2 := digestBytesToAddress_inj hvVk1 hvVk2 hC.1
        have hEnt : ent1 = ent2 := u64BytesToUInt64_inj hvEnt1 hvEnt2 hC.2
        rw [hrec1, hrec2, hL, hR, hT, hVk, hEnt]
  calc ba₁ = byteListToByteArray (byteArrayToByteList ba₁) :=
        (byteListToByteArray_byteArrayToByteList ba₁).symm
    _ = byteListToByteArray (byteArrayToByteList ba₂) := congrArg byteListToByteArray hbs
    _ = ba₂ := byteListToByteArray_byteArrayToByteList ba₂

private def normU64Bytes (u : U64Bytes) : U64Bytes :=
  { b0 := u.b0 % 256, b1 := u.b1 % 256, b2 := u.b2 % 256, b3 := u.b3 % 256
    b4 := u.b4 % 256, b5 := u.b5 % 256, b6 := u.b6 % 256, b7 := u.b7 % 256 }

private def normDigestBytes (d : DigestBytes) : DigestBytes :=
  { d0 := normU64Bytes d.d0, d1 := normU64Bytes d.d1
    d2 := normU64Bytes d.d2, d3 := normU64Bytes d.d3 }

private theorem validU64Bytes_norm (u : U64Bytes) : ValidU64Bytes (normU64Bytes u) :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem validDigestBytes_norm (d : DigestBytes) : ValidDigestBytes (normDigestBytes d) :=
  ⟨validU64Bytes_norm _, validU64Bytes_norm _, validU64Bytes_norm _, validU64Bytes_norm _⟩

private theorem normByteList_u64BytesOnto (u : U64Bytes) (rest : ByteList) :
    normByteList (u64BytesOnto u rest) = u64BytesOnto (normU64Bytes u) (normByteList rest) := rfl

private theorem normByteList_digestBytesOnto (d : DigestBytes) (rest : ByteList) :
    normByteList (digestBytesOnto d rest) =
      digestBytesOnto (normDigestBytes d) (normByteList rest) := rfl

private theorem readU8_cons_valid {b : Nat} (hb : b < 256) (rest : ByteList) :
    readU8 (.cons b rest) = { ok := 1, val := b, rest := rest } := by
  simp only [readU8, hb, ↓reduceIte]

private theorem readU64LE_u64BytesOnto_valid {u : U64Bytes} (hu : ValidU64Bytes u)
    (rest : ByteList) :
    readU64LE (u64BytesOnto u rest) = { ok := 1, val := u, rest := rest } := by
  rcases u with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp only [ValidU64Bytes] at hu
  rcases hu with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold readU64LE u64BytesOnto
  have hz : b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
      b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 = 0 := by omega
  simp only [hz, beq_self_eq_true, ↓reduceIte]

private theorem readDigest_digestBytesOnto_valid {d : DigestBytes} (hd : ValidDigestBytes d)
    (rest : ByteList) :
    readDigest (digestBytesOnto d rest) = { ok := 1, val := d, rest := rest } := by
  rcases d with ⟨d0, d1, d2, d3⟩
  rcases hd with ⟨h0, h1, h2, h3⟩
  unfold readDigest digestBytesOnto
  simp only [readU64LE_u64BytesOnto_valid h0, readU64LE_u64BytesOnto_valid h1,
    readU64LE_u64BytesOnto_valid h2, readU64LE_u64BytesOnto_valid h3]

private theorem u64BytesToUInt64_norm (u : U64Bytes) :
    u64BytesToUInt64 (normU64Bytes u) = u64BytesToUInt64 u := by
  unfold u64BytesToUInt64 u64BytesToNatNorm normU64Bytes
  simp only [Nat.mod_mod]

private theorem digestBytesToAddress_norm (d : DigestBytes) :
    digestBytesToAddress (normDigestBytes d) = digestBytesToAddress d := by
  apply digestBytesToAddress_eq_of_uInt8List_eq
  unfold digestBytesToUInt8List
  change byteListToUInt8List (normByteList (digestBytesOnto d .nil)) =
    byteListToUInt8List (digestBytesOnto d .nil)
  exact byteListToUInt8List_normByteList (digestBytesOnto d .nil)

theorem parseLinkedEntry_aggrLinkedEntryPreimage
    (vkDigest : DigestBytes) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : DigestBytes) :
    parseLinkedEntry (byteArrayToByteList
      (aggrLinkedEntryPreimage vkDigest entryIdx codec targetConst certConst evalType spec binding)) =
    some
      { vkDigest := digestBytesToAddress vkDigest
        entryIdx := u64BytesToUInt64 entryIdx
        codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 codec)
        targetConst := digestBytesToAddress targetConst
        certConst := digestBytesToAddress certConst
        evalType := digestBytesToAddress evalType
        spec := digestBytesToAddress spec
        binding := digestBytesToAddress binding } := by
  unfold aggrLinkedEntryPreimage aggrLinkedEntryBytes
  rw [byteArrayToByteList_byteListToByteArray_eq_norm]
  simp only [normByteList, normByteList_digestBytesOnto, normByteList_u64BytesOnto,
    show 232 % 256 = 232 from rfl, show 15 % 256 = 15 from rfl]
  unfold parseLinkedEntry
  simp only [readU8_cons_valid (by decide : 232 < 256),
    readU8_cons_valid (by decide : 15 < 256),
    readDigest_digestBytesOnto_valid (validDigestBytes_norm _),
    readU64LE_u64BytesOnto_valid (validU64Bytes_norm _),
    digestBytesToAddress_norm, u64BytesToUInt64_norm]
  rfl

/-- Witness-local canonical address-set decoder backed by `AggrLeafInOn tbl`. -/
def canonicalAddrSetOn (tbl : List ByteArray) (r : DigestBytes) (x : _root_.Address) : Prop :=
  AggrLeafInOn tbl (digestBytesToAddress r) x

/-- Witness-local canonical `EvalAssumption` leaf decoder indexed by 32-byte `Address`:
decodes `{ lhs, rhs, typ, circuit? }` directly from the matching `0xE8 0x0E` preimage in `tbl`. -/
def canonicalEvalLeafOfAddrOn (tbl : List ByteArray) (a : _root_.Address) :
    Ix.DynamicLink.EvalAssumption :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.blake3Pure ba = a) &&
    ((aggrParseEvalAssumption (byteArrayToByteList ba)).ok == 1)) with
  | some ba => evalAssumptionOfParsed (aggrParseEvalAssumption (byteArrayToByteList ba))
  | none => { lhs := a, rhs := a, typ := a, circuit? := none }

/-- Witness-local canonical `EvalAssumption` leaf decoder on `DigestBytes`. -/
def canonicalEvalLeafOfOn (tbl : List ByteArray) (d : DigestBytes) :
    Ix.DynamicLink.EvalAssumption :=
  canonicalEvalLeafOfAddrOn tbl (digestBytesToAddress d)

/-- Witness-local canonical `EvalAssumption` set decoder backed by `AggrLeafInOn tbl`. -/
def canonicalEvalSetOn (tbl : List ByteArray) (r : DigestBytes)
    (e : Ix.DynamicLink.EvalAssumption) : Prop :=
  ∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalEvalLeafOfAddrOn tbl x = e

/-- Witness-local canonical `LinkedCircuitEntry` leaf decoder indexed by 32-byte `Address`:
decodes all 8 fields `{ vkDigest, entryIdx, codec, targetConst, certConst, evalType, spec, binding }`
directly from the matching 210-byte `0xE8 0x0F` preimage in `tbl`. -/
def canonicalLinkedEntryOfAddrOn (tbl : List ByteArray) (a : _root_.Address) :
    Ix.DynamicLink.LinkedCircuitEntry :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.blake3Pure ba = a) &&
    (parseLinkedEntry (byteArrayToByteList ba)).isSome) with
  | some ba =>
      (parseLinkedEntry (byteArrayToByteList ba)).getD
        { vkDigest := a, entryIdx := 0, codec := .rawWords, targetConst := a
          certConst := a, evalType := a, spec := a, binding := a }
  | none =>
      { vkDigest := a, entryIdx := 0, codec := .rawWords, targetConst := a
        certConst := a, evalType := a, spec := a, binding := a }

/-- Witness-local canonical `LinkedCircuitEntry` leaf decoder on `DigestBytes`. -/
def canonicalLinkedEntryOfOn (tbl : List ByteArray) (d : DigestBytes) :
    Ix.DynamicLink.LinkedCircuitEntry :=
  canonicalLinkedEntryOfAddrOn tbl (digestBytesToAddress d)

/-- Witness-local canonical `LinkedCircuitEntry` set decoder backed by `AggrLeafInOn tbl`. -/
def canonicalLinkedSetOn (tbl : List ByteArray) (r : DigestBytes)
    (y : Ix.DynamicLink.LinkedCircuitEntry) : Prop :=
  ∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalLinkedEntryOfAddrOn tbl x = y

/-- Witness-local canonical catalog-member decoder indexed by 32-byte `Address`: recovers
`(binding, addrSet root, optAddrSet addrSet axioms)` directly from the matching `aggrParseCheckEnv`
preimage in `tbl`. -/
def canonicalCatalogMemberOfAddrOn (tbl : List ByteArray) (a : _root_.Address) :
    _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop) :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.blake3Pure ba = a) &&
    ((aggrParseCheckEnv (byteArrayToByteList ba)).ok == 1)) with
  | some ba =>
      let p := aggrParseCheckEnv (byteArrayToByteList ba)
      (digestBytesToAddress p.ctx.binding, canonicalAddrSetOn tbl p.root,
        optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms)
  | none => (a, fun _ => False, fun _ => False)

/-- Witness-local canonical catalog-member decoder on `DigestBytes`. -/
def canonicalCatalogMemberOfOn (tbl : List ByteArray) (d : DigestBytes) :
    _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop) :=
  canonicalCatalogMemberOfAddrOn tbl (digestBytesToAddress d)

/-- Witness-local canonical catalog-member set decoder backed by `AggrLeafInOn tbl`. -/
def canonicalCatalogSetOn (tbl : List ByteArray) (r : DigestBytes)
    (m : _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) : Prop :=
  ∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalCatalogMemberOfAddrOn tbl x = m

/-- Witness-local canonical Shape 18 target-set decoder (`tag = 228` singleton, otherwise
`canonicalAddrSetOn tbl`). -/
def canonicalEvalTargetSetOn (tbl : List ByteArray) (tag : Nat) (target : DigestBytes)
    (x : _root_.Address) : Prop :=
  if tag == 228 then x = digestBytesToAddress target else canonicalAddrSetOn tbl target x

/-- Lossless 256-bit range batch identifier (`digestBytesToNat256`, injective on valid digests). -/
def canonicalBatchIdOf (d : DigestBytes) : Nat :=
  digestBytesToNat256 d

/-- Faithful Shape 17 `DynamicLinkStatement` decoder preserving `vkDigest`, 64-bit `entryIdx`,
full `pubInputs` and `pubOutputs` `Array UInt64`, and `bridge?`. -/
def canonicalDynLinkOf (p : ParseDynamicLinkOut) : Ix.DynamicLink.DynamicLinkStatement :=
  { circuit :=
      { vkDigest := digestBytesToAddress p.vkDigest
        entryIdx := u64BytesToUInt64 p.entryIdx }
    pubInputs := u64ListToArray p.pubInputs
    pubOutputs := u64ListToArray p.pubOutputs
    bridge? := match p.bridge with
      | .noBridge => none
      | .someBridge spec bind tgt codec cert =>
          some
            { spec := digestBytesToAddress spec
              binding := digestBytesToAddress bind
              targetConst := digestBytesToAddress tgt
              codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 codec)
              certConst := digestBytesToAddress cert } }

/-- Canonical claim-bytes statement decoder across all 8 pairwise-compatible serialized claim
formats checked by `AggregatePure`, parameterized by the finite witness preimage table `tbl`. -/
def canonicalClaimStmtOn (tbl : List ByteArray) (bs : ByteList) :
    Option (_root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) :=
  if (aggrParseCheckEnv bs).ok == 1 then
    let p := aggrParseCheckEnv bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
      (canonicalAddrSetOn tbl p.root) (optAddrSet (canonicalAddrSetOn tbl) p.assumptions)
      (optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms) (fun _ => False) (fun _ => False))
  else if (aggrParseCheck bs).ok == 1 then
    let p := aggrParseCheck bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
      (fun x => x = digestBytesToAddress p.root) (optAddrSet (canonicalAddrSetOn tbl) p.assumptions)
      (optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms) (fun _ => False) (fun _ => False))
  else if (aggrParseRange bs).ok == 1 then
    let p := aggrParseRange bs
    some (.rangeStmt (canonicalBatchIdOf p.batchDigest) (glValBytes p.lo) (glValBytes p.hi)
      (extGlToK p.residual))
  else if (aggrParseBinding bs).ok == 1 then
    let p := aggrParseBinding bs
    some (.bindingStmt (digestBytesToAddress p.binding))
  else if (aggrParseCatalog bs).ok == 1 then
    let p := aggrParseCatalog bs
    some (.catalogStmt (canonicalCatalogSetOn tbl p.members))
  else if (aggrParseDynamicLink bs).ok == 1 then
    let p := aggrParseDynamicLink bs
    some (.dynamicLinkStmt (canonicalDynLinkOf p))
  else if (aggrParseEvalAssumed bs).ok == 1 then
    let p := aggrParseEvalAssumed bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
      (canonicalEvalTargetSetOn tbl p.tag p.target)
      (optAddrSet (canonicalAddrSetOn tbl) p.assumptions)
      (optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms)
      (canonicalEvalSetOn tbl p.evalRoot)
      (optLinkedSet (canonicalLinkedSetOn tbl) p.linked))
  else
    let t := (readU8 bs).val
    if (aggrParseEvalDischargeOut bs t 10).ok == 1 then
      let p := aggrParseEvalDischargeOut bs t 10
      some (.checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (canonicalEvalTargetSetOn tbl t p.target)
        (optAddrSet (canonicalAddrSetOn tbl) p.assumptions)
        (optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms)
        (optEvalSet (canonicalEvalSetOn tbl) p.evalOpt)
        (optLinkedSet (canonicalLinkedSetOn tbl) p.linkedOpt))
    else if (aggrParseEvalDischargeOut bs t 11).ok == 1 then
      let p := aggrParseEvalDischargeOut bs t 11
      some (.checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (canonicalEvalTargetSetOn tbl t p.target)
        (optAddrSet (canonicalAddrSetOn tbl) p.assumptions)
        (optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms)
        (optEvalSet (canonicalEvalSetOn tbl) p.evalOpt)
        (optLinkedSet (canonicalLinkedSetOn tbl) p.linkedOpt))
    else none

/-- Witness-local canonical claim-digest statement decoder: looks up the matching valid claim
preimage directly in the finite table `tbl`. -/
def canonicalStmtOfDigestOn (tbl : List ByteArray) (dig : Digest32Words) :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  match tbl.find? (fun ba =>
    (canonicalClaimStmtOn tbl (byteArrayToByteList ba)).isSome &&
    decide (packDigest (blake3HashBytes (byteArrayToByteList ba)) = dig)) with
  | some ba =>
      (canonicalClaimStmtOn tbl (byteArrayToByteList ba)).getD
        (.bindingStmt (digestBytesToAddress dummyDigestBytes))
  | none => .bindingStmt (digestBytesToAddress dummyDigestBytes)

/-- Explicit computable, lossless, witness-local `AggrTreeDecoders` backed by `tbl`. -/
def canonicalAggrDecodersOn (tbl : List ByteArray) : AggrTreeDecoders where
  stmtOfDigest := canonicalStmtOfDigestOn tbl
  addrSet := canonicalAddrSetOn tbl
  evalTargetSet := canonicalEvalTargetSetOn tbl
  evalSet := canonicalEvalSetOn tbl
  linkedSet := canonicalLinkedSetOn tbl
  catalogSet := canonicalCatalogSetOn tbl
  batchIdOf := canonicalBatchIdOf
  dynLinkOf := canonicalDynLinkOf
  evalLeafOf := canonicalEvalLeafOfOn tbl
  linkedEntryOf := canonicalLinkedEntryOfOn tbl
  catalogMemberOf := canonicalCatalogMemberOfOn tbl

/-- Under `Blake3BindingOn tbl`, `canonicalEvalLeafOfOn tbl d` recovers the exact parsed
`EvalAssumption` fields from any valid `0xE8 0x0E` preimage `ba ∈ tbl` hashing to `d`. -/
theorem canonicalEvalLeafOfOn_eq_parsed {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {ba : ByteArray} {d : DigestBytes}
    (hmem : ba ∈ tbl)
    (hhash : _root_.Address.blake3Pure ba = digestBytesToAddress d)
    (hok : (aggrParseEvalAssumption (byteArrayToByteList ba)).ok = 1) :
    canonicalEvalLeafOfOn tbl d =
      evalAssumptionOfParsed (aggrParseEvalAssumption (byteArrayToByteList ba)) := by
  unfold canonicalEvalLeafOfOn canonicalEvalLeafOfAddrOn
  let pred : ByteArray → Bool := fun x =>
    decide (_root_.Address.blake3Pure x = digestBytesToAddress d) &&
    ((aggrParseEvalAssumption (byteArrayToByteList x)).ok == 1)
  have hp : pred ba = true := by
    simp [pred, hhash, hok]
  obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
  change (match tbl.find? pred with
    | some x => evalAssumptionOfParsed (aggrParseEvalAssumption (byteArrayToByteList x))
    | none => _) = _
  rw [hfind]
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
  have hEq := hB.no_collision ba' hmem' ba hmem (hp'.1.trans hhash.symm)
  rw [hEq]

/-- Under `Blake3BindingOn tbl`, `canonicalLinkedEntryOfOn tbl (aggrLinkedEntryAddr ...)`
recovers the exact 8-field `LinkedCircuitEntry` matching `DynamicLinkStatement.linkedEntry?`. -/
theorem canonicalLinkedEntryOfOn_eq_parsed {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {vkDigest : DigestBytes} {entryIdx codec : U64Bytes}
    {targetConst certConst evalType spec binding : DigestBytes}
    (hmem : aggrLinkedEntryPreimage vkDigest entryIdx codec targetConst certConst
      evalType spec binding ∈ tbl) :
    canonicalLinkedEntryOfOn tbl
      (aggrLinkedEntryAddr vkDigest entryIdx codec targetConst certConst evalType spec binding) =
    { vkDigest := digestBytesToAddress vkDigest
      entryIdx := u64BytesToUInt64 entryIdx
      codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 codec)
      targetConst := digestBytesToAddress targetConst
      certConst := digestBytesToAddress certConst
      evalType := digestBytesToAddress evalType
      spec := digestBytesToAddress spec
      binding := digestBytesToAddress binding } := by
  unfold canonicalLinkedEntryOfOn canonicalLinkedEntryOfAddrOn
  set ba := aggrLinkedEntryPreimage vkDigest entryIdx codec targetConst certConst
    evalType spec binding with hbaDef
  set targetAddr := digestBytesToAddress (aggrLinkedEntryAddr vkDigest entryIdx codec targetConst
    certConst evalType spec binding)
  have hlen : byteListLen (aggrLinkedEntryBytes vkDigest entryIdx codec targetConst certConst
      evalType spec binding) ≤ 1024 * 2 ^ 64 := by
    unfold aggrLinkedEntryBytes
    have hu64 : ∀ u t, byteListLen (u64BytesOnto u t) = 8 + byteListLen t := fun u t => by
      rcases u with ⟨_,_,_,_,_,_,_,_⟩; simp [u64BytesOnto, byteListLen]; omega
    simp only [byteListLen, byteListLen_digestBytesOnto, hu64]
    omega
  have hhash : _root_.Address.blake3Pure ba = targetAddr := by
    exact address_blake3Pure_eq_bytesToAddr_any hlen
  have hparse : parseLinkedEntry (byteArrayToByteList ba) =
      some
        { vkDigest := digestBytesToAddress vkDigest
          entryIdx := u64BytesToUInt64 entryIdx
          codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 codec)
          targetConst := digestBytesToAddress targetConst
          certConst := digestBytesToAddress certConst
          evalType := digestBytesToAddress evalType
          spec := digestBytesToAddress spec
          binding := digestBytesToAddress binding } := by
    rw [hbaDef]
    exact parseLinkedEntry_aggrLinkedEntryPreimage vkDigest entryIdx codec targetConst
      certConst evalType spec binding
  let pred : ByteArray → Bool := fun x =>
    decide (_root_.Address.blake3Pure x = targetAddr) &&
    (parseLinkedEntry (byteArrayToByteList x)).isSome
  have hp : pred ba = true := by
    simp [pred, hhash, hparse]
  obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
  change (match tbl.find? pred with
    | some x => (parseLinkedEntry (byteArrayToByteList x)).getD _
    | none => _) = _
  rw [hfind]
  dsimp only
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp'
  have hEq := hB.no_collision ba' hmem' ba hmem (hp'.1.trans hhash.symm)
  rw [hEq, hparse]
  rfl

private theorem canonicalClaimStmtOn_valid_len {tbl : List ByteArray} {bs : ByteList}
    (h : (canonicalClaimStmtOn tbl bs).isSome = true) :
    ValidBytes bs ∧ byteListLen bs ≤ 1024 * 2 ^ 64 := by
  unfold canonicalClaimStmtOn at h
  split at h
  · rename_i h1
    obtain ⟨hv, hl, _⟩ := aggrParseCheckEnv_valid_len (by simpa [beq_iff_eq] using h1)
    exact ⟨hv, by omega⟩
  · split at h
    · rename_i h2
      obtain ⟨hv, hl, _⟩ := aggrParseCheck_valid_len (by simpa [beq_iff_eq] using h2)
      exact ⟨hv, by omega⟩
    · split at h
      · rename_i h3
        obtain ⟨hv, hl, _⟩ := aggrParseRange_valid_len (by simpa [beq_iff_eq] using h3)
        exact ⟨hv, by omega⟩
      · split at h
        · rename_i h4
          obtain ⟨hv, hl, _⟩ := aggrParseBinding_valid_len (by simpa [beq_iff_eq] using h4)
          exact ⟨hv, by omega⟩
        · split at h
          · rename_i h5
            obtain ⟨hv, hl, _⟩ := aggrParseCatalog_valid_len (by simpa [beq_iff_eq] using h5)
            exact ⟨hv, by omega⟩
          · split at h
            · rename_i h6
              obtain ⟨hv, hl, _⟩ := aggrParseDynamicLink_valid_len (by simpa [beq_iff_eq] using h6)
              exact ⟨hv, hl⟩
            · split at h
              · rename_i h7
                obtain ⟨hv, hl, _⟩ := aggrParseEvalAssumed_valid_len (by simpa [beq_iff_eq] using h7)
                exact ⟨hv, by omega⟩
              · dsimp only at h
                split at h
                · rename_i h8
                  obtain ⟨hv, _, hl, _⟩ := aggrParseEvalDischargeOut_valid_len (by simpa [beq_iff_eq] using h8)
                  exact ⟨hv, by omega⟩
                · split at h
                  · rename_i h9
                    obtain ⟨hv, _, hl, _⟩ := aggrParseEvalDischargeOut_valid_len (by simpa [beq_iff_eq] using h9)
                    exact ⟨hv, by omega⟩
                  · cases h

private theorem canonicalStmtOfDigestOn_eq_of_valid {tbl : List ByteArray}
    (hB : Blake3BindingOn tbl) {bs : ByteList}
    (hv : ValidBytes bs) (hlen : byteListLen bs ≤ 1024 * 2 ^ 64)
    (hmem : byteListToByteArray bs ∈ tbl)
    {stmt} (hs : canonicalClaimStmtOn tbl bs = some stmt) :
    canonicalStmtOfDigestOn tbl (packDigest (blake3HashBytes bs)) = stmt := by
  unfold canonicalStmtOfDigestOn
  let dig := packDigest (blake3HashBytes bs)
  let pred : ByteArray → Bool := fun x =>
    (canonicalClaimStmtOn tbl (byteArrayToByteList x)).isSome &&
    decide (packDigest (blake3HashBytes (byteArrayToByteList x)) = dig)
  have hp : pred (byteListToByteArray bs) = true := by
    dsimp only [pred]
    rw [byteArrayToByteList_byteListToByteArray_of_valid hv, hs]
    simp [dig]
  obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
  change (match tbl.find? pred with
    | some x => (canonicalClaimStmtOn tbl (byteArrayToByteList x)).getD _
    | none => _) = _
  rw [hfind]
  dsimp only
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp'
  obtain ⟨hv', hlen'⟩ := canonicalClaimStmtOn_valid_len hp'.1
  have hm' : byteListToByteArray (byteArrayToByteList ba') ∈ tbl := by
    rw [byteListToByteArray_byteArrayToByteList]; exact hmem'
  have hEq := byteList_eq_of_packDigest_blake3_eq_on hB hv' hlen' hm' hv hlen hmem hp'.2
  rw [hEq, hs]
  rfl

/-- **Witness-Local Constructive Inhabitation of `AggrTreeCommitments` (`canonicalAggrDecodersOn_commitments`):**
Under finite-domain `Blake3BindingOn tbl` (with ZERO global BLAKE3 injectivity),
`canonicalAggrDecodersOn tbl` satisfies all 9 fields of `AggrTreeCommitments tbl` simultaneously. -/
theorem canonicalAggrDecodersOn_commitments {tbl : List ByteArray} (hB : Blake3BindingOn tbl) :
    AggrTreeCommitments tbl (canonicalAggrDecodersOn tbl) where
  addrSet_canonical := by
    intro r bs hok hpre x
    obtain ⟨hne, _, _, hroot⟩ := aggrCheckCanonicalTree_sound r bs hok
    set leaves := (aggrCheckCanonicalTree r bs).val
    change AggrLeafInOn tbl (digestBytesToAddress r) x ↔
      ∃ d, digestBytesListMem d leaves ∧ digestBytesToAddress d = x
    have hr : digestBytesToAddress r = digestBytesToAddress (aggrCanonicalRoot leaves) :=
      congrArg digestBytesToAddress hroot.symm
    rw [hr]
    exact aggrLeafInOn_canonicalRoot_iff hB hne hpre x
  addrSet_nodeHash := by
    intro l r x hmem
    exact aggrLeafInOn_node_iff hB l r hmem x
  addrSet_merklePath := by
    intro r d hleaf hp
    exact aggrLeafInOn_of_merklePath hp (.leaf d hleaf rfl)
  evalSet_canonical := by
    intro r bs hok hpre e
    obtain ⟨hne, _, _, hroot⟩ := aggrCheckCanonicalTree_sound r bs hok
    set leaves := (aggrCheckCanonicalTree r bs).val
    change (∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalEvalLeafOfAddrOn tbl x = e) ↔
      ∃ d, digestBytesListMem d leaves ∧ canonicalEvalLeafOfOn tbl d = e
    have hr : digestBytesToAddress r = digestBytesToAddress (aggrCanonicalRoot leaves) :=
      congrArg digestBytesToAddress hroot.symm
    rw [hr]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (aggrLeafInOn_canonicalRoot_iff hB hne hpre x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨digestBytesToAddress d,
        (aggrLeafInOn_canonicalRoot_iff hB hne hpre _).mpr ⟨d, hd, rfl⟩, rfl⟩
  evalLeafOf_inj := by
    intro d₁ d₂ h1 h2 ⟨ba₁, hm₁, hh₁, hok₁⟩ ⟨ba₂, hm₂, hh₂, hok₂⟩ heq
    have hEq1 := canonicalEvalLeafOfOn_eq_parsed hB hm₁ hh₁ hok₁
    have hEq2 := canonicalEvalLeafOfOn_eq_parsed hB hm₂ hh₂ hok₂
    change canonicalEvalLeafOfOn tbl d₁ = canonicalEvalLeafOfOn tbl d₂ at heq
    rw [hEq1, hEq2] at heq
    have hba := evalAssumption_parse_inj hok₁ hok₂ heq
    have haddr : digestBytesToAddress d₁ = digestBytesToAddress d₂ := by
      rw [← hh₁, ← hh₂, hba]
    exact digestBytesToAddress_inj h1 h2 haddr
  linkedSet_leaf := by
    intro e y hleaf
    change (∃ x, AggrLeafInOn tbl (digestBytesToAddress (aggrLeafHash e)) x ∧
      canonicalLinkedEntryOfAddrOn tbl x = y) ↔ y = canonicalLinkedEntryOfOn tbl e
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxEq := (aggrLeafInOn_leaf_iff hB e hleaf x).mp hx
      rw [hxEq]; rfl
    · rintro rfl
      exact ⟨digestBytesToAddress e, .leaf e hleaf rfl, rfl⟩
  linkedSet_canonical := by
    intro r bs hok hpre y
    obtain ⟨hne, _, _, hroot⟩ := aggrCheckCanonicalTree_sound r bs hok
    set leaves := (aggrCheckCanonicalTree r bs).val
    change (∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalLinkedEntryOfAddrOn tbl x = y) ↔
      ∃ d, digestBytesListMem d leaves ∧ canonicalLinkedEntryOfOn tbl d = y
    have hr : digestBytesToAddress r = digestBytesToAddress (aggrCanonicalRoot leaves) :=
      congrArg digestBytesToAddress hroot.symm
    rw [hr]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (aggrLeafInOn_canonicalRoot_iff hB hne hpre x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨digestBytesToAddress d,
        (aggrLeafInOn_canonicalRoot_iff hB hne hpre _).mpr ⟨d, hd, rfl⟩, rfl⟩
  catalogSet_canonical := by
    intro r bs hok hpre m
    obtain ⟨hne, _, _, hroot⟩ := aggrCheckCanonicalTree_sound r bs hok
    set leaves := (aggrCheckCanonicalTree r bs).val
    change (∃ x, AggrLeafInOn tbl (digestBytesToAddress r) x ∧ canonicalCatalogMemberOfAddrOn tbl x = m) ↔
      ∃ d, digestBytesListMem d leaves ∧ canonicalCatalogMemberOfOn tbl d = m
    have hr : digestBytesToAddress r = digestBytesToAddress (aggrCanonicalRoot leaves) :=
      congrArg digestBytesToAddress hroot.symm
    rw [hr]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (aggrLeafInOn_canonicalRoot_iff hB hne hpre x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨digestBytesToAddress d,
        (aggrLeafInOn_canonicalRoot_iff hB hne hpre _).mpr ⟨d, hd, rfl⟩, rfl⟩
  catalogMemberOf_checkEnv := by
    intro bs hok hmem
    change canonicalCatalogMemberOfAddrOn tbl (digestBytesToAddress (bytesToAddr bs)) = _
    unfold canonicalCatalogMemberOfAddrOn
    obtain ⟨hv, hlen, _⟩ := aggrParseCheckEnv_valid_len hok
    set targetAddr := digestBytesToAddress (bytesToAddr bs)
    have hhash : _root_.Address.blake3Pure (byteListToByteArray bs) = targetAddr :=
      address_blake3Pure_eq_bytesToAddr_any (by omega)
    let pred : ByteArray → Bool := fun x =>
      decide (_root_.Address.blake3Pure x = targetAddr) &&
      ((aggrParseCheckEnv (byteArrayToByteList x)).ok == 1)
    have hp : pred (byteListToByteArray bs) = true := by
      dsimp only [pred]
      rw [byteArrayToByteList_byteListToByteArray_of_valid hv]
      simp [hhash, hok]
    obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
    change (match tbl.find? pred with
      | some x =>
          let p := aggrParseCheckEnv (byteArrayToByteList x)
          (digestBytesToAddress p.ctx.binding, canonicalAddrSetOn tbl p.root,
            optAddrSet (canonicalAddrSetOn tbl) p.ctx.axioms)
      | none => _) = _
    rw [hfind]
    dsimp only
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
    have hEq := hB.no_collision ba' hmem' (byteListToByteArray bs) hmem (hp'.1.trans hhash.symm)
    rw [hEq, byteArrayToByteList_byteListToByteArray_of_valid hv]
    rfl

private theorem evalAssumed_agrees_dischargeOut {bs : ByteList} {t c0 : Nat}
    (hEA : (aggrParseEvalAssumed bs).ok = 1)
    (hED : (aggrParseEvalDischargeOut bs t c0).ok = 1) :
    let pA := aggrParseEvalAssumed bs
    let pD := aggrParseEvalDischargeOut bs t c0
    pA.tag = t ∧ pA.ctx = pD.ctx ∧ pA.target = pD.target ∧
    pA.assumptions = pD.assumptions ∧
    pD.evalOpt = .some pA.evalRoot ∧ pD.linkedOpt = pA.linked := by
  unfold aggrParseEvalAssumed at hEA ⊢
  unfold aggrParseEvalDischargeOut at hED ⊢
  dsimp only at hEA hED ⊢
  obtain ⟨hc0, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rTag := readU8 bs
  obtain ⟨h1a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨h1d, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h1d
  set rFmt := readU8 rTag.rest
  obtain ⟨h2a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rVal := readU8 rFmt.rest
  obtain ⟨h3a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rSpec := readDigest rVal.rest
  obtain ⟨h4a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rBind := readDigest rSpec.rest
  obtain ⟨h5a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rAx := readOptAddr rBind.rest
  obtain ⟨h6a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rTgt := readDigest rAx.rest
  obtain ⟨h7a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  set rAsm := readOptAddr rTgt.rest
  obtain ⟨h8a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
  obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
  simp only [hc0, h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, Bool.false_eq_true, ↓reduceIte]
  simp only [beq_false_of_ne h1d.1, h1d.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  let ba := if c0 == 10 || c0 == 12 || c0 == 16 then 0 else 1
  by_cases hvUnl : rVal.val = 10 ∨ rVal.val = 11 ∨ rVal.val = 16 ∨ rVal.val = 17
  · have hbA : (rVal.val == 10 || rVal.val == 11 || rVal.val == 16 || rVal.val == 17) = true := by
      rcases hvUnl with h | h | h | h <;> simp [h]
    simp only [hbA, ↓reduceIte] at hEA ⊢
    set rEval := readDigest rAsm.rest
    obtain ⟨h9a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
    simp only [h9a, Bool.false_eq_true, ↓reduceIte]
    cases hrestA : rEval.rest with
    | cons _ _ => rw [hrestA] at hEA; cases hEA
    | nil =>
      have hneLnk : (rVal.val == 12 + ba) = false := by
        simp only [ba, beq_eq_false_iff_ne]
        split <;> rcases hvUnl with h | h | h | h <;> omega
      simp only [ba, hneLnk, Bool.false_eq_true, ↓reduceIte] at hED ⊢
      obtain ⟨hNotL, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
      simp only [hNotL, Bool.false_eq_true, ↓reduceIte]
      by_cases hm2p : rVal.val = 16 + ba
      · simp only [ba, hm2p, beq_self_eq_true, ↓reduceIte, h9a, Bool.false_eq_true] at hED ⊢
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      · simp only [ba, beq_false_of_ne hm2p, Bool.false_eq_true, ↓reduceIte] at hED
        have hneF : (rVal.val == 14 + ba) = false := by
          simp only [ba, beq_eq_false_iff_ne]
          split <;> rcases hvUnl with h | h | h | h <;> omega
        simp only [ba, hneF, Bool.false_eq_true, ↓reduceIte] at hED
        cases hED
  · have hbAf : (rVal.val == 10 || rVal.val == 11 || rVal.val == 16 || rVal.val == 17) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨fun h => hvUnl (Or.inl h), fun h => hvUnl (Or.inr (Or.inl h))⟩,
        fun h => hvUnl (Or.inr (Or.inr (Or.inl h)))⟩,
        fun h => hvUnl (Or.inr (Or.inr (Or.inr h)))⟩
    simp only [hbAf, Bool.false_eq_true, ↓reduceIte] at hEA ⊢
    by_cases hv1213 : rVal.val = 12 ∨ rVal.val = 13
    · have hbB : (rVal.val == 12 || rVal.val == 13) = true := by rcases hv1213 with h | h <;> simp [h]
      simp only [hbB, ↓reduceIte] at hEA ⊢
      set rEvalOpt := readOptAddr rAsm.rest
      obtain ⟨h9a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
      simp only [h9a, Bool.false_eq_true, ↓reduceIte]
      cases hev : rEvalOpt.val with
      | none => rw [hev] at hEA; cases hEA
      | some evalRoot =>
        rw [hev] at hEA; dsimp only at hEA
        set rLnk := readDigest rEvalOpt.rest
        obtain ⟨h10a, hEA⟩ := ite_bad_ok (ok := ParseEvalAssumedOut.ok) rfl hEA
        cases hrestA : rLnk.rest with
        | cons _ _ => rw [hrestA] at hEA; cases hEA
        | nil =>
          by_cases hlnk : rVal.val = 12 + ba
          · simp only [ba, hlnk, beq_self_eq_true, ↓reduceIte] at hED ⊢
            obtain ⟨hNotP, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
            simp only [hNotP, h9a, h10a, Bool.false_eq_true, ↓reduceIte] at hED ⊢
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
          · simp only [ba, beq_false_of_ne hlnk, Bool.false_eq_true, ↓reduceIte] at hED
            obtain ⟨_, hED⟩ := ite_bad_ok (ok := ParseEvalDischargeOut.ok) rfl hED
            have hneP : (rVal.val == 16 + ba) = false := by
              simp only [ba, beq_eq_false_iff_ne]
              split <;> rcases hv1213 with h | h <;> omega
            have hneF : (rVal.val == 14 + ba) = false := by
              simp only [ba, beq_eq_false_iff_ne]
              split <;> rcases hv1213 with h | h <;> omega
            simp only [ba, hneP, hneF, Bool.false_eq_true, ↓reduceIte] at hED
            cases hED
    · have hbBf : (rVal.val == 12 || rVal.val == 13) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => hv1213 (Or.inl h), fun h => hv1213 (Or.inr h)⟩
      simp only [hbBf, Bool.false_eq_true, ↓reduceIte] at hEA
      cases hEA

/-- **Witness-Local Constructive Inhabitation of `AggrTreeWireStmts` (`canonicalAggrDecodersOn_wireStmts`):**
Under finite-domain `Blake3BindingOn tbl`, `canonicalAggrDecodersOn tbl` satisfies all 8
wire-format agreement fields of `AggrTreeWireStmts tbl`. -/
theorem canonicalAggrDecodersOn_wireStmts {tbl : List ByteArray} (hB : Blake3BindingOn tbl) :
    AggrTreeWireStmts tbl (canonicalAggrDecodersOn tbl) where
  stmt_checkEnv := by
    intro bs hok hmem
    obtain ⟨hv, hlen, _⟩ := aggrParseCheckEnv_valid_len hok
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
  stmt_check := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag, _⟩ := aggrParseCheck_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h229, _⟩ := aggrParseCheckEnv_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_range := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag⟩ := aggrParseRange_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h229, _⟩ := aggrParseCheckEnv_valid_len h; omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h228, _⟩ := aggrParseCheck_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, Bool.false_eq_true, ↓reduceIte,
      hok, beq_self_eq_true]; rfl
  stmt_binding := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag, _⟩ := aggrParseBinding_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h229, _⟩ := aggrParseCheckEnv_valid_len h; omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h228, _⟩ := aggrParseCheck_valid_len h; omega
    have hnoR : (aggrParseRange bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h82⟩ := aggrParseRange_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]
  stmt_catalog := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag, hb1⟩ := aggrParseCatalog_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h229, _⟩ := aggrParseCheckEnv_valid_len h; omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h228, _⟩ := aggrParseCheck_valid_len h; omega
    have hnoR : (aggrParseRange bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h82⟩ := aggrParseRange_valid_len h; omega
    have hnoB : (aggrParseBinding bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, h2⟩ := aggrParseBinding_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_dynamicLink := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag, hb1⟩ := aggrParseDynamicLink_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h229, _⟩ := aggrParseCheckEnv_valid_len h; omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h228, _⟩ := aggrParseCheck_valid_len h; omega
    have hnoR : (aggrParseRange bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h82⟩ := aggrParseRange_valid_len h; omega
    have hnoB : (aggrParseBinding bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, h2⟩ := aggrParseBinding_valid_len h; omega
    have hnoCat : (aggrParseCatalog bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, h0⟩ := aggrParseCatalog_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv hlen hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, Bool.false_eq_true, ↓reduceIte,
      hok, beq_self_eq_true]; rfl
  stmt_evalAssumed := by
    intro bs hok hmem
    obtain ⟨hv, hlen, htag, _, hval⟩ := aggrParseEvalAssumed_valid_len hok
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, _, h345⟩ := aggrParseCheckEnv_valid_len h
      rcases hval with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h345 with h2 | h2 | h2 <;> omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, _, h34⟩ := aggrParseCheck_valid_len h
      rcases hval with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h34 with h2 | h2 <;> omega
    have hnoR : (aggrParseRange bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h82⟩ := aggrParseRange_valid_len h
      rcases htag with h1 | h1 <;> omega
    have hnoB : (aggrParseBinding bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h232, _⟩ := aggrParseBinding_valid_len h
      rcases htag with h1 | h1 <;> omega
    have hnoCat : (aggrParseCatalog bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h232, _⟩ := aggrParseCatalog_valid_len h
      rcases htag with h1 | h1 <;> omega
    have hnoDL : (aggrParseDynamicLink bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, h232, _⟩ := aggrParseDynamicLink_valid_len h
      rcases htag with h1 | h1 <;> omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, beq_false_of_ne hnoDL,
      Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_evalDischargeOut := by
    intro bs t c0 hok hmem
    obtain ⟨hv, hlenLo, hlenHi, hc0, htag, hfmt, hparEven, hparOdd⟩ :=
      aggrParseEvalDischargeOut_valid_len hok
    have hvalGe10 : (readU8 (readU8 (readU8 bs).rest).rest).val ≥ 10 := by
      rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hparEven (Or.inl rfl)).1 with h | h | h <;> omega
      · rcases (hparOdd (Or.inl rfl)).1 with h | h | h <;> omega
      · rcases (hparEven (Or.inr (Or.inl rfl))).1 with h | h | h <;> omega
      · rcases (hparOdd (Or.inr (Or.inl rfl))).1 with h | h | h <;> omega
      · rcases (hparEven (Or.inr (Or.inr rfl))).1 with h | h | h <;> omega
      · rcases (hparOdd (Or.inr (Or.inr rfl))).1 with h | h | h <;> omega
    have hnoCE : (aggrParseCheckEnv bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, _, h345⟩ := aggrParseCheckEnv_valid_len h
      rcases h345 with h2 | h2 | h2 <;> omega
    have hnoC : (aggrParseCheck bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, _, h34⟩ := aggrParseCheck_valid_len h
      rcases h34 with h2 | h2 <;> omega
    have hnoR : (aggrParseRange bs).ok ≠ 1 := fun h => by
      obtain ⟨_, h73, _⟩ := aggrParseRange_valid_len h; omega
    have hnoB : (aggrParseBinding bs).ok ≠ 1 := fun h => by
      obtain ⟨_, h68, _⟩ := aggrParseBinding_valid_len h; omega
    have hnoCat : (aggrParseCatalog bs).ok ≠ 1 := fun h => by
      obtain ⟨_, h36, _⟩ := aggrParseCatalog_valid_len h; omega
    have hnoDL : (aggrParseDynamicLink bs).ok ≠ 1 := fun h => by
      obtain ⟨_, _, _, h13⟩ := aggrParseDynamicLink_valid_len h; omega
    refine canonicalStmtOfDigestOn_eq_of_valid hB hv (by omega) hmem ?_
    unfold canonicalClaimStmtOn
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, beq_false_of_ne hnoDL,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hEA : (aggrParseEvalAssumed bs).ok = 1
    · simp only [hEA, beq_self_eq_true, ↓reduceIte]
      obtain ⟨ht, hctx, htgt, hasm, hev, hlnk⟩ := evalAssumed_agrees_dischargeOut hEA hok
      rw [ht, hctx, htgt, hasm, hev, hlnk]
      rfl
    · simp only [beq_false_of_ne hEA, Bool.false_eq_true, ↓reduceIte, htag]
      rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · obtain ⟨hoddVal, _⟩ := hparOdd (Or.inl rfl)
        have hno10 : (aggrParseEvalDischargeOut bs t 10).ok ≠ 1 := fun h10 => by
          obtain ⟨_, _, _, _, _, _, hev10, _⟩ := aggrParseEvalDischargeOut_valid_len h10
          rcases (hev10 (Or.inl rfl)).1 with h1 | h1 | h1 <;> rcases hoddVal with h2 | h2 | h2 <;> omega
        simp only [beq_false_of_ne hno10, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
      · obtain ⟨_, h10Eq⟩ := hparEven (Or.inr (Or.inl rfl))
        rw [h10Eq]
        simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · obtain ⟨hoddVal, h11Eq⟩ := hparOdd (Or.inr (Or.inl rfl))
        have hno10 : (aggrParseEvalDischargeOut bs t 10).ok ≠ 1 := fun h10 => by
          obtain ⟨_, _, _, _, _, _, hev10, _⟩ := aggrParseEvalDischargeOut_valid_len h10
          rcases (hev10 (Or.inl rfl)).1 with h1 | h1 | h1 <;> rcases hoddVal with h2 | h2 | h2 <;> omega
        rw [h11Eq]
        simp only [beq_false_of_ne hno10, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
      · obtain ⟨_, h10Eq⟩ := hparEven (Or.inr (Or.inr rfl))
        rw [h10Eq]
        simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · obtain ⟨hoddVal, h11Eq⟩ := hparOdd (Or.inr (Or.inr rfl))
        have hno10 : (aggrParseEvalDischargeOut bs t 10).ok ≠ 1 := fun h10 => by
          obtain ⟨_, _, _, _, _, _, hev10, _⟩ := aggrParseEvalDischargeOut_valid_len h10
          rcases (hev10 (Or.inl rfl)).1 with h1 | h1 | h1 <;> rcases hoddVal with h2 | h2 | h2 <;> omega
        rw [h11Eq]
        simp only [beq_false_of_ne hno10, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl

/-- **Constructive `AggrTreeBuildCtx` Builder (`AggrTreeBuildCtx.ofCanonical`):**
Eliminates `AggrTreeCommitments tbl` and `AggrTreeWireStmts tbl` as free hypotheses by
constructing both from witness-local `Blake3BindingOn tbl`, leaving only the leaf-level semantic
properties `AggrTreeLeafProps`. -/
def AggrTreeBuildCtx.ofCanonical
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest : Digest32Words} {tbl : List ByteArray}
    {leafScope : ChildProofWitness → Prop}
    (hB : Blake3BindingOn tbl)
    (props : AggrTreeLeafProps sem batchClaim allowedDigest tbl (canonicalAggrDecodersOn tbl) leafScope) :
    AggrTreeBuildCtx sem batchClaim allowedDigest tbl leafScope where
  dec := canonicalAggrDecodersOn tbl
  com := canonicalAggrDecodersOn_commitments hB
  stmts := canonicalAggrDecodersOn_wireStmts hB
  props := props

/-- Table-scoped 2-leaf Merkle membership theorem for `canonicalAggrDecodersOn tbl`:
whenever `tbl` satisfies `Blake3BindingOn tbl` and contains the 3 preimages of the 2-leaf tree
`(a, b)`, `addrSet` holds for precisely `digestBytesToAddress a` and `digestBytesToAddress b`. -/
theorem canonicalAggrDecodersOn_twoLeaf_iff {tbl : List ByteArray} (hB : Blake3BindingOn tbl)
    {a b : DigestBytes}
    (ha : aggrLeafPreimage a ∈ tbl)
    (hb : aggrLeafPreimage b ∈ tbl)
    (hab : aggrNodePreimage (aggrLeafHash a) (aggrLeafHash b) ∈ tbl)
    (x : _root_.Address) :
    (canonicalAggrDecodersOn tbl).addrSet (aggrNodeHash (aggrLeafHash a) (aggrLeafHash b)) x ↔
      x = digestBytesToAddress a ∨ x = digestBytesToAddress b := by
  have hcom := canonicalAggrDecodersOn_commitments hB
  rw [hcom.addrSet_nodeHash hab]
  exact or_congr (aggrLeafInOn_leaf_iff hB a ha x) (aggrLeafInOn_leaf_iff hB b hb x)

/-! ### Step-to-Tree Bridge for Unified Compiled PCD + 19-Shape Tree Composition -/

/-- Recursive subtree acceptance predicate for an `AggrTreeWitness` whose root step `t.rootStep`
has already been proven accepted (e.g., extracted from a compiled aggregator STARK batch):
requires `stepHasRecChild0`/`stepHasRecChild1` to match `t`'s branching constructor and every
recursive subtree to satisfy `AggregateRootAccepted` at `allowedDigest`. -/
def SubtreesAccepted (allowedDigest : Digest32Words) : AggrTreeWitness → Prop
  | .step0 s =>
      stepHasRecChild0 s = 0 ∧ stepHasRecChild1 s = 0
  | .step1 s sub =>
      (stepHasRecChild0 s = 1 ∧ stepHasRecChild1 s = 0 ∧
        AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child0.claimsBytes) sub) ∨
      (stepHasRecChild0 s = 0 ∧ stepHasRecChild1 s = 1 ∧
        AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child1.claimsBytes) sub)
  | .step2 s sub0 sub1 =>
      stepHasRecChild0 s = 1 ∧ stepHasRecChild1 s = 1 ∧
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child0.claimsBytes) sub0 ∧
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child1.claimsBytes) sub1

/-- Combines an extracted root `AggregateStepAccepted` witness with `SubtreesAccepted` into full
`AggregateRootAccepted`. -/
theorem aggregateRootAccepted_of_stepAndSubtrees {allowedDigest outClaimDigest : Digest32Words}
    {t : AggrTreeWitness}
    (hstep : AggregateStepAccepted allowedDigest outClaimDigest t.rootStep)
    (hsub : SubtreesAccepted allowedDigest t) :
    AggregateRootAccepted allowedDigest outClaimDigest t := by
  cases t with
  | step0 s => exact .step0 hsub.1 hsub.2 hstep
  | step1 s sub =>
    rcases hsub with ⟨h0, h1, hsub⟩ | ⟨h0, h1, hsub⟩
    · exact .step1Left h0 h1 hstep hsub
    · exact .step1Right h0 h1 hstep hsub
  | step2 s sub0 sub1 =>
    exact .step2 hsub.1 hsub.2.1 hstep hsub.2.2.1 hsub.2.2.2

/-- Scoped bridge from an extracted compiled-aggregator root step `AggregateStepAccepted` plus
its recursive subtree completions (`SubtreesAccepted`), witness-local coverage `AggrTreeCovered tbl t`,
and pinned admissibility directly to `PinnedAcceptedAggrTree`, `Aggr.AggrDerivation19`, and
`Aggr.AggrNodeHolds`, parameterized by `leafScope` via `hscope : ∀ w, TreeUsesChild t w → leafScope w`. -/
theorem acceptedAggrTree_of_stepAndSubtrees_on
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    {leafScope : ChildProofWitness → Prop}
    (hstep : AggregateStepAccepted allowedDigest outClaimDigest t.rootStep)
    (hsub : SubtreesAccepted allowedDigest t)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl leafScope)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t)
    (hscope : ∀ w, TreeUsesChild t w → leafScope w) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PinnedAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) := by
  have hacc := aggregateRootAccepted_of_stepAndSubtrees hstep hsub
  let hpure := buildPureAcceptedAggrTree_on ctx hacc hcov hscope
  let hpinned := hpure.toPinnedAcceptedAggrTree fun w hw =>
    hadm w (buildPureAcceptedAggrTree_childWitnesses_on ctx hacc hcov hscope w hw)
  have hderiv := hpinned.toDerivation19
  exact ⟨hacc, ⟨hpinned⟩, hderiv, _root_.Aggr.aggrDerivation19_invariant hderiv⟩

theorem acceptedAggrTree_of_stepAndSubtrees
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    (hstep : AggregateStepAccepted allowedDigest outClaimDigest t.rootStep)
    (hsub : SubtreesAccepted allowedDigest t)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PinnedAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) :=
  acceptedAggrTree_of_stepAndSubtrees_on hstep hsub ctx hcov hadm (fun _ _ => trivial)

/-- Scoped variant of `acceptedAggrTree_of_canonical_or_collision` parameterized by `leafScope`,
discharged via `hscope : ∀ w, TreeUsesChild t w → leafScope w`. -/
theorem acceptedAggrTree_of_canonical_or_collision_on
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    {leafScope : ChildProofWitness → Prop}
    (hstep : AggregateStepAccepted allowedDigest outClaimDigest t.rootStep)
    (hsub : SubtreesAccepted allowedDigest t)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t)
    (hscope : ∀ w, TreeUsesChild t w → leafScope w)
    (hLeaf : Blake3BindingOn tbl →
      AggrTreeLeafProps sem batchClaim allowedDigest tbl (canonicalAggrDecodersOn tbl) leafScope) :
    Blake3CollisionWitness tbl ∨
    (AggregateRootAccepted allowedDigest outClaimDigest t ∧
     Nonempty (PinnedAcceptedAggrTree sem batchClaim
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest)) ∧
     _root_.Aggr.AggrDerivation19 sem batchClaim
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest) ∧
     _root_.Aggr.AggrNodeHolds sem
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest)) := by
  rcases blake3BindingOn_or_collision tbl with hB | hCol
  · exact Or.inr (acceptedAggrTree_of_stepAndSubtrees_on hstep hsub
      (AggrTreeBuildCtx.ofCanonical hB (hLeaf hB)) hcov hadm hscope)
  · exact Or.inl hCol

/-- **Disjunctive Witness-Local Canonical Bridge (`acceptedAggrTree_of_canonical_or_collision`):**
With ZERO global BLAKE3 injectivity assumption, for any finite witness table `tbl` covering `t`:
EITHER `tbl` exhibits a concrete `Address.blake3Pure` collision / zero-preimage witness
(`Blake3CollisionWitness tbl`), OR `canonicalAggrDecodersOn tbl` produces a full 19-shape
`PinnedAcceptedAggrTree`, `Aggr.AggrDerivation19`, and `Aggr.AggrNodeHolds` at `outClaimDigest`. -/
theorem acceptedAggrTree_of_canonical_or_collision
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    (hstep : AggregateStepAccepted allowedDigest outClaimDigest t.rootStep)
    (hsub : SubtreesAccepted allowedDigest t)
    (hcov : AggrTreeCovered tbl t)
    (hadm : AllTreeChildrenPinnedAdmissible t)
    (hLeaf : Blake3BindingOn tbl →
      AggrTreeLeafProps sem batchClaim allowedDigest tbl (canonicalAggrDecodersOn tbl)) :
    Blake3CollisionWitness tbl ∨
    (AggregateRootAccepted allowedDigest outClaimDigest t ∧
     Nonempty (PinnedAcceptedAggrTree sem batchClaim
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest)) ∧
     _root_.Aggr.AggrDerivation19 sem batchClaim
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest) ∧
     _root_.Aggr.AggrNodeHolds sem
       ((canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest)) :=
  acceptedAggrTree_of_canonical_or_collision_on hstep hsub hcov hadm (fun _ _ => trivial) hLeaf

end CanonicalInhabitation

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
    && match Cryptix.CertiFRI.P3.Wire.decodeKey f.key with
      | some k => Ix.Cert.MultiStark.Pinned.keyOk k &&
          !Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k &&
          WireBridge.keyRowWeightsMirrorOk k
      | none => false
    && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk f.key

#guard WireBridge.MirrorFixture.fixtures.any pinnedChildHypotheses

#guard WireBridge.MirrorFixture.fixtures.all fun f =>
  match Cryptix.CertiFRI.P3.Wire.decodeKey f.key with
  | some k => Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k || pinnedChildHypotheses f
  | none => false

#guard WireBridge.MirrorFixture.fixtures.all fun f =>
  !pinnedChildHypotheses (WireBridge.MirrorFixture.changedPin f)

/-! ### Genuine Concrete Non-Vacuity Controls for Scoped `AggrTreeCommitments` / `AggrTreeWireStmts` -/

private def demoAddr (b0 b31 : Nat) : DigestBytes :=
  { d0 := { b0 := b0 % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
    d1 := u64Zero
    d2 := u64Zero
    d3 := { b0 := 0, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := b31 % 256 } }

private def demoAddrA : DigestBytes := demoAddr 1 0
private def demoAddrB : DigestBytes := demoAddr 2 0
private def demoAddrC : DigestBytes := demoAddr 3 0
private def demoAddrD : DigestBytes := demoAddr 4 0
private def demoAddrAHi : DigestBytes := demoAddr 1 9

/-- Concrete 2-leaf Merkle tree witness table on `Address.blake3Pure` (`testTreeABRoot`). -/
def demoTwoLeafTable : List ByteArray :=
  [aggrLeafPreimage demoAddrA,
   aggrLeafPreimage demoAddrB,
   aggrNodePreimage (aggrLeafHash demoAddrA) (aggrLeafHash demoAddrB)]

/-- Concrete `0xE8 0x0E` `EvalAssumption` preimage with distinct `lhs/rhs/typ` and `someCircuitRef`. -/
private def demoEvalBytes : ByteList :=
  .cons 232 (.cons 14
    (digestBytesOnto demoAddrA
      (digestBytesOnto demoAddrB
        (digestBytesOnto demoAddrC
          (.cons 1 (digestBytesOnto demoAddrD (u64BytesOnto (u64BytesOfU32 42) .nil)))))))

private def demoEvalAddr : DigestBytes := bytesToAddr demoEvalBytes

/-- Concrete 210-byte `0xE8 0x0F` `LinkedCircuitEntry` preimage with distinct fields. -/
private def demoLinkedPreimage : ByteArray :=
  aggrLinkedEntryPreimage demoAddrD (u64BytesOfU32 42) (u64BytesOfU32 1)
    demoAddrA demoAddrB demoAddrC demoAddrAHi demoAddrB

private def demoLinkedAddr : DigestBytes :=
  aggrLinkedEntryAddr demoAddrD (u64BytesOfU32 42) (u64BytesOfU32 1)
    demoAddrA demoAddrB demoAddrC demoAddrAHi demoAddrB

/-- Concrete `0xE8 0x0D` `DynamicLinkStatement` preimage with non-empty `pubInputs` and `pubOutputs`. -/
private def demoDynLinkBytes : ByteList :=
  .cons 232 (.cons 13
    (digestBytesOnto demoAddrD
      (u64BytesOnto (u64BytesOfU32 42)
        (.cons 2 (.cons 0 (.cons 0 (.cons 0
          (u64BytesOnto (u64BytesOfU32 7)
            (u64BytesOnto (u64BytesOfU32 13)
              (.cons 1 (.cons 0 (.cons 0 (.cons 0
                (u64BytesOnto (u64BytesOfU32 99)
                  (.cons 1
                    (digestBytesOnto demoAddrAHi
                      (digestBytesOnto demoAddrB
                        (digestBytesOnto demoAddrA
                          (u64BytesOnto (u64BytesOfU32 1)
                            (digestBytesOnto demoAddrC .nil))))))))))))))))))))

/-- Concrete CheckEnv claim (`0xE5`, format 4, validator 3) committing the 2-leaf root. -/
private def demoCheckEnvBytes : ByteList :=
  .cons 229 (.cons 4 (.cons 3
    (digestBytesOnto demoAddrAHi
      (digestBytesOnto demoAddrC
        (.cons 0
          (digestBytesOnto (aggrNodeHash (aggrLeafHash demoAddrA) (aggrLeafHash demoAddrB))
            (.cons 0 .nil)))))))

/-- Rich witness table covering the 2-leaf Merkle tree, CheckEnv claim, EvalAssumption leaf,
LinkedCircuitEntry leaf, and DynamicLink statement simultaneously. -/
def demoFullTable : List ByteArray :=
  demoTwoLeafTable ++
  [byteListToByteArray demoCheckEnvBytes,
   byteListToByteArray demoEvalBytes,
   demoLinkedPreimage,
   byteListToByteArray demoDynLinkBytes]

-- 1. Concrete `Blake3BindingOn` holds on real `Address.blake3Pure` for both tables!
#guard blake3BindingOnB demoTwoLeafTable == true
#guard blake3BindingOnB demoFullTable == true

-- 2. Faithful non-stub decoding of `EvalAssumption` (distinct lhs/rhs/typ + circuitRef)
#guard canonicalEvalLeafOfOn demoFullTable demoEvalAddr ==
  { lhs := digestBytesToAddress demoAddrA
    rhs := digestBytesToAddress demoAddrB
    typ := digestBytesToAddress demoAddrC
    circuit? := some { vkDigest := digestBytesToAddress demoAddrD, entryIdx := 42 } }

-- 3. Faithful non-stub decoding of `LinkedCircuitEntry` (all 8 fields distinct & exact)
#guard canonicalLinkedEntryOfOn demoFullTable demoLinkedAddr ==
  { vkDigest := digestBytesToAddress demoAddrD
    entryIdx := 42
    codec := Ix.DynamicLink.CodecTag.ofUInt64 1
    targetConst := digestBytesToAddress demoAddrA
    certConst := digestBytesToAddress demoAddrB
    evalType := digestBytesToAddress demoAddrC
    spec := digestBytesToAddress demoAddrAHi
    binding := digestBytesToAddress demoAddrB }

-- 4. Faithful non-stub decoding of `DynamicLinkStatement` (non-empty pubInputs/pubOutputs)
#guard (aggrParseDynamicLink demoDynLinkBytes).ok == 1
#guard (canonicalDynLinkOf (aggrParseDynamicLink demoDynLinkBytes)).pubInputs == #[7, 13]
#guard (canonicalDynLinkOf (aggrParseDynamicLink demoDynLinkBytes)).pubOutputs == #[99]

-- 5. Full 256-bit `batchIdOf` distinguishes digests identical in `d0` that differ in `d3`
#guard canonicalBatchIdOf demoAddrA != canonicalBatchIdOf demoAddrAHi

private def zeroDigest32 : Digest32 :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

private theorem digest32ToDigestBytes_zero :
    digest32ToDigestBytes zeroDigest32 = dummyDigestBytes := rfl

private theorem digestBytesToAddress_digest32ToDigestBytes_inj {h₁ h₂ : Digest32}
    (heq : digestBytesToAddress (digest32ToDigestBytes h₁) =
           digestBytesToAddress (digest32ToDigestBytes h₂)) : h₁ = h₂ := by
  have hd : digest32ToDigestBytes h₁ = digest32ToDigestBytes h₂ :=
    digestBytesToAddress_inj (validDigestBytes_digest32ToDigestBytes h₁)
      (validDigestBytes_digest32ToDigestBytes h₂) heq
  have hp : packDigest h₁ = packDigest h₂ := by
    rw [← packAddress_digest32ToDigestBytes h₁, ← packAddress_digest32ToDigestBytes h₂, hd]
  exact packDigest_inj hp

/-- Pure structural-recursion checker proving `Blake3BindingOn` for any concrete 2-leaf Merkle
table over `Address.blake3Pure` via `address_blake3Pure_eq_bytesToAddr_any`, avoiding
`WellFounded.fix` kernel reduction in `Blake3.Pure.hash`. -/
theorem blake3BindingOn_twoLeaf_of_bool (a b : DigestBytes) :
    let ha := blake3HashBytes (.cons 0 (digestBytesOnto a .nil))
    let hb := blake3HashBytes (.cons 0 (digestBytesOnto b .nil))
    let hab := blake3HashBytes (.cons 1 (digestBytesOnto (digest32ToDigestBytes ha)
      (digestBytesOnto (digest32ToDigestBytes hb) .nil)))
    (decide (ha ≠ zeroDigest32) && decide (hb ≠ zeroDigest32) && decide (hab ≠ zeroDigest32) &&
     decide (ha ≠ hb) && decide (ha ≠ hab) && decide (hb ≠ hab)) = true →
    Blake3BindingOn
      [aggrLeafPreimage a, aggrLeafPreimage b,
       aggrNodePreimage (aggrLeafHash a) (aggrLeafHash b)] := by
  intro ha hb hab hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨ha0, hb0⟩, hab0⟩, hab'⟩, haab⟩, hbab⟩
  have hlenA : byteListLen (.cons 0 (digestBytesOnto a .nil)) ≤ 1024 * 2 ^ 64 := by
    simp only [byteListLen, byteListLen_digestBytesOnto]; omega
  have hlenB : byteListLen (.cons 0 (digestBytesOnto b .nil)) ≤ 1024 * 2 ^ 64 := by
    simp only [byteListLen, byteListLen_digestBytesOnto]; omega
  have hlenAB : byteListLen (.cons 1 (digestBytesOnto (aggrLeafHash a)
      (digestBytesOnto (aggrLeafHash b) .nil))) ≤ 1024 * 2 ^ 64 := by
    simp only [byteListLen, byteListLen_digestBytesOnto]; omega
  have hA : _root_.Address.blake3Pure (aggrLeafPreimage a) =
      digestBytesToAddress (digest32ToDigestBytes ha) :=
    address_blake3Pure_eq_bytesToAddr_any hlenA
  have hB : _root_.Address.blake3Pure (aggrLeafPreimage b) =
      digestBytesToAddress (digest32ToDigestBytes hb) :=
    address_blake3Pure_eq_bytesToAddr_any hlenB
  have hAB : _root_.Address.blake3Pure (aggrNodePreimage (aggrLeafHash a) (aggrLeafHash b)) =
      digestBytesToAddress (digest32ToDigestBytes hab) :=
    address_blake3Pure_eq_bytesToAddr_any hlenAB
  refine ⟨?_, ?_⟩
  · intro x hx y hy heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · rw [hA, hB] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq) hab'
    · rw [hA, hAB] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq) haab
    · rw [hB, hA] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq).symm hab'
    · rfl
    · rw [hB, hAB] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq) hbab
    · rw [hAB, hA] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq).symm haab
    · rw [hAB, hB] at heq
      exact absurd (digestBytesToAddress_digest32ToDigestBytes_inj heq).symm hbab
    · rfl
  · intro x hx _ heq
    rw [← digest32ToDigestBytes_zero] at heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hA] at heq; exact ha0 (digestBytesToAddress_digest32ToDigestBytes_inj heq)
    · rw [hB] at heq; exact hb0 (digestBytesToAddress_digest32ToDigestBytes_inj heq)
    · rw [hAB] at heq; exact hab0 (digestBytesToAddress_digest32ToDigestBytes_inj heq)

/-- **Unconditional Kernel-Verified Non-Vacuity (`demoTwoLeafTable_binding`):**
Proves `Blake3BindingOn demoTwoLeafTable` directly on concrete `Address.blake3Pure` with ZERO
hypotheses (refuting vacuity of `Blake3BindingOn`, `AggrTreeCommitments`, and `AggrTreeWireStmts`). -/
theorem demoTwoLeafTable_binding : Blake3BindingOn demoTwoLeafTable :=
  blake3BindingOn_twoLeaf_of_bool demoAddrA demoAddrB (by decide +kernel)

/-- **Unconditional Inhabitant of `AggrTreeCommitments` (`demoTwoLeaf_commitments`):**
Directly inhabits `AggrTreeCommitments demoTwoLeafTable` on concrete `Address.blake3Pure` with
ZERO global BLAKE3 injectivity hypotheses. -/
theorem demoTwoLeaf_commitments :
    AggrTreeCommitments demoTwoLeafTable (canonicalAggrDecodersOn demoTwoLeafTable) :=
  canonicalAggrDecodersOn_commitments demoTwoLeafTable_binding

/-- **Unconditional Inhabitant of `AggrTreeWireStmts` (`demoTwoLeaf_wireStmts`):**
Directly inhabits `AggrTreeWireStmts demoTwoLeafTable` on concrete `Address.blake3Pure` with
ZERO global BLAKE3 injectivity hypotheses. -/
theorem demoTwoLeaf_wireStmts :
    AggrTreeWireStmts demoTwoLeafTable (canonicalAggrDecodersOn demoTwoLeafTable) :=
  canonicalAggrDecodersOn_wireStmts demoTwoLeafTable_binding

/-- **Unconditional 2-Leaf Merkle Membership Control (`demoTwoLeaf_addrSet_iff`):**
With ZERO hypotheses, proves that `(canonicalAggrDecodersOn demoTwoLeafTable).addrSet` on the
concrete 2-leaf root `aggrNodeHash (aggrLeafHash demoAddrA) (aggrLeafHash demoAddrB)` holds
for precisely `digestBytesToAddress demoAddrA` and `digestBytesToAddress demoAddrB`. -/
theorem demoTwoLeaf_addrSet_iff (x : _root_.Address) :
    (canonicalAggrDecodersOn demoTwoLeafTable).addrSet
      (aggrNodeHash (aggrLeafHash demoAddrA) (aggrLeafHash demoAddrB)) x ↔
      x = digestBytesToAddress demoAddrA ∨ x = digestBytesToAddress demoAddrB :=
  canonicalAggrDecodersOn_twoLeaf_iff demoTwoLeafTable_binding
    (by simp [demoTwoLeafTable]) (by simp [demoTwoLeafTable]) (by simp [demoTwoLeafTable]) x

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

/-- info: 'AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree_on

/-- info: 'AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree

/-- info: 'AggregateSpec.canonicalAggrDecodersOn_commitments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.canonicalAggrDecodersOn_commitments

/-- info: 'AggregateSpec.canonicalAggrDecodersOn_wireStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.canonicalAggrDecodersOn_wireStmts

/-- info: 'AggregateSpec.canonicalAggrDecodersOn_twoLeaf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.canonicalAggrDecodersOn_twoLeaf_iff

/-- info: 'AggregateSpec.acceptedAggrTree_of_stepAndSubtrees_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_of_stepAndSubtrees_on

/-- info: 'AggregateSpec.acceptedAggrTree_of_stepAndSubtrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_of_stepAndSubtrees

/-- info: 'AggregateSpec.acceptedAggrTree_of_canonical_or_collision_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_of_canonical_or_collision_on

/-- info: 'AggregateSpec.acceptedAggrTree_of_canonical_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_of_canonical_or_collision

/-- info: 'AggregateSpec.demoTwoLeaf_commitments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.demoTwoLeaf_commitments

/-- info: 'AggregateSpec.demoTwoLeaf_wireStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.demoTwoLeaf_wireStmts

/-- info: 'AggregateSpec.demoTwoLeaf_addrSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.demoTwoLeaf_addrSet_iff

end AxiomFences

end AggregateSpec
