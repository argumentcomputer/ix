import Ix.Cert.Whir.V7ClaimLink
import Ix.Cert.Aggr.V7ReceiptTree

/-! # Framing recovered v7 batches with checked receipts

The Hop 3 core checks a digest of flattened words. A shard count alone does
not specify the number of claim rows in the preamble. Here a separate check
of the very same decoded batch establishes the row count. The direct route
uses a transparent receipt and the fixed route also checks the narrow batch.
Neither receipt nor its connection to a batch is inferred from WHIR acceptance.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.V7BatchFraming

open Cryptix.CertiFRI.P3 (Goldilocks Digest64)
open Cryptix.CertiFRI.P3.Hashers (rowBytes)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiWHIR.Hop3Air (verifyBatchV7Core v7BatchClaims)
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64)
open Ix.Cert.Whir.V7ClaimLink (Batch ClaimMismatch direct_batch fixed_batch wire_eq_or_mismatch)
open Ix.Cert.IxVMBridge (aggrClaimFp aggrClaims_digest_eq)
open Ix.Cert.IxVMBridge.V7Envelope (accepted_rows accepted_parts leaf_not_root)
open Ix.Cert.IxVMBridge.WhirDispatch (narrowWords narrow_decode narrow_digest_eq narrow_payload)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.Ep1Claim (encodeClaims_of_decodeClaims)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64 v7ClaimDigest64OfBytes bodyClaims
  decodeV7ProofBytes verifyProtocolV7Bytes_claims)
open Ix.Cert.Aggr.V7Child (PairChild ReceiptTree WrapKeys)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

/-- A collision on two distinct byte inputs to the v7 claim digest. -/
def ClaimCollision (rows : Array (Array Goldilocks)) (row : Array Goldilocks) : Prop :=
  rowBytes rows.flatten ≠ rowBytes row ∧
    Blake2bDomain.v7VerifyingKey.hashBytes (rowBytes rows.flatten) =
      Blake2bDomain.v7VerifyingKey.hashBytes (rowBytes row)

private theorem body_of_decode {pb : Batch} {body : ByteArray}
    (read : decodeV7ProofBytes body = some pb) :
    bodyClaims false body = some (v7BatchClaims pb) := by
  change (decodeV7ProofBytes body).map v7BatchClaims = _
  rw [read]
  rfl

/-- An independently checked transparent proof determines the entire public
input of the recovered batch, including the bincode row lengths. -/
theorem checked_batch {pb : Batch} {key body wire : ByteArray}
    (read : decodeV7ProofBytes body = some pb)
    (accepted : v7Backend.verifyV7Bytes key wire body = true) :
    decodeClaims wire = some (v7BatchClaims pb) ∧ wire = encodeClaims (v7BatchClaims pb) := by
  obtain ⟨rows, hwire, hbody⟩ := verifyProtocolV7Bytes_claims
    (vk := key) (wire := wire) (body := body) accepted
  rw [Option.some.inj (hbody.symm.trans (body_of_decode read))] at hwire
  exact ⟨hwire, encodeClaims_of_decodeClaims hwire⟩

/-- The pure verifier rejects a wrong number of public rows even if there
is just one shard. The decoder here reads the actual proof being checked. -/
theorem reject_wrong_count {pb : Batch} {key body wire : ByteArray} {row : Array Goldilocks}
    (read : decodeV7ProofBytes body = some pb)
    (one : decodeClaims wire = some #[row])
    (wrong : (v7BatchClaims pb).size ≠ 1) :
    v7Backend.verifyV7Bytes key wire body = false := by
  cases h : v7Backend.verifyV7Bytes key wire body with
  | false => rfl
  | true =>
    have eq := Option.some.inj ((checked_batch read h).1.symm.trans one)
    exact (wrong (by rw [eq]; rfl)).elim

/-- The very same decoder used for a transparent v7 body can remove the
framing alternative without any other check of the proof or any relation
between the two candidate rows. -/
theorem decoded_mismatch {pb : Batch} {body : ByteArray} {row actual : Array Goldilocks}
    (read : decodeV7ProofBytes body = some pb)
    (single : bodyClaims false body = some #[actual])
    (bad : ClaimMismatch (v7BatchClaims pb) row) :
    ClaimCollision (v7BatchClaims pb) row := by
  have eq := Option.some.inj ((body_of_decode read).symm.trans single)
  exact bad.resolve_left fun h => h.1 (by rw [eq]; rfl)

/-- Applies to the outcome of `hop3_qrom_wire` for any independently
checked singleton preamble. Its contents need not equal the requested row. -/
theorem checked_mismatch {pb : Batch} {key body wire : ByteArray} {row actual : Array Goldilocks}
    (read : decodeV7ProofBytes body = some pb)
    (accepted : v7Backend.verifyV7Bytes key wire body = true)
    (one : decodeClaims wire = some #[actual])
    (bad : ClaimMismatch (v7BatchClaims pb) row) :
    ClaimCollision (v7BatchClaims pb) row := by
  have eq := Option.some.inj ((checked_batch read accepted).1.symm.trans one)
  exact decoded_mismatch read ((body_of_decode read).trans (congrArg some eq)) bad

private theorem receipt_rows {k : WrapKeys} {c : PairChild}
    (ok : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ()) :
    ∃ r, decodeClaims (c.wire k) = some #[r] ∧
      bodyClaims false (c.envelope.extract 141 c.envelope.size) = some #[r] := by
  obtain ⟨r, hr, _⟩ := PairChild.accepted ok
  obtain ⟨rows, hw, hb, _⟩ := accepted_rows ok
  exact ⟨r, hw.trans (hb.symm.trans hr), hr⟩

/-- In the agreement case the receipt is recursive, its own wire equals the
requested aggregate wire, and both full addresses are preserved. -/
def Agrees (k : WrapKeys) (c : PairChild) (allowed statement : ByteArray) : Prop :=
  c.kind = .aggr ∧
  c.wire k = aggrClaimsBytes allowed k.aggrIdx.val statement ∧
  Address.b2m16 k.allowed = Address.b2m16 allowed ∧
  Address.b2m16 c.statement = Address.b2m16 statement ∧
  v7Backend.verifyV7Envelope false k.selfKey (aggrClaimsBytes allowed k.aggrIdx.val statement)
    c.envelope = .ok ()

private theorem agrees_of_wire {k : WrapKeys} {c : PairChild} {allowed statement : ByteArray}
    (ok : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ())
    (eq : c.wire k = aggrClaimsBytes allowed k.aggrIdx.val statement) :
    Agrees k c allowed statement := by
  have checked := ok
  rw [eq] at checked
  cases c with
  | leaf claim env =>
    exact (leaf_not_root (c := claim) (i := k.vmIdx.val) (j := k.aggrIdx.val)
      (a := allowed) (x := statement) (vk := k.vmKey) (vk' := k.vmKey)
      (env := env) ok checked).elim
  | recursive bytes env =>
    obtain ⟨ha, hs⟩ := aggrClaims_digest_eq (idx := k.aggrIdx.val) (a := k.allowed)
      (b := allowed) (x := bytes) (y := statement) eq
    exact ⟨rfl, eq, ha, hs, checked⟩

/-- The separately verified tree root decodes to exactly this Hop 3 batch.
This eliminates the framing case and distinguishes a VM leaf from a root
without requiring any injectivity hypothesis on the hash. -/
theorem direct_receipt {vk env allowed statement zkKey : ByteArray}
    {k : WrapKeys} {t : ReceiptTree}
    {hdr : WhirEnvelopeHeaderV2} {sys : System Goldilocks Digest64}
    {key : Digest64} {pb : Batch}
    (ok : v7Backend.verifyWhirV2Envelope vk
      (aggrClaimsBytes allowed k.aggrIdx.val statement) env = .ok hdr)
    (core : verifyBatchV7Core sys key (toCryptixDigest64 hdr.claimDigest64) pb = true)
    (tree : t.checkReceipts k zkKey false = true)
    (read : decodeV7ProofBytes
      (t.output.envelope.extract 141 t.output.envelope.size) = some pb) :
    ∃ row, decodeClaims (aggrClaimsBytes allowed k.aggrIdx.val statement) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp k.aggrIdx.val (packDigest (Address.b2m16 allowed))
        (packDigest (Address.b2m16 statement)) ∧
      (v7BatchClaims pb).size = 1 ∧
      (ClaimCollision (v7BatchClaims pb) row ∨
        (v7BatchClaims pb = #[row] ∧ Agrees k t.output allowed statement)) := by
  obtain ⟨row, hrow, words, result⟩ := direct_batch ok core
  have hv := ReceiptTree.transparent tree
  obtain ⟨r, hr, hb⟩ := receipt_rows hv
  have eq := Option.some.inj ((body_of_decode read).symm.trans hb)
  have size : (v7BatchClaims pb).size = 1 := by rw [eq]; rfl
  refine ⟨row, hrow, words, size, ?_⟩
  rcases result with bad | ⟨hbatch, hwire⟩
  · exact .inl (decoded_mismatch read hb bad)
  · rw [eq] at hwire
    exact .inr ⟨hbatch, agrees_of_wire hv ((encodeClaims_of_decodeClaims hr).trans hwire.symm)⟩

/-- The additional raw verification checks the narrow batch on the public
input derived from the checked receipt's own wire. This is a comparison of
two witnesses. It does not establish that the fixed circuit executed the
receipt or identify an unobserved inner proof. The two possible collisions
are on the narrow row and the full aggregate row, respectively. -/
theorem fixed_receipt {vk env allowed statement zkKey narrow observed narrowKey body : ByteArray}
    {k : WrapKeys} {t : ReceiptTree}
    {hdr : WhirEnvelopeHeaderV2} {sys : System Goldilocks Digest64}
    {key : Digest64} {pb : Batch}
    (hn : v7Backend.hop25NarrowClaimsBytes 1
      (aggrClaimsBytes allowed k.aggrIdx.val statement) = .ok narrow)
    (ok : v7Backend.verifyWhirV2Envelope vk narrow env = .ok hdr)
    (core : verifyBatchV7Core sys key (toCryptixDigest64 hdr.claimDigest64) pb = true)
    (tree : t.checkReceipts k zkKey false = true)
    (ho : v7Backend.hop25NarrowClaimsBytes 1 (t.output.wire k) = .ok observed)
    (read : decodeV7ProofBytes body = some pb)
    (raw : v7Backend.verifyV7Bytes narrowKey observed body = true) :
    ∃ row r, decodeClaims (aggrClaimsBytes allowed k.aggrIdx.val statement) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp k.aggrIdx.val (packDigest (Address.b2m16 allowed))
        (packDigest (Address.b2m16 statement)) ∧
      decodeClaims (t.output.wire k) = some #[r] ∧
      bodyClaims false (t.output.envelope.extract 141 t.output.envelope.size) = some #[r] ∧
      (let outer := ((narrowWords (v7ClaimDigest64 #[row])).map Goldilocks.ofNat).toArray
       narrow.size = 176 ∧ decodeClaims narrow = some #[outer] ∧
       (v7BatchClaims pb).size = 1 ∧
       (ClaimCollision (v7BatchClaims pb) outer ∨
         (v7BatchClaims pb = #[outer] ∧ observed = narrow ∧
          (ClaimCollision #[r] row ∨ (r = row ∧ Agrees k t.output allowed statement))))) := by
  have hv := ReceiptTree.transparent tree
  obtain ⟨r, hr, hb⟩ := receipt_rows hv
  have hoRow := narrow_decode hr ho
  obtain ⟨hrows, hoWire⟩ := checked_batch read raw
  have eq := Option.some.inj (hrows.symm.trans hoRow)
  have hfixed := fixed_batch (innerVk := t.output.key k) hn ok core
  specialize hfixed (by
    intro outer single
    have he : outer = ((narrowWords (v7ClaimDigest64 #[r])).map Goldilocks.ofNat).toArray := by
      simpa using single.symm.trans eq
    subst outer
    refine ⟨t.output.wire k, t.output.envelope.extract 141 t.output.envelope.size,
      v7ClaimDigest64 #[r], ?_, ?_, ?_⟩
    · have rawInner := (accepted_parts hv).1
      simp only [Bool.false_eq_true, ↓reduceIte] at rawInner
      rw [show v7Backend.verifyV7Bytes =
        Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes from rfl]
      exact rawInner
    · simp only [v7ClaimDigest64OfBytes, _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes,
        hr]
    · exact narrow_payload _)
  obtain ⟨row, hrow, words, hsize, hnRow, result⟩ := hfixed
  refine ⟨row, r, hrow, words, hr, hb, hsize, hnRow, by rw [eq]; rfl, ?_⟩
  rcases result with bad | ⟨hout, hwire, _⟩
  · exact .inl (checked_mismatch read raw hoRow bad)
  have he := hoWire.trans hwire.symm
  refine .inr ⟨hout, he, ?_⟩
  rw [he] at ho
  have hd := narrow_digest_eq hr hrow ho hn
  rcases wire_eq_or_mismatch hrow hd with (⟨hne, _⟩ | collision) | ⟨same, hw⟩
  · exact (hne rfl).elim
  · exact .inl collision
  · exact .inr ⟨by simpa using same,
      agrees_of_wire hv ((encodeClaims_of_decodeClaims hr).trans hw.symm)⟩

/-- info: 'Ix.Cert.Whir.V7BatchFraming.checked_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_batch

/-- info: 'Ix.Cert.Whir.V7BatchFraming.reject_wrong_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_wrong_count

/-- info: 'Ix.Cert.Whir.V7BatchFraming.decoded_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoded_mismatch

/-- info: 'Ix.Cert.Whir.V7BatchFraming.checked_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_mismatch

/-- info: 'Ix.Cert.Whir.V7BatchFraming.direct_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_receipt

/-- info: 'Ix.Cert.Whir.V7BatchFraming.fixed_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_receipt

end Ix.Cert.Whir.V7BatchFraming
