import Ix.Cert.IxVMBridge.WhirDispatch
import Ix.Cert.Whir.BoundVerifierSound
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # The public input at the WHIR to v7 boundary

The installed verifier and the Hop 3 verifier hash the complete claim
encoding in the dedicated v7 claim domain. The count and every row
length are covered. Unequal encodings with equal digests remain explicit.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.V7ClaimLink

open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.Stark (System PinnedBatchProof)
open Cryptix.Merkle.Blake2b8Way (v7InputMmcs v7FriMmcs)
open Cryptix.CertiWHIR.Hop3Air (verifyBatchV7Core v7BatchClaims)
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64)
open Ix.Cert.IxVMBridge (aggrClaimFp)
open Ix.Cert.IxVMBridge.WhirDispatch (accepted_root accepted_narrow_root narrowWords narrow_payload)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.Ep1Claim (encodeClaims_of_decodeClaims)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64 v7ClaimDigest64OfBytes bodyClaims
  verifyProtocolV7Bytes_claims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

abbrev Batch := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  v7InputMmcs.MultiProof v7FriMmcs.MultiProof

/-- Distinct framed claim encodings with the same v7 claim digest. -/
def ClaimMismatch (rows : Array (Array Goldilocks)) (row : Array Goldilocks) : Prop :=
  encodeClaims rows ≠ encodeClaims #[row] ∧
    Blake2bDomain.v7Claim.hashBytes (encodeClaims rows) =
      Blake2bDomain.v7Claim.hashBytes (encodeClaims #[row])

/-- The authenticated bytes are the full host wire, for any number of
rows, unless distinct framed inputs produced the same digest. -/
theorem full_wire_binding {wire : ByteArray} {expected rows : Array (Array Goldilocks)}
    (read : decodeClaims wire = some expected)
    (eq : v7ClaimDigest64 rows = v7ClaimDigest64 expected) :
    (encodeClaims rows ≠ wire ∧ Blake2bDomain.v7Claim.hashBytes (encodeClaims rows) =
      Blake2bDomain.v7Claim.hashBytes wire) ∨ wire = encodeClaims rows := by
  rw [encodeClaims_of_decodeClaims read]
  by_cases same : encodeClaims rows = encodeClaims expected
  · exact .inr same.symm
  · exact .inl ⟨same,Cryptix.CertiFRI.P3.digest64_toBytes_injective eq⟩

section Framed

open Cryptix.CertiFRI.P3.Wire
open private Ix.Cert.MultiStark.OuterCompiled.uLEAux_lt
  Ix.Cert.MultiStark.OuterCompiled.manyAux_size from Ix.Cert.MultiStark.OuterCompiled

private theorem vec_size {α : Type} {p : Decoder α} {bs tail : List UInt8} {xs : Array α}
    (read : vec p bs = some (xs,tail)) :
    xs.size < 18446744073709551616 ∧
      ∃ rest, manyAux p xs.size #[] rest = some (xs,tail) := by
  unfold vec u64 uLE many at read
  simp only [bind,Decoder.bind] at read
  cases h : uLEAux 8 bs with
  | none => rw [h] at read; contradiction
  | some result =>
    obtain ⟨n,rest⟩ := result
    rw [h] at read
    have size : xs.size = n := by
      simpa using Ix.Cert.MultiStark.OuterCompiled.manyAux_size (d := p) n #[] rest xs tail read
    rw [size]
    exact ⟨Ix.Cert.MultiStark.OuterCompiled.uLEAux_lt 8 _ _ _ h,rest,read⟩

private theorem row_bound {wire : ByteArray} {row : Array Goldilocks}
    (read : decodeClaims wire = some #[row]) : row.size < 18446744073709551616 := by
  have parsed : claims wire.data.toList = some (#[row],[]) := by
    unfold decodeClaims Decoder.run Decoder.runList at read
    cases h : claims wire.data.toList with
    | none => rw [h] at read; contradiction
    | some result =>
      obtain ⟨rows,rest⟩ := result
      rw [h] at read
      cases rest with
      | nil =>
        have e : rows = #[row] := Option.some.inj read
        rw [e]
      | cons _ _ => contradiction
  obtain ⟨_,bs,inner⟩ := vec_size (p := vec felt) parsed
  change manyAux (vec felt) 1 #[] bs = some (#[row],[]) at inner
  rw [manyAux] at inner
  cases h : vec felt bs with
  | none => rw [h] at inner; contradiction
  | some result =>
    obtain ⟨actual,rest⟩ := result
    rw [h] at inner
    have eq : #[actual] = #[row] := congrArg Prod.fst (Option.some.inj inner)
    have same : actual = row := by simpa using eq
    exact same ▸ (vec_size h).1

private theorem payload_size (xs : List Goldilocks) :
    (xs.flatMap encFelt).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,show (encFelt x).length = 8 from rfl,ih,List.length_cons]
    omega

private theorem encoded_size (row : Array Goldilocks) :
    (encVec encFelt row).length = 8 + 8*row.size := by
  rw [encVec,encMany,List.length_append,payload_size,Array.length_toList]
  rfl

private theorem drop_count (n : Nat) (bs : List UInt8) : (encU64 n ++ bs).drop 8 = bs :=
  List.drop_left' rfl

/-- The decoder bounds the public row length. Equality with its framing
then bounds the first recovered row by the same length. Decoding that
row consumes every remaining byte, excluding even an extra empty row. -/
private theorem encoded_singleton {wire : ByteArray} {row : Array Goldilocks}
    {rows : Array (Array Goldilocks)} (read : decodeClaims wire = some #[row])
    (same : wire = encodeClaims rows) : rows = #[row] := by
  have small := row_bound read
  have bytes := congrArg (fun b : ByteArray => b.data.toList)
    (same.symm.trans (encodeClaims_of_decodeClaims read))
  simp only [encodeClaims,List.toList_toArray] at bytes
  have suffix := congrArg (List.drop 8) bytes
  unfold encClaims encVec at suffix
  rw [drop_count,drop_count] at suffix
  change rows.toList.flatMap (encVec encFelt) = [row].flatMap (encVec encFelt) at suffix
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at suffix
  rcases rows with ⟨_ | ⟨first,tail⟩⟩
  · have len := congrArg List.length suffix
    change 0 = (encVec encFelt row).length at len
    rw [encoded_size] at len
    omega
  · change (first::tail).flatMap (encVec encFelt) = _ at suffix
    rw [List.flatMap_cons] at suffix
    have len := congrArg List.length suffix
    rw [List.length_append,encoded_size,encoded_size] at len
    have fits : first.size < 18446744073709551616 := by omega
    have left := vec_inverts felt_inverts first ⟨fits,fun _ _ => trivial⟩
      (tail.flatMap (encVec encFelt))
    have right := vec_inverts felt_inverts row ⟨small,fun _ _ => trivial⟩ []
    rw [suffix] at left
    rw [List.append_nil] at right
    obtain ⟨eq,empty⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
    cases tail with
    | nil => rw [eq]
    | cons next more =>
      have impossible := congrArg List.length empty
      rw [List.flatMap_cons,List.length_append,encoded_size,List.length_nil] at impossible
      omega

end Framed

/-- Recover the full singleton claim wire with no additional row-count
premise on the batch. -/
theorem wire_eq_or_mismatch {wire : ByteArray} {row : Array Goldilocks}
    {rows : Array (Array Goldilocks)}
    (hrow : decodeClaims wire = some #[row])
    (heq : v7ClaimDigest64 rows = v7ClaimDigest64 #[row]) :
    ClaimMismatch rows row ∨ (rows = #[row] ∧ wire = encodeClaims rows) := by
  rcases full_wire_binding hrow heq with bad | equal
  · rw [encodeClaims_of_decodeClaims hrow] at bad
    exact .inl bad
  · exact .inr ⟨encoded_singleton hrow equal,equal⟩

private theorem core_digest {sys : System Goldilocks Digest64} {vk : Digest64} {pb : Batch}
    {hdr : WhirEnvelopeHeaderV2}
    (ok : verifyBatchV7Core sys vk (toCryptixDigest64 hdr.claimDigest64) pb = true) :
    v7ClaimDigest64 (v7BatchClaims pb) = hdr.claimDigest64.toBytes := by
  unfold verifyBatchV7Core at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  change (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 (v7BatchClaims pb)).toBytes =
    (toCryptixDigest64 hdr.claimDigest64).toBytes
  rw [ok.1.1.2]

/-- For the direct route, the installed verifier's public row and the recovered
Hop 3 batch agree on the whole aggregate wire or exhibit a concrete mismatch.
Obtaining an accepting batch from a compressed proof is an upstream obligation. -/
theorem direct_batch {vk env allowed statement : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2} {sys : System Goldilocks Digest64}
    {key : Digest64} {pb : Batch}
    (ok : v7Backend.verifyWhirV2Envelope vk (aggrClaimsBytes allowed idx statement) env = .ok hdr)
    (core : verifyBatchV7Core sys key (toCryptixDigest64 hdr.claimDigest64) pb = true) :
    ∃ row, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      (ClaimMismatch (v7BatchClaims pb) row ∨
        (v7BatchClaims pb = #[row] ∧
          aggrClaimsBytes allowed idx statement = encodeClaims (v7BatchClaims pb))) := by
  obtain ⟨row, hrow, hwords, hd⟩ := accepted_root ok
  exact ⟨row, hrow, hwords, wire_eq_or_mismatch hrow ((core_digest core).trans hd)⟩

/-- The fixed circuit must supply an accepted inner proof under its fixed key
and the relation between its public limbs and the digest of that proof's wire.
Only the limbs are required to agree. The two wires are compared below. -/
theorem fixed_batch {vk env allowed statement narrow innerVk : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2} {sys : System Goldilocks Digest64}
    {key : Digest64} {pb : Batch}
    (hn : v7Backend.hop25NarrowClaimsBytes 1 (aggrClaimsBytes allowed idx statement) =
      .ok narrow)
    (ok : v7Backend.verifyWhirV2Envelope vk narrow env = .ok hdr)
    (core : verifyBatchV7Core sys key (toCryptixDigest64 hdr.claimDigest64) pb = true)
    (fixed : ∀ outer, v7BatchClaims pb = #[outer] →
      ∃ wire body digest, v7Backend.verifyV7Bytes innerVk wire body = true ∧
        v7ClaimDigest64OfBytes wire = .ok digest ∧
        ((outer.toList.drop 1).take 16).map baseToFp = List.ofFn (packDigest ⟨digest⟩)) :
    ∃ row, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      (let outer := ((narrowWords (v7ClaimDigest64 #[row])).map Goldilocks.ofNat).toArray
       narrow.size = 176 ∧ decodeClaims narrow = some #[outer] ∧
       (ClaimMismatch (v7BatchClaims pb) outer ∨
        (v7BatchClaims pb = #[outer] ∧ narrow = encodeClaims (v7BatchClaims pb) ∧
          ∃ wire body rows, v7Backend.verifyV7Bytes innerVk wire body = true ∧
            decodeClaims wire = some rows ∧ bodyClaims false body = some rows ∧
            (ClaimMismatch rows row ∨
              (rows = #[row] ∧ wire = aggrClaimsBytes allowed idx statement ∧
               v7Backend.verifyV7Bytes innerVk (aggrClaimsBytes allowed idx statement) body =
                 true))))) := by
  obtain ⟨row, hrow, hwords, hnrow, hd⟩ := accepted_narrow_root hn ok
  change BoundVerifier.hop25NarrowClaimsBytes 1 (aggrClaimsBytes allowed idx statement) =
    .ok narrow at hn
  change BoundVerifier.verifyBoundWhirEnvelopeV2Bytes vk narrow env = .ok hdr at ok
  have hsize := (BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest
    hn ok).1
  refine ⟨row, hrow, hwords, hsize, hnrow, ?_⟩
  rcases wire_eq_or_mismatch hnrow ((core_digest core).trans hd) with bad | ⟨hout, hwire⟩
  · exact .inl bad
  obtain ⟨wire, body, digest, hv, hdig, hlimbs⟩ := fixed _ hout
  obtain ⟨rows, hrows, hbody⟩ := verifyProtocolV7Bytes_claims (vk := innerVk)
    (wire := wire) (body := body) hv
  have edig : v7ClaimDigest64 rows = digest := by
    simpa only [v7ClaimDigest64OfBytes, _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes,
      hrows, Except.ok.injEq] using hdig
  subst digest
  simp only [narrow_payload] at hlimbs
  have hbytes : (⟨v7ClaimDigest64 rows⟩ : Address) = ⟨v7ClaimDigest64 #[row]⟩ :=
    IxVM.Refinement.packDigest_inj (Digest64.toBytes_size _) (Digest64.toBytes_size _)
      (List.ofFn_injective hlimbs.symm)
  refine .inr ⟨hout, hwire, wire, body, rows, hv, hrows, hbody, ?_⟩
  rcases wire_eq_or_mismatch hrow (congrArg Address.hash hbytes) with bad | ⟨hs, henc⟩
  · exact .inl bad
  have heq := (encodeClaims_of_decodeClaims hrows).trans henc.symm
  exact .inr ⟨hs, heq, heq ▸ hv⟩

open Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.P3.WhirExt5Sound
open Cryptix.CertiWHIR.Hop3Air (isPinnedAggregationVk)
open Cryptix.CertiWHIR.Hop4Air (hop3TierParams)
open Ix.Cert.Whir.BoundVerifier (toCryptixHop3Tier accepted_v2_dispatch)

/-- Use the same production ladder that the schedule selects from the
validated header. The actual evaluation point and targets come from the
outer transcript in the forgery disjunct. -/
def hop3Ctx (t : Hop3Tier) : WhirQromGenCtx :=
  match t with
  | .s1 => hop3V7J1ShB8Ctx #[] #[]
  | .s5 => hop3V7J5ShCtx #[] #[]
  | .s8 => hop3V7J8ShCtx #[] #[]

private theorem ctx_params (t : Hop3Tier) :
    (hop3Ctx t).p = hop3TierParams (toCryptixHop3Tier t) := by
  cases t <;> rfl

private theorem ctx_ok (t : Hop3Tier) : (hop3Ctx t).OK := by
  cases t
  · exact hop3V7J8ShCtx_ok _ _
  · exact hop3V7J1ShB8Ctx_ok _ _
  · exact hop3V7J5ShCtx_ok _ _

set_option maxHeartbeats 2000000 in
private theorem hop3_pins (prog : PinnedAggrV7Program) :
    isPinnedAggregationVk (toCryptixDigest64 prog.vkDigest64) = true := by
  cases prog <;> decide +kernel

/-- The runtime check suffices for the separate pinned-key check used by
the Hop 3 execution theorem, including both fixed programs. -/
theorem accepted_hop3_pin {vk wire env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (ok : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr) :
    isPinnedAggregationVk (toCryptixDigest64 hdr.innerVkDigest64) = true := by
  have h := (accepted_v2_dispatch ok).2.2.1
  rcases (PinnedAggrV7Program.isPinnedVk64_iff _).mp h with e | e | e | e | e <;>
    rw [e] <;> exact hop3_pins _

open Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop4Air (CoreProgramConfig VmInstr progRomDigest64
  runMicroVm OuterAirTransparentResult gkrLayerSchedule evalCoreBankedAirResidual
  evalCore16LogupLeaves)
open Cryptix.CertiWHIR.Hop3Air (verifyBoundHop3TransparentForProgWith
  hop3PubIoMap hop3PubIoBytes hop3SignedPubEntries V7VkDigestMeta v7VkDigest64
  v7VkAuthDigest64)
open Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.Hop3AirSound

/-- Apply the existing Hop 3 extraction to the installed header's exact key,
claim and tier. The verifier under the database oracle must accept on its own.
This theorem does not transfer concrete BLAKE2b acceptance to that oracle.
The ROM refinement below only has to establish the authenticated system and
batch check. The independent pin check, ladder and row bound follow here. -/
theorem hop3_qrom_wire {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {row : Array Goldilocks} (ok : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (hrow : decodeClaims wire = some #[row])
    {D : WhirQromX → Option WhirQromY} {cfg : CoreProgramConfig}
    (prog : Array VmInstr) (hprog : coreProgOk prog)
    (hlen : cfg.romLen = prog.size) (hdig : cfg.progRomDigest64 = progRomDigest64 prog)
    (haccept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) cfg
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true)
    (hrom : ∀ tape maxSteps,
      runMicroVm prog (hop3PubIoMap (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)) cfg.memSize maxSteps tape = some true →
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) (pb : Batch),
        v7VkAuthDigest64 sys vkMeta = toCryptixDigest64 hdr.innerVkDigest64 ∧
        verifyBatchV7Core sys (v7VkDigest64 sys vkMeta)
          (toCryptixDigest64 hdr.claimDigest64) pb = true) :
    let ctx := hop3Ctx hdr.hop3Tier
    let key := toCryptixDigest64 hdr.innerVkDigest64
    let claim := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk key = true ∧
    ((∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
        WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
          (fun _ : Unit => whirBody) ((), D)) ∨
     (∃ (outer : OuterAirTransparentResult)
        (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
        (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
          evalCoreBankedAirResidual evalCore16LogupLeaves ctx.p
          (hop3PubIoBytes key claim) (hop3SignedPubEntries cfg key claim) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadCoreAirTransTranscript prog W wit den0 chain) ∨
     ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) (pb : Batch),
       v7VkAuthDigest64 sys vkMeta = key ∧
       verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true ∧
       (ClaimMismatch (v7BatchClaims pb) row ∨
         (v7BatchClaims pb = #[row] ∧ wire = encodeClaims (v7BatchClaims pb)))) := by
  have hpin := accepted_hop3_pin ok
  have hbound : (hop3Ctx hdr.hop3Tier).p.logNumRows ≤ 27 := by
    rw [ctx_params]
    cases hdr.hop3Tier <;> decide
  rw [← ctx_params] at haccept
  refine ⟨hpin, ?_⟩
  rcases hop3_qrom_end_to_end_soundness (ctx_ok hdr.hop3Tier) hbound
      prog hprog hlen hdig haccept (fun tape n h => ⟨hpin, hrom tape n h⟩) with
    forge | bad | ⟨_, sys, vkMeta, pb, auth, _, _, _, _, _, _, _, core⟩
  · exact .inl forge
  · exact .inr (.inl bad)
  obtain ⟨_, _, _, ⟨rows, hrows, hclaim⟩, _⟩ := accepted_v2_dispatch ok
  rw [Option.some.inj (hrows.symm.trans hrow)] at hclaim
  have e := Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes? hclaim
  exact .inr (.inr ⟨sys, vkMeta, pb, auth, core,
    wire_eq_or_mismatch hrow ((core_digest core).trans e)⟩)

/-- info: 'Ix.Cert.Whir.V7ClaimLink.full_wire_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_wire_binding

/-- info: 'Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wire_eq_or_mismatch

/-- info: 'Ix.Cert.Whir.V7ClaimLink.direct_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_batch

/-- info: 'Ix.Cert.Whir.V7ClaimLink.fixed_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_batch

/-- info: 'Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_hop3_pin

/-- info: 'Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hop3_qrom_wire

end Ix.Cert.Whir.V7ClaimLink
