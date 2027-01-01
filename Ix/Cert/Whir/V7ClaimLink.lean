import Ix.Cert.IxVMBridge.WhirDispatch
import Ix.Cert.Whir.BoundVerifierSound
import Ix.Cert.Whir.EnvelopeV2Pins
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # The public input at the WHIR to v7 boundary

Both the installed WHIR verifier and the Hop 3 batch verifier compare
`v7ClaimDigest64`, the `BLAKE2b-512` digest under the dedicated
`Blake2bDomain.v7Claim` (`"ix/v7/claim/dig\0"`) domain of the length-framed
canonical bincode encoding `encodeClaims`. Because `encodeClaims` is injective
against any decoded singleton wire (`decodeClaims_encodeClaims`), framing
splices are impossible: digest equality yields either exact wire equality
(including row count and row length words) or a concrete
`Blake2bDomain.v7Claim` collision on distinct byte inputs.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.V7ClaimLink

open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.P3.Wire (Decoder ClaimsWireOk uLEAux uLE u64 felt manyAux many vec claims
  encLE encU64 encFelt encMany encVec encClaims decodeClaims encodeClaims
  u64_inverts encodeClaims_injective)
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
open IxVM.Refinement (packDigest packDigest_inj)

abbrev Batch := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  v7InputMmcs.MultiProof v7FriMmcs.MultiProof

/-- Two distinct canonical framed bincode claim encodings that produce the same
digest in the dedicated `Blake2bDomain.v7Claim` (`"ix/v7/claim/dig\0"`) domain. -/
def ClaimMismatch (rows : Array (Array Goldilocks)) (row : Array Goldilocks) : Prop :=
  encodeClaims rows ≠ encodeClaims #[row] ∧
    Blake2bDomain.v7Claim.hashBytes (encodeClaims rows) =
      Blake2bDomain.v7Claim.hashBytes (encodeClaims #[row])

private theorem digest_eq (rows : Array (Array Goldilocks)) :
    v7ClaimDigest64 rows =
      (Blake2bDomain.v7Claim.hashBytes (encodeClaims rows)).toBytes := rfl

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
  · exact .inl ⟨same, Cryptix.CertiFRI.P3.digest64_toBytes_injective eq⟩

private theorem uLEAux_lt : ∀ (k : Nat) (bs : List UInt8) (n : Nat) (rest : List UInt8),
    uLEAux k bs = some (n, rest) → n < 256 ^ k
  | 0, _, n, _, h => by
    simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    decide
  | _ + 1, [], _, _, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, rest, h => by
    unfold uLEAux at h
    cases hu : uLEAux k bs with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨m, r⟩
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hm := uLEAux_lt k bs m r hu
      have hb := UInt8.toNat_lt b
      rw [Nat.pow_succ]
      omega

private theorem manyAux_size {α : Type} {p : Decoder α} :
    ∀ (k : Nat) (acc : Array α) (bs : List UInt8) (res : Array α) (rest : List UInt8),
      manyAux p k acc bs = some (res, rest) → res.size = acc.size + k
  | 0, acc, _, res, _, h => by
    simp only [manyAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp
  | k + 1, acc, bs, res, rest, h => by
    unfold manyAux at h
    cases hx : p bs with
    | none => simp [hx] at h
    | some q =>
      rcases q with ⟨a, r⟩
      simp only [hx] at h
      have ih := manyAux_size k (acc.push a) r res rest h
      simp only [Array.size_push] at ih
      omega

private theorem manyAux_mem {α : Type} {p : Decoder α} {P : α → Prop}
    (hp : ∀ {bs a rest}, p bs = some (a, rest) → P a) :
    ∀ (k : Nat) (acc : Array α) (bs : List UInt8) (res : Array α) (rest : List UInt8),
      manyAux p k acc bs = some (res, rest) →
      (∀ x ∈ acc, P x) → ∀ x ∈ res, P x
  | 0, acc, _, res, _, h, hacc => by
    simp only [manyAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hacc
  | k + 1, acc, bs, res, rest, h, hacc => by
    unfold manyAux at h
    cases hx : p bs with
    | none => simp [hx] at h
    | some q =>
      rcases q with ⟨a, r⟩
      simp only [hx] at h
      refine manyAux_mem hp k (acc.push a) r res rest h ?_
      intro x hx'
      rcases Array.mem_push.mp hx' with hmem | rfl
      · exact hacc x hmem
      · exact hp hx

private theorem vec_props {α : Type} {p : Decoder α} {P : α → Prop}
    (hp : ∀ {bs a rest}, p bs = some (a, rest) → P a)
    {bs rest : List UInt8} {xs : Array α} (h : vec p bs = some (xs, rest)) :
    xs.size < 18446744073709551616 ∧ ∀ x ∈ xs, P x := by
  unfold vec u64 many uLE at h
  simp only [bind, Decoder.bind] at h
  cases hu : uLEAux 8 bs with
  | none => rw [hu] at h; cases h
  | some q =>
    rcases q with ⟨n, r⟩
    rw [hu] at h
    dsimp only at h
    have hlt : n < 18446744073709551616 :=
      Nat.lt_of_lt_of_le (uLEAux_lt 8 bs n r hu) (by decide)
    have hsz : xs.size = n := by simpa using manyAux_size n #[] r xs rest h
    exact ⟨hsz ▸ hlt, manyAux_mem hp n #[] r xs rest h (by
      intro _ hx
      have hm : _ ∈ ([] : List α) := Array.mem_toList_iff.mpr hx
      cases hm)⟩

private theorem decodeClaims_wireOk {wire : ByteArray} {cs : Array (Array Goldilocks)}
    (h : decodeClaims wire = some cs) : ClaimsWireOk cs := by
  unfold decodeClaims claims Decoder.run Decoder.runList at h
  cases hc : vec (vec felt) wire.data.toList with
  | none => rw [hc] at h; cases h
  | some p =>
    rcases p with ⟨xs, rest⟩
    rw [hc] at h
    cases rest with
    | cons _ _ => cases h
    | nil =>
      cases h
      exact vec_props (P := fun c => c.size < 18446744073709551616)
        (fun hr => (vec_props (P := fun _ => True) (fun _ => trivial) hr).1) hc

private theorem encLE_length (k n : Nat) : (encLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encLE, ih]

private theorem div_mod_pow (n m : Nat) (hm : 0 < m) :
    (n % (256 * m)) / 256 = (n / 256) % m := by
  have h1 : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  have h2 : n / 256 = m * (n / 256 / m) + (n / 256) % m := (Nat.div_add_mod (n / 256) m).symm
  have h3 : n = (256 * m) * (n / 256 / m) + (256 * ((n / 256) % m) + n % 256) := by
    calc n = 256 * (m * (n / 256 / m) + (n / 256) % m) + n % 256 := by rw [← h2]; exact h1
      _ = (256 * m) * (n / 256 / m) + (256 * ((n / 256) % m) + n % 256) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hlt : 256 * ((n / 256) % m) + n % 256 < 256 * m := by
    have ha : (n / 256) % m < m := Nat.mod_lt _ hm
    have hb : n % 256 < 256 := Nat.mod_lt _ (by decide)
    omega
  have hmod : n % (256 * m) = 256 * ((n / 256) % m) + n % 256 := by
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),
    Nat.add_zero]

private theorem encLE_mod : ∀ (k n : Nat), encLE k n = encLE k (n % 256 ^ k)
  | 0, _ => rfl
  | k + 1, n => by
    simp only [encLE, List.cons.injEq]
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, ?_⟩
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', hpow]
      have h1 : n = 256 * (256 ^ k * (n / (256 * 256 ^ k))) + n % (256 * 256 ^ k) := by
        rw [← Nat.mul_assoc]; exact (Nat.div_add_mod n (256 * 256 ^ k)).symm
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod]
    · rw [hpow, div_mod_pow n (256 ^ k) (Nat.pow_pos (by decide))]
      exact encLE_mod k (n / 256)

private theorem encU64_mod (n : Nat) : encU64 n = encU64 (n % 18446744073709551616) :=
  encLE_mod 8 n

private theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : ∀ l : List α, (l.flatMap f).length = k * l.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, hf x, length_flatMap_const f k hf xs,
      List.length_cons, Nat.mul_succ]
    exact Nat.add_comm _ _

private theorem length_flatMap_ge {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, k ≤ (f x).length) : ∀ l : List α, k * l.length ≤ (l.flatMap f).length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have hx := hf x
    have hxs := length_flatMap_ge f k hf xs
    omega

private theorem encVec_felt_length (c : Array Goldilocks) :
    (encVec encFelt c).length = 8 + 8 * c.size := by
  unfold encVec encMany
  rw [List.length_append, show (encU64 c.size).length = 8 from encLE_length 8 _,
    length_flatMap_const encFelt 8 (fun _ => encLE_length 8 _), Array.length_toList]

private theorem encClaims_singleton_length (row : Array Goldilocks) :
    (encClaims #[row]).length = 16 + 8 * row.size := by
  unfold encClaims encVec encMany
  change (encU64 1 ++ ([row].flatMap (encVec encFelt))).length = 16 + 8 * row.size
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    show (encU64 1).length = 8 from encLE_length 8 _, encVec_felt_length]
  omega

private theorem single (rows : Array (Array Goldilocks)) (h : rows.size = 1) :
    ∃ r, rows = #[r] := by
  rcases rows with ⟨_ | ⟨r, _ | ⟨s, tail⟩⟩⟩
  · simp at h
  · exact ⟨r, rfl⟩
  · simp at h

private theorem eq_singleton_of_encodeClaims_eq {wire : ByteArray} {row : Array Goldilocks}
    {rows : Array (Array Goldilocks)}
    (hrow : decodeClaims wire = some #[row])
    (heq : encodeClaims rows = encodeClaims #[row]) :
    rows = #[row] := by
  have hRowOk : ClaimsWireOk #[row] := decodeClaims_wireOk hrow
  have hRowLt : row.size < 18446744073709551616 :=
    hRowOk.2 row (Array.mem_toList_iff.mp List.mem_cons_self)
  have henc : encClaims rows = encClaims #[row] := by
    have h := congrArg (fun b : ByteArray => b.data.toList) heq
    simpa only [encodeClaims, List.toList_toArray] using h
  have hlen_rows : 8 + 8 * rows.size ≤ (encClaims rows).length := by
    change 8 + 8 * rows.size ≤ (encU64 rows.size ++ List.flatMap (encVec encFelt) rows.toList).length
    rw [List.length_append, show (encU64 rows.size).length = 8 from encLE_length 8 _]
    have hge := length_flatMap_ge (encVec encFelt) 8 (fun c => by
      rw [encVec_felt_length]; omega) rows.toList
    rw [Array.length_toList] at hge
    omega
  have hrows_le : rows.size ≤ 18446744073709551616 := by
    have hlen : (encClaims rows).length = (encClaims #[row]).length := congrArg List.length henc
    rw [encClaims_singleton_length] at hlen
    omega
  have hhead : encU64 rows.size = encU64 1 := by
    unfold encClaims encVec at henc
    exact (List.append_inj henc (by simp only [encU64, encLE_length])).1
  have hmod : rows.size % 18446744073709551616 = 1 := by
    rw [encU64_mod rows.size] at hhead
    have h1 := u64_inverts (rows.size % 18446744073709551616) (Nat.mod_lt _ (by decide)) []
    have h2 := u64_inverts 1 (by decide) []
    rw [hhead] at h1
    exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1
  have hsz1 : rows.size = 1 := by omega
  obtain ⟨r, rfl⟩ := single rows hsz1
  have hr_lt : r.size < 18446744073709551616 := by
    have hlen : (encClaims #[r]).length = (encClaims #[row]).length := congrArg List.length henc
    rw [encClaims_singleton_length, encClaims_singleton_length] at hlen
    omega
  have hROk : ClaimsWireOk #[r] := ⟨show 1 < 18446744073709551616 from by decide, fun c hc => by
    rcases List.mem_singleton.mp (Array.mem_toList_iff.mpr hc) with rfl
    exact hr_lt⟩
  exact encodeClaims_injective hROk hRowOk heq

/-- Recover the complete wire, including both bincode length words, or exhibit
a concrete `Blake2bDomain.v7Claim` collision on distinct framed claim bytes. -/
theorem wire_eq_or_mismatch {wire : ByteArray} {row : Array Goldilocks}
    {rows : Array (Array Goldilocks)}
    (hrow : decodeClaims wire = some #[row])
    (heq : v7ClaimDigest64 rows = v7ClaimDigest64 #[row]) :
    ClaimMismatch rows row ∨ (rows = #[row] ∧ wire = encodeClaims rows) := by
  by_cases h : encodeClaims rows = encodeClaims #[row]
  · have hs := eq_singleton_of_encodeClaims_eq hrow h
    exact .inr ⟨hs, by rw [hs]; exact encodeClaims_of_decodeClaims hrow⟩
  · refine .inl ⟨h, Cryptix.CertiFRI.P3.digest64_toBytes_injective ?_⟩
    rw [digest_eq, digest_eq] at heq
    exact heq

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
Hop 3 batch agree on the whole aggregate wire or exhibit a concrete collision.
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
    packDigest_inj (Digest64.toBytes_size _) (Digest64.toBytes_size _)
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
