import Ix.Cert.IxVMBridge.V7Envelope
import Ix.Cert.Whir.BoundDispatch
import Cryptix.CertiBlake2b.Proofs

/-! Binding of a full-width v7 public claim through the direct WHIR route and
the Hop 2.5 narrowing used by the two fixed-key routes. -/

set_option autoImplicit false

namespace Ix.Cert.IxVMBridge.WhirDispatch

open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encLE)
open Cryptix.CertiBlake2b (pushWord64 pushWord64_eq_append word64Bytes_eq_encodeLittleEndian)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64 v7ClaimDigest64OfBytes)
open Ix.Cert.MultiStark.OuterCompact (serializeSingleClaimWords)
open Ix.Cert.MultiStark.Ep1Claim (u64leBytes decodeClaims_serializeSingleClaimWords)
open Ix.Cert.Whir (WhirEnvelopeHeaderV2 readU32LE)
open Ix.Cert.Whir.BoundVerifier (accepted_v2_dispatch hop25NarrowClaimsBytes)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

private theorem push_le (acc : ByteArray) {n : Nat} (hn : n < 2^64) :
    pushWord64 acc n.toUInt64 = acc ++ u64leBytes n := by
  rw [pushWord64_eq_append, word64Bytes_eq_encodeLittleEndian]
  have ht : n.toUInt64.toNat = n := by simpa using hn
  rw [ht, show Cryptix.CertiBlake2b.encodeLittleEndian 8 n = encLE 8 n by rfl, encLE_eq]
  apply congrArg (acc ++ ·)
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [u64leBytes]

private theorem read_lt (d : ByteArray) (i : Nat) : readU32LE d i < 2^32 := by
  unfold readU32LE
  have hb : ∀ k, (Cryptix.CertiBlake2b.byteOrZero d k).toNat < 256 :=
    fun _ => UInt8.toNat_lt _
  have := hb i
  have := hb (i+1)
  have := hb (i+2)
  have := hb (i+3)
  omega

private theorem fold_words (is : List Nat) (acc : ByteArray) (d : ByteArray) :
    is.foldl (fun b i => pushWord64 b (UInt64.ofNat (readU32LE d (4*i)))) acc =
      (is.map (fun i => readU32LE d (4*i))).foldl (fun b w => b ++ u64leBytes w) acc := by
  induction is generalizing acc with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons]
    have h := read_lt d (4*i)
    rw [push_le acc (n := readU32LE d (4*i)) (by omega)]
    exact ih _

/-- The header commits to the decoded full-width public row. -/
theorem accepted_root {vk env allowed statement : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2}
    (ok : v7Backend.verifyWhirV2Envelope vk (aggrClaimsBytes allowed idx statement) env = .ok hdr) :
    ∃ row, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 #[row] := by
  obtain ⟨row, hdec, hwords⟩ := aggrClaimsFor_pubInput idx allowed statement
  obtain ⟨_, _, _, ⟨rows, hrows, hcl⟩, _⟩ := accepted_v2_dispatch ok
  have e := Option.some.inj (hrows.symm.trans hdec)
  subst rows
  exact ⟨row, hdec, hwords, Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes? hcl⟩

/-- The bus tag, all sixteen little-endian limbs and three zero padding words. -/
def narrowWords (digest : ByteArray) : List Nat :=
  1 :: (((List.range 16).map fun i => readU32LE digest (4*i)) ++ [0,0,0])

private theorem narrow_eq {wire : ByteArray} {rows : Array (Array Goldilocks)}
    (hrows : decodeClaims wire = some rows) :
    v7Backend.hop25NarrowClaimsBytes 1 wire =
      .ok (serializeSingleClaimWords (narrowWords (v7ClaimDigest64 rows))) := by
  change hop25NarrowClaimsBytes 1 wire = _
  have hs : (v7ClaimDigest64 rows).size = 64 := by
    exact Cryptix.CertiFRI.P3.Digest64.toBytes_size _
  simp [hop25NarrowClaimsBytes, v7ClaimDigest64OfBytes,
    _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes, hrows]
  simp only [bind, Except.bind, pure, Except.pure, hs, ↓reduceIte, Except.ok.injEq, fold_words]

  have hz : ∀ a, pushWord64 a 0 = a ++ u64leBytes 0 :=
    fun a => push_le a (n := 0) (by decide)
  let d := v7ClaimDigest64 rows
  let ws := narrowWords d
  have hw : ws.length = 20 := by simp [ws, narrowWords]
  rw [hz, hz, hz]
  change _ = ws.foldl (fun b w => b ++ u64leBytes w) (u64leBytes 1 ++ u64leBytes ws.length)
  rw [hw]
  simp only [ws, narrowWords, List.range_eq_range', List.foldl_cons,
    List.foldl_append, List.foldl_nil]
  have first :
      pushWord64 (pushWord64 (pushWord64 ByteArray.empty 1) 20) 1 =
        u64leBytes 1 ++ u64leBytes 20 ++ u64leBytes 1 := by
    have one : ∀ a, pushWord64 a 1 = a ++ u64leBytes 1 :=
      fun a => push_le a (n := 1) (by decide)
    have twenty : ∀ a, pushWord64 a 20 = a ++ u64leBytes 20 :=
      fun a => push_le a (n := 20) (by decide)
    rw [one, twenty, one, ByteArray.empty_append]
  rw [first]

/-- After narrowing on the installed backend, the decoder reads one canonical
20-word row, with all 64 bytes of the inner row digest. -/
theorem narrow_decode {wire narrow : ByteArray} {rows : Array (Array Goldilocks)}
    (hrows : decodeClaims wire = some rows)
    (h : v7Backend.hop25NarrowClaimsBytes 1 wire = .ok narrow) :
    decodeClaims narrow = some #[((narrowWords (v7ClaimDigest64 rows)).map Goldilocks.ofNat).toArray] := by
  have e := Except.ok.inj (h.symm.trans (narrow_eq hrows))
  rw [e]
  apply decodeClaims_serializeSingleClaimWords
  · simp [narrowWords]
  · intro w hw
    have hi : 2^32 < Goldilocks.order := by decide
    simp [narrowWords] at hw
    rcases hw with rfl | ⟨i, _, rfl⟩ | rfl
    · omega
    · exact lt_trans (read_lt _ _) hi
    · omega

/-- The fixed-route envelope binds the full aggregate row through its
encoded Hop 2.5 public input. The two calls are exactly the pure callbacks
invoked in sequence by the fixed branches of `verifyBoundWhirV2WithKey`. -/
theorem accepted_narrow_root {vk env allowed statement narrow : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2}
    (hn : v7Backend.hop25NarrowClaimsBytes 1 (aggrClaimsBytes allowed idx statement) = .ok narrow)
    (ok : v7Backend.verifyWhirV2Envelope vk narrow env = .ok hdr) :
    ∃ row, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      (let narrowRow := ((narrowWords (v7ClaimDigest64 #[row])).map Goldilocks.ofNat).toArray
       decodeClaims narrow = some #[narrowRow] ∧
       hdr.claimDigest64.toBytes = v7ClaimDigest64 #[narrowRow]) := by
  obtain ⟨row, hdec, hwords⟩ := aggrClaimsFor_pubInput idx allowed statement
  obtain ⟨_, _, _, ⟨rows, hrows, hcl⟩, _⟩ := accepted_v2_dispatch ok
  have hread := narrow_decode hdec hn
  have e := Option.some.inj (hrows.symm.trans hread)
  subst rows
  exact ⟨row, hdec, hwords, hread, Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes? hcl⟩

private theorem base_nat (n : Nat) :
    baseToFp (Goldilocks.ofNat n) = (n : Ix.Cert.MultiStark.Fp) := by
  unfold baseToFp Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64]
  have hlt : n % Goldilocks.order < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have he : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order :=
    Nat.mod_eq_of_lt hlt
  rw [he, ZMod.natCast_mod]
  rfl

/-- Reading the sixteen payload cells after the bus tag recovers exactly
the same field tuple as the full-width VM packer. -/
theorem narrow_payload (d : ByteArray) :
    ((((narrowWords d).map Goldilocks.ofNat).drop 1).take 16).map baseToFp =
      List.ofFn (packDigest ⟨d⟩) := by
  have hb : ∀ k, Cryptix.CertiBlake2b.byteOrZero d k = d.data.getD k 0 := by
    intro k
    unfold Cryptix.CertiBlake2b.byteOrZero
    rw [Array.getD_eq_getD_getElem?]
    by_cases h : k < d.size
    · rw [dite_eq_left h, getElem?_pos d.data k (show k < d.data.size from h)]
      rfl
    · rw [dite_eq_right h, getElem?_neg d.data k (show ¬k < d.data.size from h)]
      rfl
  let ws := (List.range 16).map fun i => readU32LE d (4*i)
  have hl : (ws.map Goldilocks.ofNat).length = 16 := by simp [ws]
  change ((((1 :: (ws ++ [0,0,0])).map Goldilocks.ofNat).drop 1).take 16).map baseToFp = _
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_append]
  conv_lhs => rw [← hl, List.take_left]
  apply List.ext_getElem
  · simp [ws]
  · intro i hx hy
    rw [List.getElem_ofFn]
    simp only [ws, List.getElem_map, List.getElem_range, base_nat, readU32LE, hb, packDigest]

/-- Equal narrow wire bytes imply equality of all 64 bytes of the prior
claim digest. No hash injectivity or preimage assumption is needed. -/
theorem narrow_digest_eq {x y narrow : ByteArray} {xs ys : Array (Array Goldilocks)}
    (hx : decodeClaims x = some xs) (hy : decodeClaims y = some ys)
    (h1 : v7Backend.hop25NarrowClaimsBytes 1 x = .ok narrow)
    (h2 : v7Backend.hop25NarrowClaimsBytes 1 y = .ok narrow) :
    v7ClaimDigest64 xs = v7ClaimDigest64 ys := by
  have e : (narrowWords (v7ClaimDigest64 xs)).map Goldilocks.ofNat =
      (narrowWords (v7ClaimDigest64 ys)).map Goldilocks.ofNat := by
    simpa using (narrow_decode hx h1).symm.trans (narrow_decode hy h2)
  have haddr : (⟨v7ClaimDigest64 xs⟩ : Address) = ⟨v7ClaimDigest64 ys⟩ := by
    apply IxVM.Refinement.packDigest_inj
    · exact Cryptix.CertiFRI.P3.Digest64.toBytes_size _
    · exact Cryptix.CertiFRI.P3.Digest64.toBytes_size _
    apply List.ofFn_injective
    rw [← narrow_payload, ← narrow_payload, e]
  exact congrArg Address.hash haddr

end Ix.Cert.IxVMBridge.WhirDispatch
