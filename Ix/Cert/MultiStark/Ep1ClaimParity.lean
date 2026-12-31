import Ix.MultiStark.Wire
import Ix.Aggr.Protocol
import Ix.Claim
import Ix.Cert.MultiStark.Ep1Claim

/-! # Wire Parity & Adversarial Claim-Binding Checks (`Ix.Cert.MultiStark.Ep1ClaimParity`)

1. Proves `allowedOfDigests_eq_ep1AllowedOf` and `allowedOfDigests_eq_ep1Allowed`:
   `Aggr.allowedOfDigests` on the pinned `ixvm-c` and `aggregation-c` digests is byte-for-byte
   identical to `Ep1Claim.ep1Allowed`.
2. Proves `serializeClaims_buildClaim_eq_ep1StatementWith` and
   `serializeClaims_buildClaim_blake3_eq_ep1Statement`: the legacy v6 encoding
   `MultiStark.serializeClaims #[Aiur.buildClaim aggrIdx (digestGsOf (h allowed) ++ digestGsOf (h c)) #[]]`
   equals `Ep1Claim.ep1StatementWith h allowed aggrIdx c` for every hash function `h` and every
   `aggrIdx < Aiur.gSize.toNat`, with zero `native_decide` or Rust-BLAKE3 axioms.
3. Proves `digestGsOf_eq_take` relating the legacy eight-limb EP1 packing to the
   first half of the v7 full-width packing. Concrete parity controls live in
   `Tests/Ix/FormalProdGuards.lean`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1ClaimParity

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ## Section 1: `Aggr.allowedOfDigests` Parity -/

private theorem u64le_toList (n : Nat) :
    (MultiStark.u64le n).toList = (u64leBytes n).data.toList := by
  unfold MultiStark.u64le u64leBytes
  simp [Array.range_eq_range', List.range_eq_range']

theorem u64leBytes_eq_mk_u64le (n : Nat) :
    u64leBytes n = ByteArray.mk (MultiStark.u64le n) := by
  cases h : u64leBytes n with | mk da =>
  congr 1
  apply Array.ext'
  have ht := u64le_toList n
  rw [h] at ht
  exact ht.symm

/-- `Aggr.allowedOfDigests` on `ixvmVk.toBytes`, `ixvmEntry`, `aggrVk.toBytes`, `aggrEntry` is
byte-for-byte identical to `Ep1Claim.ep1AllowedOf`. -/
theorem allowedOfDigests_eq_ep1AllowedOf
    (ixvmVk : Cryptix.CertiBlake2b.Digest64) (ixvmEntry : Nat)
    (aggrVk : Cryptix.CertiBlake2b.Digest64) (aggrEntry : Nat) :
    Aggr.allowedOfDigests ixvmVk.toBytes ixvmEntry aggrVk.toBytes aggrEntry =
      ep1AllowedOf ixvmVk ixvmEntry aggrVk aggrEntry := by
  unfold Aggr.allowedOfDigests ep1AllowedOf
  apply ByteArray.ext
  simp only [ByteArray.data_append, u64leBytes_eq_mk_u64le]

/-- `Aggr.allowedOfDigests` on the pinned 64-byte `B2M16` `ixvm-c` and `aggregation-c` digests
equals `ep1Allowed`. -/
theorem allowedOfDigests_eq_ep1Allowed :
    Aggr.allowedOfDigests pinnedIxvmCVkB2m16.toBytes pinnedIxvmCEntry
      pinnedAggrCVkB2m16.toBytes pinnedAggrCEntry = ep1Allowed :=
  allowedOfDigests_eq_ep1AllowedOf _ _ _ _

/-! ## Section 2: `serializeClaims` / `ep1StatementWith` Parity -/

/-- Legacy v6 EP1 packing of bytes 0–31 into eight little-endian words. -/
def digestGsOf (digest : ByteArray) : Array Aiur.G :=
  (Array.range 8).map fun i =>
    .ofNat (digest.data[4*i]!.toNat + 256 * digest.data[4*i+1]!.toNat
      + 65536 * digest.data[4*i+2]!.toNat + 16777216 * digest.data[4*i+3]!.toNat)

/-- The legacy EP1 words are exactly the low half of the v7 packing for the same digest. -/
theorem digestGsOf_eq_take (bs : ByteArray) :
    digestGsOf (Address.b2m16Pure bs).hash = (MultiStark.digestGs bs).extract 0 8 := by
  apply Array.ext
  · simp [digestGsOf, MultiStark.digestGs, Aiur.packDigestWords]
  · intro i hi hj
    simp [digestGsOf, MultiStark.digestGs, Aiur.packDigestWords, Address.b2m16]

private theorem byteArray_append_mk (a b : Array UInt8) :
    ByteArray.mk a ++ ByteArray.mk b = ByteArray.mk (a ++ b) := by
  apply ByteArray.ext
  simp [ByteArray.data_append]

private theorem foldl_u64le_data (acc : Array UInt8) (ws : List Nat) :
    (ws.foldl (fun (a : ByteArray) (w : Nat) => a ++ u64leBytes w) (ByteArray.mk acc)).data =
      ws.foldl (fun a w => a ++ MultiStark.u64le w) acc := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.foldl_cons, u64leBytes_eq_mk_u64le, byteArray_append_mk]
    exact ih (acc ++ MultiStark.u64le w)

private theorem serializeClaims_single_data (c : Array Aiur.G) :
    (MultiStark.serializeClaims #[c]).data =
      c.toList.foldl (fun a g => a ++ MultiStark.u64le g.val.toNat)
        (MultiStark.u64le 1 ++ MultiStark.u64le c.size) := by
  unfold MultiStark.serializeClaims
  have hsingle :
      (Id.run do
        let mut out : Array UInt8 := MultiStark.u64le (#[c] : Array (Array Aiur.G)).size
        for c0 in (#[c] : Array (Array Aiur.G)) do
          out := out ++ MultiStark.u64le c0.size
          for g in c0 do
            out := out ++ MultiStark.u64le g.val.toNat
        return ByteArray.mk out).data =
      Id.run (do
        let mut out := MultiStark.u64le 1 ++ MultiStark.u64le c.size
        for g in c do
          out := out ++ MultiStark.u64le g.val.toNat
        return out) := rfl
  rw [hsingle]
  cases c with | mk l =>
  simp

private theorem serializeClaims_single (c : Array Aiur.G) :
    MultiStark.serializeClaims #[c] =
      serializeSingleClaimWords (c.toList.map fun g => g.val.toNat) := by
  apply ByteArray.ext
  rw [serializeClaims_single_data]
  unfold serializeSingleClaimWords
  have hlen : (c.toList.map fun g => g.val.toNat).length = c.size := by simp
  rw [hlen]
  change _ = ((c.toList.map fun g => g.val.toNat).foldl (fun a w => a ++ u64leBytes w)
    (u64leBytes 1 ++ u64leBytes c.size)).data
  have hbase : u64leBytes 1 ++ u64leBytes c.size =
      ByteArray.mk (MultiStark.u64le 1 ++ MultiStark.u64le c.size) := by
    rw [u64leBytes_eq_mk_u64le 1, u64leBytes_eq_mk_u64le c.size, byteArray_append_mk]
  rw [hbase, foldl_u64le_data, List.foldl_map]

private theorem aiurG_ofNat_val_toNat {n : Nat} (hn : n < Aiur.gSize.toNat) :
    (Aiur.G.ofNat n).val.toNat = n := by
  have hgs : Aiur.gSize.toNat = 0xFFFFFFFF00000001 := by decide
  have hlt64 : n < 2 ^ 64 := by omega
  unfold Aiur.G.ofNat
  have hmod : n % Aiur.gSize.toNat = n := Nat.mod_eq_of_lt hn
  have htoNat : n.toUInt64.toNat = n := by
    simp only [Nat.toUInt64]
    exact Nat.mod_eq_of_lt hlt64
  have hlt : n.toUInt64 < Aiur.gSize := by
    rw [UInt64.lt_iff_toNat_lt, htoNat]
    exact hn
  simp only [hmod, hlt, dite_true, htoNat]

private theorem digestGsOf_toList_val (digest : ByteArray) :
    (digestGsOf digest).toList.map (fun g => g.val.toNat) =
      digestWords digest := by
  unfold digestGsOf digestWords
  have hrange : (Array.range 8).toList = List.range 8 := by decide
  rw [Array.toList_map, hrange, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp]
  have hgs : Aiur.gSize.toNat = 0xFFFFFFFF00000001 := by decide
  have hb : ∀ k : Nat, (digest.data[k]!).toNat < 256 := fun k => (digest.data[k]!).toNat_lt
  have hlt :
      (digest.data[4 * i]!).toNat +
        256 * (digest.data[4 * i + 1]!).toNat +
        65536 * (digest.data[4 * i + 2]!).toNat +
        16777216 * (digest.data[4 * i + 3]!).toNat < Aiur.gSize.toNat := by
    have h0 := hb (4 * i)
    have h1 := hb (4 * i + 1)
    have h2 := hb (4 * i + 2)
    have h3 := hb (4 * i + 3)
    omega
  rw [aiurG_ofNat_val_toNat hlt]
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [h4]
  simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
  have g0 : digest.get! (4 * i) = digest.data[4 * i]! := rfl
  have g1 : digest.get! (4 * i + 1) = digest.data[4 * i + 1]! := rfl
  have g2 : digest.get! (4 * i + 2) = digest.data[4 * i + 2]! := rfl
  have g3 : digest.get! (4 * i + 3) = digest.data[4 * i + 3]! := rfl
  rw [g0, g1, g2, g3]
  omega

/-- **Exact wire parity between `MultiStark.serializeClaims` + `Aiur.buildClaim` and
`Ep1Claim.ep1StatementWith`**: for any hash function `h`, `allowed`, `claimBytes`, and
`aggrIdx < Aiur.gSize.toNat`, the serialized single-claim statement agrees byte-for-byte with
`ep1StatementWith h allowed aggrIdx claimBytes`, with zero `native_decide` or FFI axioms. -/
theorem serializeClaims_buildClaim_eq_ep1StatementWith
    (h : ByteArray → ByteArray) (allowed claimBytes : ByteArray)
    {aggrIdx : Nat} (hidx : aggrIdx < Aiur.gSize.toNat) :
    MultiStark.serializeClaims
        #[Aiur.buildClaim aggrIdx (digestGsOf (h allowed) ++ digestGsOf (h claimBytes)) #[]] =
      ep1StatementWith h allowed aggrIdx claimBytes := by
  rw [serializeClaims_single]
  unfold Aiur.buildClaim ep1StatementWith
  simp only [Array.toList_append, List.append_nil, List.map_append,
    List.map_cons, List.map_nil, digestGsOf_toList_val]
  have hfc : Aiur.functionChannel.val.toNat = 1 := by decide
  rw [hfc, aiurG_ofNat_val_toNat hidx]
  simp

/-- Specialization to pure Lean `Cryptix.B2M16.root`, 144-byte `ep1Allowed`, and `pinnedAggrCEntry`. -/
theorem serializeClaims_buildClaim_blake3_eq_ep1Statement (claimBytes : ByteArray) :
    MultiStark.serializeClaims
        #[Aiur.buildClaim pinnedAggrCEntry
          (digestGsOf (Cryptix.B2M16.root ep1Allowed).toBytes ++
            digestGsOf (Cryptix.B2M16.root claimBytes).toBytes) #[]] =
      ep1Statement claimBytes :=
  serializeClaims_buildClaim_eq_ep1StatementWith
    (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed claimBytes (by decide)

-- Concrete adversarial claim-binding & Rust-parity checks migrated to `Tests/Ix/FormalProdGuards.lean`.

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimParity.allowedOfDigests_eq_ep1AllowedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowedOfDigests_eq_ep1AllowedOf

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimParity.allowedOfDigests_eq_ep1Allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowedOfDigests_eq_ep1Allowed

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimParity.serializeClaims_buildClaim_eq_ep1StatementWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serializeClaims_buildClaim_eq_ep1StatementWith

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimParity.serializeClaims_buildClaim_blake3_eq_ep1Statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serializeClaims_buildClaim_blake3_eq_ep1Statement

end Ix.Cert.MultiStark.Ep1ClaimParity
