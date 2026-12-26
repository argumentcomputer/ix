import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.Blake3Parity
import Ix.Cert.ProgramBridge.ShrinkerVk
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import Ix.Aggr.Protocol
import Ix.MultiStark.Wire
import Ix.Address.Pure

/-! # Endpoint 1 Claim Wire-Format & Pure-BLAKE3 Equivalence (`Ix.Cert.MultiStark.Ep1ClaimWire`)

Proof-only bridge connecting the Mathlib-free, IxCC-compilable specification in
`Ix.Cert.MultiStark.Ep1Claim` (`ep1Allowed`, `ep1StatementWith`, `ep1Statement`, `ep1OuterClaims`)
to the host wire encoders, `Blake3.Pure`, `Address.blake3Pure`, and `OuterCompact`'s outer-claim
validator:

1. **Identity blob (`allowedOfDigests_eq_ep1Allowed`):** `_root_.Aggr.allowedOfDigests` on the
   pinned `ixvm-c` and `aggregation-c` digests at entry indices `(0, 0)` equals `ep1Allowed`.
2. **Host statement encoder (`statementBytesForRaw_eq_ep1StatementWith`,
   `statementBytesForRaw_pinned_eq_ep1StatementWith`,
   `statementBytesForRaw_addressBlake3_eq_ep1StatementWith`):** `_root_.MultiStark.serializeClaims`
   applied to `#[_root_.Aiur.buildClaim aggrIdx (digestGsWith h allowed ++ digestGsWith h claimBytes) #[]]`
   equals `ep1StatementWith h allowed aggrIdx claimBytes` for every hash function
   `h : ByteArray → ByteArray` and every canonical `aggrIdx < Goldilocks.order`. This matches the
   exact body of `Ix.Cli.FormalAggregate.VerifyContext.statementBytesForRaw`
   (`Ix/Cli/FormalAggregate.lean:163-166`) — namely
   `MultiStark.serializeClaims #[Aiur.buildClaim ctx.aggr.index (Aggr.pubInput ctx.allowed outClaimBytes) #[]]` —
   without importing `Ix.Cli.FormalAggregate` (keeping `Ix.Cert.MultiStark.*` free of `Ix.Cli`
   dependencies) and without pulling in `Blake3.HasherOps.hash._native.native_decide.ax_1` from
   `Ix/MultiStark/Wire.lean:29` (`MultiStark.digestGs` currently calls `Blake3.Rust.hash` directly
   instead of `Address.blake3`, see `Ix/Address.lean:14-46`).
3. **Pure-BLAKE3 parity (`ep1Statement_pure_eq`, `ep1Statement_addressPure_eq`,
   `ep1StatementWith_blake3_eq_pure`, `ep1OuterClaims_pure_eq`):** `ep1Statement` and
   `ep1StatementWith Cryptix.CertiFRI.P3.blake3` equal `ep1StatementWith` at
   `fun bs => (Blake3.Pure.hash bs).val` (definitionally `fun bs => (_root_.Address.blake3Pure bs).hash`),
   via `Ix.Cert.MultiStark.blake3_eq_pure`.
4. **Outer-claim codec & `OuterCompact` (`decodeClaims_serializeSingleClaimWords`,
   `encodeClaims_of_decodeClaims`, `ep1OuterClaims_eq_outerCompact`,
   `outerClaimOkWideWithEntry_iff_eq_ep1OuterClaims`):** `serializeSingleClaimWords` and
   `Cryptix.CertiFRI.P3.Wire.decodeClaims` round-trip strictly on canonical words, and
   `OuterCompact.outerClaimOkWideWithEntry 0 claims pinnedAggrCVkDigest.toBytes (blake3 (ep1Statement claimBytes))`
   accepts `claims` if and only if `claims = ep1OuterClaims claimBytes` (with `ep1RecursionEntryIndex = 0`
   matching `Ix.Cert.ProgramBridge.recursionEntryIndex`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1Claim

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact

section Helpers

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private theorem serializeSingleClaimWords_eq_u64le (words : List Nat) :
    serializeSingleClaimWords words =
      words.foldl (fun acc w => acc ++ u64leBytes w) (u64leBytes 1 ++ u64leBytes words.length) :=
  rfl

private theorem foldl_append_u64leBytes_toList (ws : List Nat) (init : ByteArray) :
    (ws.foldl (fun acc w => acc ++ u64leBytes w) init).data.toList =
      init.data.toList ++ (ws.map (fun w => (u64leBytes w).data.toList)).flatten := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, ByteArray.toList_data_append, List.map_cons,
      List.flatten_cons, List.append_assoc]

private theorem aiurG_ofNat_val (n : Nat) :
    (_root_.Aiur.G.ofNat n).val.toNat = n % Goldilocks.order := by
  have hp : _root_.Aiur.gSize.toNat = Goldilocks.order := by decide
  have hlt : n % _root_.Aiur.gSize.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  unfold _root_.Aiur.G.ofNat
  have hv : (n % _root_.Aiur.gSize.toNat).toUInt64.toNat = n % _root_.Aiur.gSize.toNat := by
    rw [Nat.toUInt64_eq]
    exact UInt64.toNat_ofNat_of_lt' hlt
  have hin : (n % _root_.Aiur.gSize.toNat).toUInt64 < _root_.Aiur.gSize := by
    rw [UInt64.lt_iff_toNat_lt, hv]
    exact Nat.mod_lt _ (by decide)
  dsimp only
  simp only [hin, ↓reduceDIte]
  rw [hv, hp]

private theorem goldilocks_ofNat_val (n : Nat) :
    (Goldilocks.ofNat n).val.toNat = n % Goldilocks.order := by
  have hlt : n % Goldilocks.order < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  unfold Goldilocks.ofNat Goldilocks.ofUInt64
  have hv : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order := by
    rw [Nat.toUInt64_eq]
    exact UInt64.toNat_ofNat_of_lt' hlt
  have hin : (n % Goldilocks.order).toUInt64 < 0xFFFFFFFF00000001 := by
    rw [UInt64.lt_iff_toNat_lt, hv]
    exact Nat.mod_lt _ (by decide)
  simp only [hin, ↓reduceDIte, hv]

private theorem goldilocks_ofNat_toNat (a : Goldilocks) :
    Goldilocks.ofNat a.val.toNat = a := by
  apply Goldilocks.ext
  apply UInt64.toNat_inj.mp
  rw [goldilocks_ofNat_val, Nat.mod_eq_of_lt (show a.val.toNat < Goldilocks.order from a.toNat_lt_order)]

private theorem zero_lt_order : 0 < Goldilocks.order := by decide

private theorem one_lt_order : 1 < Goldilocks.order := by decide

private theorem encLE_eq_range (k n : Nat) :
    encLE k n = (List.range k).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [encLE, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.shiftRight_eq_div_pow]
      congr 2
      rw [Nat.div_div_eq_div_mul]
      have hpow : 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hpow]

private theorem u64leBytes_toList_eq_encU64 (n : Nat) :
    (u64leBytes n).data.toList = encU64 n := by
  rw [encU64, encLE_eq_range]
  simp [u64leBytes]

private theorem uLEAux_sound : ∀ (k : Nat) (bs : List UInt8) (n : Nat) (rest : List UInt8),
    uLEAux k bs = some (n, rest) → bs = encLE k n ++ rest
  | 0, bs, n, rest, h => by
    simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | _ + 1, [], _, _, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, rest, h => by
    unfold uLEAux at h
    cases hu : uLEAux k bs with
    | none => rw [hu] at h; cases h
    | some p =>
      rcases p with ⟨m, r⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hb : b.toNat < 256 := b.toNat_lt
      have hlow : UInt8.ofNat (b.toNat + 256 * m) = b := by
        apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_ofNat']
        omega
      have hhi : (b.toNat + 256 * m) / 256 = m := by omega
      rw [encLE, hlow, hhi, List.cons_append, ← uLEAux_sound k bs m r hu]

private theorem felt_sound {bs rest : List UInt8} {a : Goldilocks}
    (h : felt bs = some (a, rest)) : bs = encFelt a ++ rest := by
  unfold felt u64 uLE at h
  simp only [bind, Decoder.bind] at h
  cases hu : uLEAux 8 bs with
  | none => rw [hu] at h; cases h
  | some p =>
    rcases p with ⟨n, r⟩
    rw [hu] at h
    dsimp only [feltOfNat?, Goldilocks.ofCanonical?] at h
    by_cases hlt : n < Goldilocks.order
    · simp only [hlt, ↓reduceIte] at h
      by_cases hcan : UInt64.ofNat n < 0xFFFFFFFF00000001
      · simp only [hcan, ↓reduceDIte] at h
        cases h
        have hlt64 : n < 2 ^ 64 := Nat.lt_trans hlt (by decide)
        have hval : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hlt64
        simpa only [encFelt, encU64, hval] using uLEAux_sound 8 bs n rest hu
      · simp only [hcan, ↓reduceDIte] at h; cases h
    · simp only [hlt, ↓reduceIte] at h; cases h

private theorem manyAux_sound {α : Type} {p : Decoder α} {enc : α → List UInt8}
    (hp : ∀ {bs rest a}, p bs = some (a, rest) → bs = enc a ++ rest) :
    ∀ (k : Nat) (acc : Array α) (bs : List UInt8) (res : Array α) (rest : List UInt8),
      manyAux p k acc bs = some (res, rest) →
      ∃ tail : List α, res = acc ++ tail.toArray ∧ tail.length = k ∧ bs = tail.flatMap enc ++ rest
  | 0, acc, bs, res, rest, h => by
    simp only [manyAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, rfl, rfl⟩
  | k + 1, acc, bs, res, rest, h => by
    unfold manyAux at h
    cases hx : p bs with
    | none => rw [hx] at h; cases h
    | some q =>
      rcases q with ⟨a, r⟩
      rw [hx] at h
      obtain ⟨tail, hres, hlen, hr⟩ := manyAux_sound hp k (acc.push a) r res rest h
      refine ⟨a :: tail, ?_, by simp [hlen], ?_⟩
      · apply Array.toList_inj.mp
        simpa [Array.toList_push, List.append_assoc] using congrArg Array.toList hres
      · rw [hp hx, hr, List.flatMap_cons, List.append_assoc]

private theorem vec_sound {α : Type} {p : Decoder α} {enc : α → List UInt8}
    (hp : ∀ {bs rest a}, p bs = some (a, rest) → bs = enc a ++ rest)
    {bs rest : List UInt8} {xs : Array α} (h : vec p bs = some (xs, rest)) :
    bs = encVec enc xs ++ rest := by
  unfold vec u64 many uLE at h
  simp only [bind, Decoder.bind] at h
  cases hu : uLEAux 8 bs with
  | none => rw [hu] at h; cases h
  | some q =>
    rcases q with ⟨n, r⟩
    rw [hu] at h
    dsimp only at h
    obtain ⟨tail, hres, hlen, hr⟩ := manyAux_sound hp n #[] r xs rest h
    have hxs : xs = tail.toArray := by simpa using hres
    subst hxs
    subst hlen
    rw [uLEAux_sound 8 bs tail.length r hu, hr, ← List.append_assoc]
    rfl

private theorem list_map_id_of {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_id_of fun y hy => h y (List.mem_cons_of_mem x hy)]

end Helpers

/-! ## Section 1: Identity Blob Equivalence -/

/-- `Aggr.allowedOfDigests` on arbitrary digest blobs and entry indices matches the `ByteArray`
concatenation layout of `Ep1Claim.ep1Allowed`. -/
theorem allowedOfDigests_eq (ixvmDigest : ByteArray) (verifyClaimIdx : Nat)
    (selfDigest : ByteArray) (aggrIdx : Nat) :
    _root_.Aggr.allowedOfDigests ixvmDigest verifyClaimIdx selfDigest aggrIdx =
      ixvmDigest ++ u64leBytes verifyClaimIdx ++ selfDigest ++ u64leBytes aggrIdx := by
  apply byteArray_ext_toList
  have hr : Array.range 8 = (List.range 8).toArray := by decide
  simp only [_root_.Aggr.allowedOfDigests, u64leBytes, _root_.MultiStark.u64le, hr,
    ByteArray.toList_data_append, Array.toList_append, List.append_assoc]

/-- `Aggr.allowedOfDigests` on the pinned 64-byte `B2M16` `ixvm-c` and `aggregation-c`
verifying-key digests and entry indices (`0`, `0`) equals `Ep1Claim.ep1Allowed`. -/
theorem allowedOfDigests_eq_ep1Allowed :
    _root_.Aggr.allowedOfDigests
        (digest64Bytes pinnedIxvmCVkB2m16) 0
        (digest64Bytes pinnedAggrCVkB2m16) 0 =
      ep1Allowed :=
  allowedOfDigests_eq (digest64Bytes pinnedIxvmCVkB2m16) 0 (digest64Bytes pinnedAggrCVkB2m16) 0

/-! ## Section 2: Host `serializeClaims` / `buildClaim` / `pubInput` Equivalence -/

/-- `MultiStark.digestGs` parameterized over an arbitrary hash function `h : ByteArray → ByteArray`
(at `h := fun bs => (Address.blake3 bs).hash`, the axiom-clean Rust BLAKE3 equivalent of
`MultiStark.digestGs`, which invokes `Blake3.Rust.hash` at `Ix/MultiStark/Wire.lean:29`). -/
def digestGsWith (h : ByteArray → ByteArray) (bytes : ByteArray) : Array _root_.Aiur.G :=
  let d := (h bytes).data
  (Array.range 8).map fun i =>
    .ofNat (d[4 * i]!.toNat + 256 * d[4 * i + 1]!.toNat
      + 65536 * d[4 * i + 2]!.toNat + 16777216 * d[4 * i + 3]!.toNat)

/-- Unpacking the canonical `Nat` values of `digestGsWith h bytes` yields `digestWords (h bytes)`. -/
theorem digestGsWith_toNat (h : ByteArray → ByteArray) (bytes : ByteArray) :
    (digestGsWith h bytes).toList.map (fun g => g.val.toNat) = digestWords (h bytes) := by
  unfold digestGsWith digestWords
  rw [Array.toList_map, Array.toList_range, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, aiurG_ofNat_val]
  have hb : ∀ k, (h bytes).data[k]! = (h bytes).get! k := fun _ => rfl
  rw [hb, hb, hb, hb]
  set b0 := ((h bytes).get! (4 * i)).toNat
  set b1 := ((h bytes).get! (4 * i + 1)).toNat
  set b2 := ((h bytes).get! (4 * i + 2)).toNat
  set b3 := ((h bytes).get! (4 * i + 3)).toNat
  have h0 : b0 < 256 := ((h bytes).get! (4 * i)).toNat_lt
  have h1 : b1 < 256 := ((h bytes).get! (4 * i + 1)).toNat_lt
  have h2 : b2 < 256 := ((h bytes).get! (4 * i + 2)).toNat_lt
  have h3 : b3 < 256 := ((h bytes).get! (4 * i + 3)).toNat_lt
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  change (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) % Goldilocks.order =
    (((0 * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `MultiStark.serializeClaims` on a singleton claim `#[c]` equals
`OuterCompact.serializeSingleClaimWords` on `c`'s canonical `Nat` word values. -/
theorem serializeClaims_singleton_eq (c : Array _root_.Aiur.G) :
    _root_.MultiStark.serializeClaims #[c] =
      serializeSingleClaimWords (c.toList.map fun g => g.val.toNat) := by
  apply byteArray_ext_toList
  rw [serializeSingleClaimWords_eq_u64le, foldl_append_u64leBytes_toList,
    ByteArray.toList_data_append]
  simp [_root_.MultiStark.serializeClaims, _root_.MultiStark.u64le, u64leBytes, Function.comp_def]

/-- Congruence for `ep1StatementWith` in its hash function on `allowed` and `claimBytes`. -/
theorem ep1StatementWith_congr {h₁ h₂ : ByteArray → ByteArray}
    {allowed claimBytes : ByteArray} {aggrIdx : Nat}
    (hAllowed : h₁ allowed = h₂ allowed)
    (hClaim : h₁ claimBytes = h₂ claimBytes) :
    ep1StatementWith h₁ allowed aggrIdx claimBytes =
      ep1StatementWith h₂ allowed aggrIdx claimBytes := by
  unfold ep1StatementWith
  rw [hAllowed, hClaim]

/-- Wire-format equivalence for the host statement builder
`MultiStark.serializeClaims #[Aiur.buildClaim aggrIdx (digestGsWith h allowed ++ digestGsWith h outClaimBytes) #[]]`
(the layout of `Ix.Cli.FormalAggregate.VerifyContext.statementBytesForRaw` at
`Ix/Cli/FormalAggregate.lean:163-166`, parameterized over any hash `h : ByteArray → ByteArray`):
for every canonical `aggrIdx < Goldilocks.order`, `allowed`, and `outClaimBytes`, it equals
`Ep1Claim.ep1StatementWith h allowed aggrIdx outClaimBytes`. -/
theorem statementBytesForRaw_eq_ep1StatementWith
    (h : ByteArray → ByteArray) (allowed outClaimBytes : ByteArray) (aggrIdx : Nat)
    (hIdx : aggrIdx < Goldilocks.order) :
    _root_.MultiStark.serializeClaims
        #[_root_.Aiur.buildClaim aggrIdx
            (digestGsWith h allowed ++ digestGsWith h outClaimBytes) #[]] =
      ep1StatementWith h allowed aggrIdx outClaimBytes := by
  rw [serializeClaims_singleton_eq]
  unfold ep1StatementWith _root_.Aiur.buildClaim _root_.Aiur.functionChannel
  simp only [Array.append_empty, Array.toList_append, List.map_append,
    List.map_cons, List.map_nil, aiurG_ofNat_val,
    Nat.mod_eq_of_lt one_lt_order, Nat.mod_eq_of_lt hIdx,
    digestGsWith_toNat, List.append_assoc]

/-- Specialization of `statementBytesForRaw_eq_ep1StatementWith` at `Address.blake3` (the
`native_decide`-free Rust BLAKE3 wrapper of `Ix/Address.lean:45`). -/
theorem statementBytesForRaw_addressBlake3_eq_ep1StatementWith
    (allowed outClaimBytes : ByteArray) (aggrIdx : Nat)
    (hIdx : aggrIdx < Goldilocks.order) :
    _root_.MultiStark.serializeClaims
        #[_root_.Aiur.buildClaim aggrIdx
            (digestGsWith (fun bs => (_root_.Address.blake3 bs).hash) allowed ++
              digestGsWith (fun bs => (_root_.Address.blake3 bs).hash) outClaimBytes) #[]] =
      ep1StatementWith (fun bs => (_root_.Address.blake3 bs).hash) allowed aggrIdx outClaimBytes :=
  statementBytesForRaw_eq_ep1StatementWith
    (fun bs => (_root_.Address.blake3 bs).hash) allowed outClaimBytes aggrIdx hIdx

/-- Pinned specialization of `statementBytesForRaw_eq_ep1StatementWith` at the pinned 144-byte
`ixvm-c` / `aggregation-c` identity blob and aggregation entry index `0`, for any hash function
`h : ByteArray → ByteArray`. -/
theorem statementBytesForRaw_pinned_eq_ep1StatementWith
    (h : ByteArray → ByteArray) (outClaimBytes : ByteArray) :
    _root_.MultiStark.serializeClaims
        #[_root_.Aiur.buildClaim 0
            (digestGsWith h
                (_root_.Aggr.allowedOfDigests
                  (digest64Bytes pinnedIxvmCVkB2m16) 0
                  (digest64Bytes pinnedAggrCVkB2m16) 0) ++
              digestGsWith h outClaimBytes)
            #[]] =
      ep1StatementWith h ep1Allowed pinnedAggrCEntry outClaimBytes := by
  rw [allowedOfDigests_eq_ep1Allowed]
  exact statementBytesForRaw_eq_ep1StatementWith h ep1Allowed outClaimBytes pinnedAggrCEntry
    zero_lt_order

/-! ## Section 3: Pure-`B2M16` & Pure-BLAKE3 Parity (`Address.b2m16Pure` / `Blake3.Pure.hash`) -/

/-- `Cryptix.CertiFRI.P3.blake3` equals `(Blake3.Pure.hash bs).val` on every `ByteArray`. -/
theorem blake3_eq_pure_hash_val (bs : ByteArray) :
    Cryptix.CertiFRI.P3.blake3 bs = (Blake3.Pure.hash bs).val :=
  Ix.Cert.MultiStark.blake3_eq_pure bs

/-- `Cryptix.CertiFRI.P3.blake3` equals `(AddressV05.blake3Pure bs).hash` on every `ByteArray`. -/
theorem blake3_eq_addressPure_hash (bs : ByteArray) :
    Cryptix.CertiFRI.P3.blake3 bs = (_root_.AddressV05.blake3Pure bs).hash :=
  blake3_eq_pure_hash_val bs

/-- `ep1StatementWith` at `Cryptix.CertiFRI.P3.blake3` equals `ep1StatementWith` at
`fun bs => (Blake3.Pure.hash bs).val` for arbitrary `allowed`, `aggrIdx`, and `claimBytes`. -/
theorem ep1StatementWith_blake3_eq_pure (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) :
    ep1StatementWith Cryptix.CertiFRI.P3.blake3 allowed aggrIdx claimBytes =
      ep1StatementWith (fun bs => (Blake3.Pure.hash bs).val) allowed aggrIdx claimBytes :=
  ep1StatementWith_congr (blake3_eq_pure_hash_val allowed) (blake3_eq_pure_hash_val claimBytes)

/-- `Ep1Claim.ep1Statement claimBytes` equals `ep1StatementWith` at
`fun bs => (Cryptix.B2M16.root bs).toBytes` (definitionally `Address.b2m16Pure`). -/
theorem ep1Statement_pure_eq (claimBytes : ByteArray) :
    ep1Statement claimBytes =
      ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash) ep1Allowed pinnedAggrCEntry
        claimBytes :=
  rfl

/-- `Ep1Claim.ep1Statement claimBytes` equals `ep1StatementWith` at
`fun bs => (Address.b2m16Pure bs).hash`. -/
theorem ep1Statement_addressPure_eq (claimBytes : ByteArray) :
    ep1Statement claimBytes =
      ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash)
        ep1Allowed pinnedAggrCEntry claimBytes :=
  rfl

/-- The grounded-compile twin `Ep1Claim.ep1Statement32` equals `ep1StatementWith` at
`fun bs => (Address.b2m16Pure bs).hash`. -/
theorem ep1Statement32_pure_eq (claimBytes : ByteArray) :
    ep1Statement32 claimBytes =
      ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash) ep1Allowed pinnedAggrCEntry
        claimBytes := by
  rw [ep1Statement32_eq, ep1Statement_pure_eq]

/-- Under agreement between `h` and `Address.b2m16Pure` on `ep1Allowed` and `outClaimBytes`,
the pinned host statement serialized with `h` equals `Ep1Claim.ep1Statement outClaimBytes`. -/
theorem statementBytesForRaw_pinned_eq_ep1Statement_of_hash_eq
    (h : ByteArray → ByteArray) (outClaimBytes : ByteArray)
    (hAllowed : h ep1Allowed = (_root_.Address.b2m16Pure ep1Allowed).hash)
    (hClaim : h outClaimBytes = (_root_.Address.b2m16Pure outClaimBytes).hash) :
    _root_.MultiStark.serializeClaims
        #[_root_.Aiur.buildClaim 0
            (digestGsWith h
                (_root_.Aggr.allowedOfDigests
                  (digest64Bytes pinnedIxvmCVkB2m16) 0
                  (digest64Bytes pinnedAggrCVkB2m16) 0) ++
              digestGsWith h outClaimBytes)
            #[]] =
      ep1Statement outClaimBytes := by
  rw [statementBytesForRaw_pinned_eq_ep1StatementWith, ep1Statement_pure_eq]
  exact ep1StatementWith_congr hAllowed hClaim

/-- `Ep1Claim.ep1OuterClaims claimBytes` expressed solely in terms of `Blake3.Pure.hash` (outer v6
`CompressWrap`) over the `B2M16` inner statement (`Address.b2m16Pure`). -/
theorem ep1OuterClaims_pure_eq (claimBytes : ByteArray) :
    ep1OuterClaims claimBytes =
      serializeSingleClaimWords ([1, ep1RecursionEntryIndex]
        ++ digestWords (digestBytes pinnedAggrCVkDigest)
        ++ digestWords (Blake3.Pure.hash
            (ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash)
              ep1Allowed pinnedAggrCEntry claimBytes)).val) := by
  unfold ep1OuterClaims
  rw [blake3_eq_pure_hash_val, ep1Statement_pure_eq]

/-! ## Section 4: `decodeClaims` Round-Trip and `OuterCompact` Equivalence -/

/-- `ep1RecursionEntryIndex` matches `Ix.Cert.ProgramBridge.recursionEntryIndex` (`0`). -/
theorem ep1RecursionEntryIndex_eq :
    ep1RecursionEntryIndex = Ix.Cert.ProgramBridge.recursionEntryIndex := rfl

/-- `OuterCompact.serializeSingleClaimWords` coincides with CertiFRI's `Wire.encodeClaims` on a
single claim of canonical Goldilocks words (`< Goldilocks.order`). -/
theorem serializeSingleClaimWords_eq_encodeClaims (words : List Nat)
    (h : ∀ w ∈ words, w < Goldilocks.order) :
    serializeSingleClaimWords words =
      encodeClaims #[(words.map Goldilocks.ofNat).toArray] := by
  apply byteArray_ext_toList
  rw [serializeSingleClaimWords_eq_u64le, foldl_append_u64leBytes_toList,
    ByteArray.toList_data_append, u64leBytes_toList_eq_encU64, u64leBytes_toList_eq_encU64]
  simp only [encodeClaims, encClaims, encVec, encMany, List.toList_toArray, List.size_toArray,
    List.length_cons, List.length_nil, Nat.zero_add, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_map, List.flatMap_map, List.append_assoc,
    List.append_cancel_left_eq]
  rw [List.flatMap]
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [u64leBytes_toList_eq_encU64, encFelt, goldilocks_ofNat_val, Nat.mod_eq_of_lt (h w hw)]

/-- `Cryptix.CertiFRI.P3.Wire.decodeClaims` inverts `OuterCompact.serializeSingleClaimWords` on every list
of canonical Goldilocks words whose length fits in `u64`. -/
theorem decodeClaims_serializeSingleClaimWords (words : List Nat)
    (hlen : words.length < 2 ^ 64)
    (h : ∀ w ∈ words, w < Goldilocks.order) :
    decodeClaims (serializeSingleClaimWords words) =
      some #[(words.map Goldilocks.ofNat).toArray] := by
  rw [serializeSingleClaimWords_eq_encodeClaims words h]
  apply decodeClaims_encodeClaims
  refine ⟨by simp, fun c hc => ?_⟩
  simp only [Array.mem_singleton] at hc
  subst hc
  simpa using hlen

/-- `Cryptix.CertiFRI.P3.Wire.decodeClaims` is canonical: any byte array it decodes to `cs` is equal to
`encodeClaims cs`. -/
theorem encodeClaims_of_decodeClaims {bs : ByteArray} {cs : Array (Array Goldilocks)}
    (h : decodeClaims bs = some cs) : bs = encodeClaims cs := by
  apply byteArray_ext_toList
  unfold decodeClaims Decoder.run Decoder.runList at h
  cases hc : claims bs.data.toList with
  | none => rw [hc] at h; cases h
  | some p =>
    rcases p with ⟨cs', rest⟩
    rw [hc] at h
    cases rest with
    | cons _ _ => cases h
    | nil =>
      simp only [Option.some.injEq] at h
      subst h
      have hbytes := vec_sound (vec_sound felt_sound) hc
      simpa only [encodeClaims, encClaims, List.append_nil] using hbytes

private theorem outerClaimOkWideWithEntry_eq_some_singleton
    (expectedEntry : Nat) (claims innerVk stmt : ByteArray) (c : Array Goldilocks)
    (hdec : decodeClaims claims = some #[c]) :
    outerClaimOkWideWithEntry expectedEntry claims innerVk stmt =
      (innerVk.size == 32 && stmt.size == 32 &&
        (c.size == 18 &&
          ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
          ((c.getD 1 (Goldilocks.ofNat 0)).val.toNat == expectedEntry) &&
          ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
            digestWords innerVk ++ digestWords stmt)) := by
  unfold outerClaimOkWideWithEntry
  rw [hdec]
  rfl

private theorem outerClaimOk_eq_some_singleton
    (claims innerVk stmt : ByteArray) (c : Array Goldilocks)
    (hdec : decodeClaims claims = some #[c]) :
    outerClaimOk claims innerVk stmt = outerClaimOkWide claims innerVk stmt := by
  unfold outerClaimOk
  rw [hdec]
  rfl

/-- `OuterCompact.outerClaimOkWideWithEntry` accepts `claims` (for a canonical entry index and
32-byte `innerVk`, `stmt` digests) if and only if `claims` is the exact
`serializeSingleClaimWords` encoding `[1, expectedEntry] ++ digestWords innerVk ++ digestWords stmt`. -/
theorem outerClaimOkWideWithEntry_iff_eq_serialize {expectedEntry : Nat}
    {claims innerVk stmt : ByteArray}
    (hEntry : expectedEntry < Goldilocks.order)
    (hVk : innerVk.size = 32) (hStmt : stmt.size = 32) :
    outerClaimOkWideWithEntry expectedEntry claims innerVk stmt = true ↔
      claims = serializeSingleClaimWords
        ([1, expectedEntry] ++ digestWords innerVk ++ digestWords stmt) := by
  set words : List Nat := [1, expectedEntry] ++ digestWords innerVk ++ digestWords stmt
  have hwords_cons : words = 1 :: expectedEntry :: (digestWords innerVk ++ digestWords stmt) := by
    simp [words, List.cons_append]
  have hwords_len : words.length = 18 := by
    simp only [hwords_cons, List.length_cons, List.length_append, digestWords_length]
  have hwords_lt : ∀ w ∈ words, w < Goldilocks.order := by
    intro w hw
    rw [hwords_cons] at hw
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | hw
    · exact one_lt_order
    · exact hEntry
    · exact digestWords_lt_order innerVk hw
    · exact digestWords_lt_order stmt hw
  constructor
  · intro hok
    obtain ⟨-, -, c, hdec, hsz, hc0, hc1, hargs⟩ := outerClaimOkWideWithEntry_spec hok
    have hvals : c.toList.map (fun x => x.val.toNat) = words := by
      cases hl : c.toList with
      | nil => simp [← Array.length_toList, hl] at hsz
      | cons x0 r0 =>
        cases r0 with
        | nil => simp [← Array.length_toList, hl] at hsz
        | cons x1 tail =>
          have h0 : x0.val.toNat = 1 := by
            rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hl] at hc0
            exact hc0
          have h1 : x1.val.toNat = expectedEntry := by
            rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hl] at hc1
            exact hc1
          have htail_len : tail.length = 16 := by
            have : c.toList.length = 18 := by simpa using hsz
            simp [hl] at this
            omega
          have htail : tail.map (fun x => x.val.toNat) =
              digestWords innerVk ++ digestWords stmt := by
            have hex : (c.extract 2 18).toList = tail := by
              rw [Array.toList_extract, hl, List.extract_eq_take_drop]
              simp only [List.drop_succ_cons, List.drop_zero]
              exact List.take_of_length_le (by omega)
            rwa [hex] at hargs
          rw [hwords_cons]
          simp only [List.map_cons, h0, h1, htail]
    have hc_eq : c = (words.map Goldilocks.ofNat).toArray := by
      apply Array.toList_inj.mp
      rw [← hvals, List.toList_toArray, List.map_map]
      exact (list_map_id_of fun x _ => goldilocks_ofNat_toNat x).symm
    rw [encodeClaims_of_decodeClaims hdec, hc_eq,
      serializeSingleClaimWords_eq_encodeClaims words hwords_lt]
  · intro hclaims
    subst hclaims
    have hdec := decodeClaims_serializeSingleClaimWords words (by omega) hwords_lt
    rw [outerClaimOkWideWithEntry_eq_some_singleton _ _ _ _ _ hdec, hVk, hStmt, hwords_cons]
    have hdig : ∀ d : ByteArray,
        (digestWords d).map (fun x => x % Goldilocks.order) = digestWords d := fun d =>
      list_map_id_of fun w hw => Nat.mod_eq_of_lt (digestWords_lt_order d hw)
    simp only [List.map_cons, List.size_toArray, List.length_cons, List.length_map,
      List.length_append, digestWords_length, beq_self_eq_true, Bool.true_and,
      Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.toList_toArray,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      goldilocks_ofNat_val, Nat.mod_eq_of_lt one_lt_order, Nat.mod_eq_of_lt hEntry,
      Array.toList_extract, List.extract_eq_take_drop, List.drop_succ_cons, List.drop_zero,
      List.map_take, List.map_map, Function.comp_def, List.map_append, hdig]
    rw [List.take_of_length_le (by simp [digestWords_length])]
    simp

/-- `Cryptix.CertiFRI.P3.Wire.decodeClaims` recovers the exact 18-word claim of `ep1OuterClaims`. -/
theorem decodeClaims_ep1OuterClaims (claimBytes : ByteArray) :
    decodeClaims (ep1OuterClaims claimBytes) =
      some #[(([1, ep1RecursionEntryIndex]
        ++ digestWords (digestBytes pinnedAggrCVkDigest)
        ++ digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))).map
          Goldilocks.ofNat).toArray] := by
  unfold ep1OuterClaims
  apply decodeClaims_serializeSingleClaimWords
  · simp [digestWords_length]
  · intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | hw
    · exact one_lt_order
    · exact zero_lt_order
    · exact digestWords_lt_order _ hw
    · exact digestWords_lt_order _ hw

/-- `OuterCompact.outerClaimOkWideWithEntry` at `ep1RecursionEntryIndex` (`0`) accepts `claims`
for the pinned `aggregation-c` digest and `blake3 (ep1Statement claimBytes)` if and only if
`claims = ep1OuterClaims claimBytes`. -/
theorem outerClaimOkWideWithEntry_iff_eq_ep1OuterClaims (claimBytes claims : ByteArray) :
    outerClaimOkWideWithEntry ep1RecursionEntryIndex
        claims
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ↔
      claims = ep1OuterClaims claimBytes :=
  outerClaimOkWideWithEntry_iff_eq_serialize zero_lt_order
    pinnedAggrCVkDigest_size
    (digestBytes_size (Cryptix.CertiFRI.P3.Blake3.hash (ep1Statement claimBytes)))

/-- `Ep1Claim.ep1OuterClaims claimBytes` satisfies `OuterCompact.outerClaimOkWideWithEntry` at
entry `ep1RecursionEntryIndex` (`0`) for the pinned `aggregation-c` digest and
`Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)`. -/
theorem ep1OuterClaims_eq_outerCompact (claimBytes : ByteArray) :
    outerClaimOkWideWithEntry ep1RecursionEntryIndex
        (ep1OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true :=
  (outerClaimOkWideWithEntry_iff_eq_ep1OuterClaims claimBytes (ep1OuterClaims claimBytes)).mpr rfl

/-- Pure-`B2M16` / outer-BLAKE3 form of `ep1OuterClaims_eq_outerCompact`. -/
theorem ep1OuterClaims_outerClaimOkWideWithEntry_pure (claimBytes : ByteArray) :
    outerClaimOkWideWithEntry ep1RecursionEntryIndex
        (ep1OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Blake3.Pure.hash
          (ep1StatementWith (fun bs => (_root_.Address.b2m16Pure bs).hash)
            ep1Allowed pinnedAggrCEntry claimBytes)).val = true := by
  have h := ep1OuterClaims_eq_outerCompact claimBytes
  rwa [blake3_eq_pure_hash_val, ep1Statement_pure_eq] at h

/-- `Ep1Claim.ep1OuterClaims claimBytes` satisfies `OuterCompact.outerClaimOkWide`. -/
theorem ep1OuterClaims_outerClaimOkWide (claimBytes : ByteArray) :
    outerClaimOkWide
        (ep1OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true :=
  outerClaimOkWide_of_outerClaimOkWideWithEntry (ep1OuterClaims_eq_outerCompact claimBytes)

/-- `Ep1Claim.ep1OuterClaims claimBytes` satisfies `OuterCompact.outerClaimOk`. -/
theorem ep1OuterClaims_outerClaimOk (claimBytes : ByteArray) :
    outerClaimOk
        (ep1OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true := by
  rw [outerClaimOk_eq_some_singleton _ _ _ _ (decodeClaims_ep1OuterClaims claimBytes)]
  exact ep1OuterClaims_outerClaimOkWide claimBytes

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.allowedOfDigests_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowedOfDigests_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.allowedOfDigests_eq_ep1Allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowedOfDigests_eq_ep1Allowed

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.digestGsWith_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestGsWith_toNat

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.serializeClaims_singleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serializeClaims_singleton_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1StatementWith_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1StatementWith_congr

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.statementBytesForRaw_eq_ep1StatementWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statementBytesForRaw_eq_ep1StatementWith

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.statementBytesForRaw_addressBlake3_eq_ep1StatementWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statementBytesForRaw_addressBlake3_eq_ep1StatementWith

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.statementBytesForRaw_pinned_eq_ep1StatementWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statementBytesForRaw_pinned_eq_ep1StatementWith

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.blake3_eq_pure_hash_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_eq_pure_hash_val

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.blake3_eq_addressPure_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_eq_addressPure_hash

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1StatementWith_blake3_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1StatementWith_blake3_eq_pure

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement_pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement_pure_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement_addressPure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement_addressPure_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement32_pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement32_pure_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.statementBytesForRaw_pinned_eq_ep1Statement_of_hash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statementBytesForRaw_pinned_eq_ep1Statement_of_hash_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_pure_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1RecursionEntryIndex_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ep1RecursionEntryIndex_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.serializeSingleClaimWords_eq_encodeClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms serializeSingleClaimWords_eq_encodeClaims

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.decodeClaims_serializeSingleClaimWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeClaims_serializeSingleClaimWords

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.encodeClaims_of_decodeClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeClaims_of_decodeClaims

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.outerClaimOkWideWithEntry_iff_eq_serialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerClaimOkWideWithEntry_iff_eq_serialize

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.decodeClaims_ep1OuterClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeClaims_ep1OuterClaims

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.outerClaimOkWideWithEntry_iff_eq_ep1OuterClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerClaimOkWideWithEntry_iff_eq_ep1OuterClaims

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_eq_outerCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_eq_outerCompact

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_outerClaimOkWideWithEntry_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_outerClaimOkWideWithEntry_pure

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_outerClaimOkWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_outerClaimOkWide

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_outerClaimOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_outerClaimOk

end Ix.Cert.MultiStark.Ep1Claim
