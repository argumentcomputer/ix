import Ix.IxVM.ClaimsBytes
import Ix.Aggr.Protocol
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import CryptixProofs.CertiFRI.P3.Goldilocks
import Ix.Cert.IxVMBridge.Digest
import Ix.Cert.MultiStark.FieldModel

set_option autoImplicit false

/-! # The claims bytes `ix verify` passes for an IxVM claim proof

`ix verify` checks an IxVM proof of `claim` against the claims bytes
`Ix.Cli.FormalAiur.ixvmClaimsBytes index claim`: the Aiur claim of `verify_claim` (entry index
`index`) on the packed BLAKE3 digest of the claim's bytes, serialized by
`MultiStark.serializeClaims`. The verifier decodes claims bytes with CertiFRI's
`Wire.decodeClaims`. This file proves that these bytes decode to exactly one claim, whose words
read in `Fp` are the function channel `1`, the index and the sixteen words of
`IxVM.Refinement.packDigest` of the 512-bit `B2M16` digest (`claimsFor_ixvmClaimsBytes`).

* `serializeClaims_data`: `serializeClaims` writes the bincode encoding `Wire.encClaims` of the
  same words.
* `Digest8` / `claimFp8` / `ClaimsFor8`: frozen legacy 8-word (`v6`) aliases preserved for
  retired `v6` outer-compression circuits (`CompiledPackage`, `MultiStarkPrograms`,
  `OuterSourceSound`).
* `Digest16` / `claimFp` / `ClaimsFor`: active 16-word (`512-bit B2M16` / `v7`) claim of
  `verify_claim(d)` (18 words total) and the statement that claims bytes decode to it.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)

/-- Frozen legacy 8-word (`v6`) packed digest (`Fin 8 → Fp`), preserved for retired `v6`
outer-compression circuits. -/
abbrev Digest8 := IxVM.Refinement.Digest8

/-- Active 16-word (`512-bit B2M16` / `v7`) digest argument of `verify_claim`: sixteen field
elements covering all 64 bytes of an `Address`. -/
abbrev Digest16 := IxVM.Refinement.Digest16

/-- The active 18-word public claim of `verify_claim` (entry index `idx`) on the 16-word digest
`d`, as a base-field message: the function channel `1`, the index, the sixteen words of `d`, no
output words. -/
def claimFp (idx : ℕ) (d : Digest16) : List Fp :=
  (1 : Fp) :: (idx : Fp) :: List.ofFn d

/-- Legacy 10-word (`v6`) public claim of `verify_claim` (entry index `idx`) on an 8-word digest
`d`, preserved for retired `v6` outer circuits. -/
def claimFp8 (idx : ℕ) (d : Digest8) : List Fp :=
  (1 : Fp) :: (idx : Fp) :: List.ofFn d

/-- The claims bytes `claimsBytes` decode to the single 18-word claim of `verify_claim` on `d`. -/
def ClaimsFor (idx : ℕ) (d : Digest16) (claimsBytes : ByteArray) : Prop :=
  ∃ c : Array Goldilocks, Wire.decodeClaims claimsBytes = some #[c] ∧
    c.toList.map Ix.Cert.MultiStark.baseToFp = claimFp idx d

/-- Legacy (`v6`) predicate that `claimsBytes` decode to the single 10-word claim on `d`. -/
def ClaimsFor8 (idx : ℕ) (d : Digest8) (claimsBytes : ByteArray) : Prop :=
  ∃ c : Array Goldilocks, Wire.decodeClaims claimsBytes = some #[c] ∧
    c.toList.map Ix.Cert.MultiStark.baseToFp = claimFp8 idx d

/-- A single serialized claim cannot satisfy both the legacy eight-limb ABI and the
full sixteen-limb ABI, even if the entry indices differ or all upper limbs are zero. -/
theorem claimsFor8_disjoint_claimsFor {legacyIdx idx : ℕ} {legacy : Digest8} {d : Digest16}
    {bytes : ByteArray} (h8 : ClaimsFor8 legacyIdx legacy bytes) (h16 : ClaimsFor idx d bytes) :
    False := by
  obtain ⟨c8, hdec8, hw8⟩ := h8
  obtain ⟨c16, hdec16, hw16⟩ := h16
  have heq : c8 = c16 := by simpa using hdec8.symm.trans hdec16
  subst c16
  have hlen := congrArg List.length (hw8.symm.trans hw16)
  simp [claimFp8, claimFp] at hlen

/-- An Aiur field element as a CertiFRI Goldilocks element (both are the canonical
representative below `p`). -/
def gToGoldilocks (g : Aiur.G) : Goldilocks := ⟨g.val, g.property⟩

theorem encLE_eq (k n : ℕ) :
    encLE k n = (List.range k).map fun i => UInt8.ofNat (n >>> (8 * i) % 256) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [encLE, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply UInt8.toNat_inj.mp; simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.shiftRight_eq_div_pow]
      congr 2
      rw [Nat.div_div_eq_div_mul, show (2:ℕ) ^ (8 * i.succ) = 256 * 2 ^ (8 * i) by
        rw [Nat.mul_succ, Nat.pow_add]; ring]

/-- **`serializeClaims` writes the bincode claims encoding** of the same words. -/
theorem serializeClaims_data (cs : Array (Array Aiur.G)) :
    (MultiStark.serializeClaims cs).data.toList = encClaims (cs.map fun c => c.map gToGoldilocks) := by
  simp [MultiStark.serializeClaims, encClaims, encVec, encMany, encU64, encFelt, encLE_eq,
    MultiStark.u64le, List.flatMap, Array.toList_flatten, Function.comp_def, List.map_map,
    Array.toList_map, gToGoldilocks]

theorem decodeClaims_serializeClaims (cs : Array (Array Aiur.G))
    (h : ClaimsWireOk (cs.map fun c => c.map gToGoldilocks)) :
    decodeClaims (MultiStark.serializeClaims cs) = some (cs.map fun c => c.map gToGoldilocks) := by
  have h1 : (MultiStark.serializeClaims cs).data.toList =
      (encodeClaims (cs.map fun c => c.map gToGoldilocks)).data.toList := by
    rw [serializeClaims_data]
    simp [encodeClaims]
  have h2 : decodeClaims (MultiStark.serializeClaims cs) =
      decodeClaims (encodeClaims (cs.map fun c => c.map gToGoldilocks)) := by
    simp only [decodeClaims, Decoder.run, h1]
  rw [h2, decodeClaims_encodeClaims _ h]

/-- `Aiur.G.ofNat n` is `n mod p`. -/
theorem G_ofNat_val (n : ℕ) : (Aiur.G.ofNat n).val.toNat = n % Goldilocks.order := by
  have hp : Aiur.gSize.toNat = Goldilocks.order := by decide
  have hlt : n % Aiur.gSize.toNat < 2 ^ 64 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  unfold Aiur.G.ofNat
  have hv : (n % Aiur.gSize.toNat).toUInt64.toNat = n % Aiur.gSize.toNat := by
    rw [Nat.toUInt64_eq]
    exact UInt64.toNat_ofNat_of_lt' hlt
  have hin : (n % Aiur.gSize.toNat).toUInt64 < Aiur.gSize := by
    rw [UInt64.lt_iff_toNat_lt, hv]; exact Nat.mod_lt _ (by decide)
  dsimp only
  simp only [hin, ↓reduceDIte]
  rw [hv, hp]

theorem toZMod_gToGoldilocks_ofNat (n : ℕ) :
    Ix.Cert.MultiStark.baseToFp (gToGoldilocks (Aiur.G.ofNat n)) = (n : Fp) := by
  simp only [Ix.Cert.MultiStark.baseToFp, Goldilocks.toZMod, gToGoldilocks]
  rw [G_ofNat_val, ZMod.natCast_mod]
  rfl

/-- The host and the circuit model agree on all sixteen little-endian words. -/
theorem packDigestWords_agree (a : Address) :
    ((Aiur.packDigestWords a).toList.map gToGoldilocks).map Ix.Cert.MultiStark.baseToFp =
      List.ofFn (IxVM.Refinement.packDigest a) := by
  have hb : ∀ (bytes : Array UInt8) (k : ℕ), bytes[k]! = bytes.getD k 0 := by
    intro bytes k
    simp only [getElem!_def, Array.getD_eq_getD_getElem?]
    cases bytes[k]? <;> rfl
  apply List.ext_getElem
  · rw [List.length_ofFn]; simp [Aiur.packDigestWords]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [Aiur.packDigestWords, Array.toList_map, List.map_map, List.getElem_map,
      Array.toList_range, List.getElem_range, Function.comp_apply,
      toZMod_gToGoldilocks_ofNat, IxVM.Refinement.packDigest, hb]

/-- The public words are determined by the supplied address alone. -/
theorem claimsFor_address (idx : ℕ) (a : Address) :
    ClaimsFor idx (IxVM.Refinement.packDigest a)
      (MultiStark.serializeClaims #[Aiur.buildClaim idx (Ix.IxVM.PackedDigest.packedDigestKey a) #[]]) := by
  have hpacked : ∀ x : Address, Ix.IxVM.PackedDigest.packedDigestKey x = Aiur.packDigestWords x :=
    fun _ => rfl
  refine ⟨(Aiur.buildClaim idx (Ix.IxVM.PackedDigest.packedDigestKey a) #[]).map gToGoldilocks, ?_, ?_⟩
  · rw [decodeClaims_serializeClaims]
    · simp
    · refine ⟨by simp, fun c hc => ?_⟩
      simp only [Array.map_singleton, Array.mem_singleton] at hc
      subst hc
      simp [Aiur.buildClaim, hpacked, Aiur.packDigestWords]
  · have hkey := packDigestWords_agree a
    rw [hpacked]
    simp only [Aiur.buildClaim, Array.append_empty, Array.toList_map, Array.toList_append,
      claimFp, Aiur.functionChannel, List.map_append]
    simp only [List.map_map] at hkey
    simp [toZMod_gToGoldilocks_ofNat, hkey, List.cons_append]

/-- **The claims bytes of `ix verify` for an IxVM claim proof** decode to the single claim of
`verify_claim` on `packDigest` of the claim's digest. -/
theorem claimsFor_ixvmClaimsBytes (idx : ℕ) (claim : Ix.Claim) :
    ClaimsFor idx (IxVM.Refinement.packDigest (Address.blake3 (Ix.Claim.ser claim)))
      (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) :=
  claimsFor_address idx (Address.blake3 (Ix.Claim.ser claim))

/-- The exact public message consumed by `AggregationV7::aggr_checked_child_digest` for
a recursive child. The allowed digest occupies words 2–17 and the output words 18–33. -/
def aggrClaimFp (idx : ℕ) (allowed out : Digest16) : List Fp :=
  (1 : Fp) :: (idx : Fp) :: (List.ofFn allowed ++ List.ofFn out)

theorem aggrClaimFp_layout (idx : ℕ) (allowed out : Digest16) :
    (aggrClaimFp idx allowed out).length = 34 ∧
    ((aggrClaimFp idx allowed out).drop 2).take 16 = List.ofFn allowed ∧
    (aggrClaimFp idx allowed out).drop 18 = List.ofFn out := by
  simp [aggrClaimFp]

/-- Both address arguments use all sixteen words, independently of the hash implementation. -/
theorem aggrClaimsFor_addresses (idx : ℕ) (allowed out : Address) :
    ∃ c : Array Goldilocks, Wire.decodeClaims (MultiStark.serializeClaims
      #[Aiur.buildClaim idx (Aiur.packDigestWords allowed ++ Aiur.packDigestWords out) #[]]) = some #[c] ∧
      c.toList.map Ix.Cert.MultiStark.baseToFp =
        aggrClaimFp idx (IxVM.Refinement.packDigest allowed)
          (IxVM.Refinement.packDigest out) := by
  refine ⟨(Aiur.buildClaim idx (Aiur.packDigestWords allowed ++ Aiur.packDigestWords out) #[]).map gToGoldilocks, ?_, ?_⟩
  · rw [decodeClaims_serializeClaims]
    · simp
    · refine ⟨by simp, fun c hc => ?_⟩
      simp only [Array.map_singleton, Array.mem_singleton] at hc
      subst hc
      simp [Aiur.buildClaim, Aiur.packDigestWords]
  · have ha := packDigestWords_agree allowed
    have ho := packDigestWords_agree out
    simp only [List.map_map] at ha ho
    simp [Aiur.buildClaim, aggrClaimFp,
      Aiur.functionChannel, toZMod_gToGoldilocks_ofNat, ha, ho]

/-- The actual v7 host statement decodes to one claim carrying both full commitments. -/
theorem aggrClaimsFor_pubInput (idx : ℕ) (allowed out : ByteArray) :
    ∃ c : Array Goldilocks, Wire.decodeClaims (MultiStark.serializeClaims
      #[Aiur.buildClaim idx (Aggr.pubInput allowed out) #[]]) = some #[c] ∧
      c.toList.map Ix.Cert.MultiStark.baseToFp =
        aggrClaimFp idx (IxVM.Refinement.packDigest (Address.b2m16 allowed))
          (IxVM.Refinement.packDigest (Address.b2m16 out)) :=
  aggrClaimsFor_addresses idx (Address.b2m16 allowed) (Address.b2m16 out)

/-- Equal host IxVM claims bind all 64 bytes of the claim digest. -/
theorem ixvmClaimsBytes_digest_eq {idx : ℕ} {a b : Ix.Claim}
    (h : Ix.Cli.FormalAiur.ixvmClaimsBytes idx a = Ix.Cli.FormalAiur.ixvmClaimsBytes idx b) :
    Address.b2m16 (Ix.Claim.ser a) = Address.b2m16 (Ix.Claim.ser b) := by
  obtain ⟨ca, ha, hca⟩ := claimsFor_ixvmClaimsBytes idx a
  obtain ⟨cb, hb, hcb⟩ := claimsFor_ixvmClaimsBytes idx b
  rw [h, hb] at ha
  have heq : cb = ca := by simpa using ha
  subst cb
  apply IxVM.Refinement.packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _)
  apply List.ofFn_injective
  exact List.cons.inj (List.cons.inj (hca.symm.trans hcb)).2 |>.2

/-- Equal host aggregation claims bind both 64-byte digests, including every high limb. -/
theorem aggrClaims_digest_eq {idx : ℕ} {a b x y : ByteArray}
    (h : MultiStark.serializeClaims #[Aiur.buildClaim idx (Aggr.pubInput a x) #[]] =
      MultiStark.serializeClaims #[Aiur.buildClaim idx (Aggr.pubInput b y) #[]]) :
    Address.b2m16 a = Address.b2m16 b ∧ Address.b2m16 x = Address.b2m16 y := by
  obtain ⟨ca, ha, hca⟩ := aggrClaimsFor_pubInput idx a x
  obtain ⟨cb, hb, hcb⟩ := aggrClaimsFor_pubInput idx b y
  rw [h, hb] at ha
  have heq : cb = ca := by simpa using ha
  subst cb
  have hh := hca.symm.trans hcb
  constructor
  · apply IxVM.Refinement.packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _)
    apply List.ofFn_injective
    exact (aggrClaimFp_layout idx _ _).2.1.symm.trans
      ((congrArg (fun ws => (ws.drop 2).take 16) hh).trans (aggrClaimFp_layout idx _ _).2.1)
  · apply IxVM.Refinement.packDigest_inj (Address.b2m16Pure_size _) (Address.b2m16Pure_size _)
    apply List.ofFn_injective
    exact (aggrClaimFp_layout idx _ _).2.2.symm.trans
      ((congrArg (fun ws => ws.drop 18) hh).trans (aggrClaimFp_layout idx _ _).2.2)

end Ix.Cert.IxVMBridge
