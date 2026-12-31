import IxCCAiur.IxVM.Fidelity
import IxCCAiur.Compression.AggregateSpec
import Ix.Aggr.TreeOrder
import IxCK.Kernel.SetTheory.FiniteChain

/-! # Tree-Order Multi-Leaf Aggregation Content-Fidelity Core (`IxCCAiur.Compression.AggrFidelityCore`)

Establishes the TCB-disjoint multi-leaf tree-order aggregation content-fidelity core cleanly atop
Wave 11 (`Ix.Aggr.TreeOrder`), the single-leaf fidelity capstone
(`IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity`), and the pure 19-shape aggregation specification
(`IxCCAiur.Compression.AggregateSpec`), with:
- **ZERO** `PartitionChannelConsistent` / `LoadedChannelsAgree`,
- **ZERO** `WellFounded Dep` / `TopoShardOrdered`,
- **ZERO** channel-7 advice hypotheses, and
- **100% TCB-disjointness** (zero direct or transitive `IxVM_A*` imports).

## Structure
1. **Computable `aggrEnv`, `AggrOwnedFidelity`, Concrete `AddrStoredInEnv`, and Single-Step Advance:**
   - `aggrEnv (rs : List LeafRunSpec) : Env .anon := rs.foldl (fun X r => installIdempSpec X r.env.consts.reverse) Env.empty`
   - `kernelLeaves`, `VerifiedLeafEntry`, `VerifiedLeafEntry.claim_hash_eq`,
     `digestWordsOfDigest32Words`, `digest32WordsOfDigestWords`,
     `digestWordsOfDigest32Words_packDigest_blake3HashBytes`,
     `blake3PureWords_eq_digestWordsOfAddress_blake3Pure`,
     `b2m16PureAddr64_lo_eq_digestWordsOfAddress_b2m16Pure`, `claimBytes_unique_in_table`.
   - Concrete, `X.find?`-backed `AddrStoredInEnv rs X a` (provably `False` on `Env.empty`,
     monotone under `EnvExt`, automatically discharged from `LeafSeedStored` + `r.seeds`).
   - `AggrOwnedFidelity`, `AggrStateValid`, `primEnableValidND_of_binding_entry`,
     and `aggr_step_fidelity`.
2. **Tree-Order Fold Capstones (`aggregate_fidelity_of_inorder`, `_stored`, `_stored_VSet`):**
   - Abstract combinators (`aggregate_fidelity_of_inorder`, `_via_treeOrder`, `_VSet`) and
     concrete `AddrStoredInEnv` specializations (`aggregate_fidelity_of_inorder_stored`,
     `aggregate_fidelity_of_inorder_stored_VSet`) eliminating arbitrary `InEnv` / `hSubjStored`.
3. **Bound `AggregatePure.AggrTreeWitness` Leaf Extraction & `verifyAggregateRoot` Fidelity Core:**
   - `extractLeafChildDigest`, `aggrStmtSubjects`, `aggrStmtAssumptions`, `IsCheckEnvAggrTree`,
     `aggrTreeCheckEnvLeaves`, `aggrTreeCheckEnvLeaves_child_uses`,
     `aggrTreeWitness_inorderDischarged`, `AggrTreeLeafEntryBound`, and
     `aggregate_fidelity_verifyAggregateRoot_pure` — extracting the exact left-to-right `CheckEnv`
     leaves directly from `t : AggregatePure.AggrTreeWitness` and `outClaimDigest`, proving
     `_root_.Aggr.InorderDischarged` directly from `verifyAggregateRoot = 1`, binding each leaf
     entry's digest, claim preimage in `tbl`, and seeds, and concluding concrete `AddrStoredInEnv`.
4. **Positive Non-Vacuity Controls & `#guard_msgs in #print axioms` Fences.** -/

set_option autoImplicit false

namespace IxCCAiur.Compression.AggrFidelityCore

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.VerifySemantics IxCCAiur.IxVM.ConditionalSound IxCCAiur.IxVM.PartitionGlue
open IxCCAiur.IxVM.Fidelity

open private
  AggregateSpec.extractRecursiveChildDigest_of_accepted
  AggregateSpec.joinRel_of_canonical_addrSet
  AggregateSpec.structuralJoinRel_of_checks
  AggregateSpec.verifyShapePairFlat_extract
  AggregateSpec.verifyShapePairStructural_extract
  AggregateSpec.verifyShapeDischargeBinding_extract
  AggregateSpec.verifyShapeCrossBinding_extract
  AggregateSpec.verifyShapeDischargeEval_extract
  from IxCCAiur.Compression.AggregateSpec

universe w u v z

/-! ## Section 1: Computable `aggrEnv`, Digest Bridges, Concrete `AddrStoredInEnv`, and Single-Step Advance -/

/-- Exact computable chronological fold of leaf environments into a single glued `Env .anon`
using first-writer-wins `installIdempSpec` in left-to-right leaf order. -/
def aggrEnv (rs : List LeafRunSpec) : Env .anon :=
  rs.foldl (fun X r => installIdempSpec X r.env.consts.reverse) Env.empty

theorem aggrEnv_nil : aggrEnv [] = Env.empty := rfl

theorem aggrEnv_singleton (r : LeafRunSpec) :
    aggrEnv [r] = installIdempSpec Env.empty r.env.consts.reverse := rfl

theorem aggrEnv_append (rs₁ rs₂ : List LeafRunSpec) :
    aggrEnv (rs₁ ++ rs₂) =
      rs₂.foldl (fun X r => installIdempSpec X r.env.consts.reverse) (aggrEnv rs₁) := by
  unfold aggrEnv
  exact List.foldl_append

theorem aggrEnv_snoc (rs : List LeafRunSpec) (r : LeafRunSpec) :
    aggrEnv (rs ++ [r]) = installIdempSpec (aggrEnv rs) r.env.consts.reverse := by
  rw [aggrEnv_append]; rfl

/-- Canonical kernel-leaf ordering placing `.binding` leaves ahead of non-binding leaves
while preserving left-to-right relative order within each group. -/
def kernelLeaves (rs : List LeafRunSpec) : List LeafRunSpec :=
  rs.filter (fun r => r.kind == .binding) ++ rs.filter (fun r => r.kind != .binding)

/-- A single accepted kernel-kind leaf entry certified by 17-argument 512-bit
`IxCCAiur.IxVM.verify` and extracted by computable `Fidelity.leafRun?`. -/
structure VerifiedLeafEntry where
  p     : VerifyParams
  d     : Addr64
  r     : LeafRunSpec
  hver  : verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
            d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1
  hrun  : leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
            d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r
  hKind : let hdr := parseClaimHeader p.claim
    hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding

/-- Every `VerifiedLeafEntry`'s claim bytes hash under 64-byte `b2m16PureAddr64` to its exact
64-byte public digest `e.d` (requiring no set-theoretic model). -/
theorem VerifiedLeafEntry.claim_hash_eq_addr64 (e : VerifiedLeafEntry) :
    b2m16PureAddr64 e.p.claim = e.d := by
  rcases e with ⟨p, d, r, _, hrun, _⟩
  unfold leafRun? at hrun
  rw [addr64OfWords16_eta] at hrun
  cases hrc : p.index.readClaim d with
  | none => rw [hrc] at hrun; exact nomatch hrun
  | some bs =>
    obtain ⟨rfl, hhash⟩ := readClaim_sound hrc
    exact hhash

/-- Every `VerifiedLeafEntry`'s claim bytes hash under 64-byte `b2m16PureAddr64` so its low
8 words (`lo`) equal `e.d.lo` (requiring no set-theoretic model). -/
theorem VerifiedLeafEntry.claim_hash_eq (e : VerifiedLeafEntry) :
    (b2m16PureAddr64 e.p.claim).lo = e.d.lo :=
  congrArg Addr64.lo e.claim_hash_eq_addr64

/-- Exact structural conversion from `StarkWire.Digest32Words` to `IxCCAiur.IxVM.Wire.DigestWords`. -/
def digestWordsOfDigest32Words (d : StarkWire.Digest32Words) : DigestWords :=
  { w0 := d.w0, w1 := d.w1, w2 := d.w2, w3 := d.w3,
    w4 := d.w4, w5 := d.w5, w6 := d.w6, w7 := d.w7 }

/-- Exact structural conversion from `IxCCAiur.IxVM.Wire.DigestWords` to `StarkWire.Digest32Words`. -/
def digest32WordsOfDigestWords (d : DigestWords) : StarkWire.Digest32Words :=
  { w0 := d.w0, w1 := d.w1, w2 := d.w2, w3 := d.w3,
    w4 := d.w4, w5 := d.w5, w6 := d.w6, w7 := d.w7 }

theorem digestWordsOfDigest32Words_ofDigestWords (d : DigestWords) :
    digestWordsOfDigest32Words (digest32WordsOfDigestWords d) = d := by
  cases d; rfl

theorem digest32WordsOfDigestWords_ofDigest32Words (d : StarkWire.Digest32Words) :
    digest32WordsOfDigestWords (digestWordsOfDigest32Words d) = d := by
  cases d; rfl

theorem digestWordsOfDigest32Words_inj {a b : StarkWire.Digest32Words}
    (h : digestWordsOfDigest32Words a = digestWordsOfDigest32Words b) : a = b := by
  have := congrArg digest32WordsOfDigestWords h
  simpa only [digest32WordsOfDigestWords_ofDigest32Words] using this

private theorem validBytes_ofUInt8List : ∀ xs : List UInt8,
    CompressWrapSpec.ValidBytes (CompressWrapSpec.ofUInt8List xs)
  | [] => trivial
  | b :: rest => ⟨b.toNat_lt, validBytes_ofUInt8List rest⟩

private theorem byteListLen_ofUInt8List_sw : ∀ xs : List UInt8,
    StarkWire.byteListLen (CompressWrapSpec.ofUInt8List xs) = xs.length
  | [] => rfl
  | _ :: rest => by
    simp only [CompressWrapSpec.ofUInt8List, StarkWire.byteListLen,
      byteListLen_ofUInt8List_sw rest, List.length_cons]
    omega

private theorem byteListToUInt8List_ofUInt8List_sw : ∀ xs : List UInt8,
    CompressWrapSpec.byteListToUInt8List (CompressWrapSpec.ofUInt8List xs) = xs
  | [] => rfl
  | b :: rest => by
    simp only [CompressWrapSpec.ofUInt8List, CompressWrapSpec.byteListToUInt8List,
      UInt8.ofNat_toNat]
    exact congrArg (b :: ·) (byteListToUInt8List_ofUInt8List_sw rest)

private theorem digestWordsOk_ofCV (cv : Blake3.Pure.CV) :
    WireLift.DigestWordsOk (Blake3Linear.digestWordsOfCV cv) :=
  ⟨cv[0].toNat_lt, cv[1].toNat_lt, cv[2].toNat_lt, cv[3].toNat_lt,
   cv[4].toNat_lt, cv[5].toNat_lt, cv[6].toNat_lt, cv[7].toNat_lt⟩

/-- Exact parity between `StarkWire.packDigest (StarkWire.blake3HashBytes ...)` and
`WireLift.digestWordsOfAddress ⟨(_root_.AddressV05.blake3Pure ba).hash⟩` (32-byte BLAKE3) on
any `ByteArray` of length `≤ 1024 * 2^64`. -/
theorem digestWordsOfDigest32Words_packDigest_blake3HashBytes (ba : ByteArray)
    (hlen : ba.size ≤ 1024 * 2 ^ 64) :
    digestWordsOfDigest32Words
        (StarkWire.packDigest (StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba))) =
      WireLift.digestWordsOfAddress ⟨(_root_.AddressV05.blake3Pure ba).hash⟩ := by
  have hv : CompressWrapSpec.ValidBytes (AggregateSpec.byteArrayToByteList ba) :=
    validBytes_ofUInt8List ba.data.toList
  have hlen' : StarkWire.byteListLen (AggregateSpec.byteArrayToByteList ba) ≤ 1024 * 2 ^ 64 := by
    unfold AggregateSpec.byteArrayToByteList
    rw [byteListLen_ofUInt8List_sw, Array.length_toList]
    exact hlen
  have hpure := CompressWrapSpec.blake3HashBytes_eq_pure hv hlen'
  unfold AggregateSpec.byteArrayToByteList at hpure
  rw [byteListToUInt8List_ofUInt8List_sw] at hpure
  set d := StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba)
  set cv := CompressWrapSpec.digest32ToCV d
  have hbytes : Blake3.Pure.cvBytes cv = Blake3.Pure.digest ba.data.toList := hpure
  have haddr : (⟨(_root_.AddressV05.blake3Pure ba).hash⟩ : _root_.Address) =
      ⟨ByteArray.mk (Blake3.Pure.cvBytes cv).toArray⟩ := by
    unfold _root_.AddressV05.blake3Pure Blake3.Pure.hash
    rw [hbytes]
  rw [haddr]
  unfold WireLift.digestWordsOfAddress byteListOfAddress byteListOfByteArray
  change digestWordsOfDigest32Words (StarkWire.packDigest d) =
    digestWordsOfByteList (byteListOfUInt8List (Blake3.Pure.cvBytes cv).toList)
  rw [← Blake3Linear.digestWordsToByteList_ofCV cv]
  unfold digestWordsOfByteList digestWordsToByteList
  rw [WireLift.parseAddrWords_prependDigestWords (digestWordsOk_ofCV cv) .nil]
  rfl

/-- Exact parity between legacy 32-byte `blake3PureWords bs` and
`WireLift.digestWordsOfAddress ⟨(_root_.AddressV05.blake3Pure (byteArrayOfByteList bs)).hash⟩`
on ALL `ByteList`s (unconditional, no length bound). -/
theorem blake3PureWords_eq_digestWordsOfAddress_blake3Pure (bs : ByteList) :
    blake3PureWords bs =
      WireLift.digestWordsOfAddress
        ⟨(_root_.AddressV05.blake3Pure (byteArrayOfByteList bs)).hash⟩ := by
  have hdig := Blake3Linear.blake3LinearByteList_eq_digest_all bs
  have hok : WireLift.DigestWordsOk (blake3PureWords bs) := by
    unfold blake3PureWords
    rw [Blake3Linear.blake3LinearByteListWords_eq_U8, Blake3Linear.blake3LinearWords_eq_rootCV]
    exact digestWordsOk_ofCV _
  unfold WireLift.digestWordsOfAddress byteListOfAddress byteListOfByteArray
  change blake3PureWords bs =
    digestWordsOfByteList
      (byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList)
  rw [← hdig]
  unfold Blake3Linear.blake3LinearByteList digestWordsOfByteList digestWordsToByteList
  change blake3PureWords bs =
    (parseAddrWords (prependDigestWords (blake3PureWords bs) .nil)).addr
  rw [WireLift.parseAddrWords_prependDigestWords hok .nil]

/-- Exact parity between `(b2m16PureAddr64 bs).lo` and
`WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure (byteArrayOfByteList bs))` on ALL
`ByteList`s (unconditional, 64-byte `B2M16`). -/
theorem b2m16PureAddr64_lo_eq_digestWordsOfAddress_b2m16Pure (bs : ByteList) :
    (b2m16PureAddr64 bs).lo =
      WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure (byteArrayOfByteList bs)) :=
  (WireLift.digestWordsOfAddress_b2m16Pure bs).symm

/-- **Unique claim-preimage identification in any `B2M16`-prefix-collision-free table `tbl`:**
whenever `e.d.lo = digestWordsOfDigest32Words dig` and `byteArrayOfByteList e.p.claim ∈ tbl`, any
entry `ba ∈ tbl` whose 64-byte `B2M16` low-32-byte prefix digest equals
`digestWordsOfDigest32Words dig` is provably equal to `byteArrayOfByteList e.p.claim`. -/
theorem claimBytes_unique_in_table {tbl : List ByteArray}
    (hNoCol : ∀ a ∈ tbl, ∀ b ∈ tbl,
      WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure a) =
      WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure b) → a = b)
    {e : VerifiedLeafEntry} {dig : StarkWire.Digest32Words}
    (hDig : e.d.lo = digestWordsOfDigest32Words dig)
    (hMem : byteArrayOfByteList e.p.claim ∈ tbl) :
    ∀ ba ∈ tbl,
      WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure ba) =
        digestWordsOfDigest32Words dig →
      ba = byteArrayOfByteList e.p.claim := by
  intro ba hba hdigBa
  have h2 : WireLift.digestWordsOfAddress
      (_root_.Address.b2m16Pure (byteArrayOfByteList e.p.claim)) =
      digestWordsOfDigest32Words dig := by
    rw [WireLift.digestWordsOfAddress_b2m16Pure, e.claim_hash_eq, hDig]
  exact hNoCol ba hba (byteArrayOfByteList e.p.claim) hMem (hdigBa.trans h2.symm)

/-- **Concrete, non-vacuous address-storage predicate on a glued environment `X` backed directly
by `X.find?`:** some leaf `r ∈ rs` either stores `keyOfAddr r.rt (addr64OfAddress a)`
directly in `X` (`(X.find? ...).isSome = true`), or stores every member and constructor projection
of its loaded constant block at `addr64OfAddress a` in `X` (`SeedStoredInEnvOfLoaded`).
Unlike an arbitrary caller-supplied `InEnv`, `AddrStoredInEnv` is provably `False` on `Env.empty`
and always witnesses a concrete `X.find? k = some ci`. -/
def AddrStoredInEnv (rs : List LeafRunSpec) (X : Env .anon) (a : _root_.Address) : Prop :=
  ∃ r ∈ rs,
    (X.find? (keyOfAddr r.rt (WireLift.addr64OfAddress a))).isSome = true ∨
    SeedStoredInEnvOfLoaded r.rt r.st X (WireLift.addr64OfAddress a)

/-- Anti-vacuity: `Env.empty` never satisfies `AddrStoredInEnv`. -/
theorem not_addrStoredInEnv_empty (rs : List LeafRunSpec) (a : _root_.Address) :
    ¬ AddrStoredInEnv rs (Env.empty (md := .anon)) a := by
  rintro ⟨r, _, h1 | h2⟩
  · simp [Env.find?, Env.empty] at h1
  · exact not_seedStoredInEnvOfLoaded_empty h2

/-- Every `AddrStoredInEnv rs X a` witness concretely produces an actual stored constant
`X.find? k = some ci`. -/
theorem addrStoredInEnv_exists_find {rs : List LeafRunSpec} {X : Env .anon} {a : _root_.Address}
    (h : AddrStoredInEnv rs X a) :
    ∃ k ci, X.find? k = some ci := by
  rcases h with ⟨r, _, h1 | ⟨lc, _, hst⟩⟩
  · cases hf : X.find? (keyOfAddr r.rt (WireLift.addr64OfAddress a)) with
    | none => rw [hf] at h1; exact nomatch h1
    | some ci => exact ⟨_, ci, hf⟩
  · cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hst
      obtain ⟨hne, hmem⟩ := hst
      cases ms with
      | nil => exact absurd rfl hne
      | cons m rest =>
        obtain ⟨⟨ci, hci⟩, _⟩ := hmem 0 m (by simp)
        exact ⟨_, ci, hci⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hst
      obtain ⟨ci, hci⟩ := hst
      exact ⟨_, ci, hci⟩

/-- `AddrStoredInEnv rs` is monotone under `EnvExt X Y`. -/
theorem addrStoredInEnv_mono {rs : List LeafRunSpec} {X Y : Env .anon} {a : _root_.Address}
    (hExt : EnvExt X Y) (h : AddrStoredInEnv rs X a) :
    AddrStoredInEnv rs Y a := by
  rcases h with ⟨r, hr, h1 | ⟨lc, hlk, hst⟩⟩
  · refine ⟨r, hr, Or.inl ?_⟩
    cases hf : X.find? (keyOfAddr r.rt (WireLift.addr64OfAddress a)) with
    | none => rw [hf] at h1; exact nomatch h1
    | some ci => rw [hExt.find hf]; rfl
  · refine ⟨r, hr, Or.inr ⟨lc, hlk, ?_⟩⟩
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hst
      refine ⟨hst.1, fun idx m hm => ?_⟩
      obtain ⟨⟨ci, hci⟩, hct⟩ := hst.2 idx m hm
      refine ⟨⟨ci, hExt.find hci⟩, ?_⟩
      cases m with
      | indc ind =>
        intro ct hctm
        obtain ⟨ci', hci'⟩ := hct ct hctm
        exact ⟨ci', hExt.find hci'⟩
      | defn _ | recr _ => trivial
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hst
      obtain ⟨ci, hci⟩ := hst
      exact ⟨ci, hExt.find hci⟩

/-- Automatic discharge of `AddrStoredInEnv rs X s` from a leaf `r ∈ rs` whose `r.seeds`
contains `addr64OfAddress s`. -/
theorem addrStoredInEnv_of_leafSeed {rs : List LeafRunSpec} {r : LeafRunSpec} {X : Env .anon}
    {s : _root_.Address}
    (hr : r ∈ rs)
    (hx : EnvExtCoherent r.env X)
    (hSeeds : ∀ a ∈ r.seeds, LeafSeedStored r a)
    (hs : WireLift.addr64OfAddress s ∈ r.seeds) :
    AddrStoredInEnv rs X s :=
  ⟨r, hr, leafSeedStored_mono_envExtCoherent hx (hSeeds _ hs)⟩

/-- **Strict owned-only advice-free content fidelity of a glued multi-leaf environment `X`:**
every non-aux constant in `X` is either a pinned basis constant (`PinnedBasis ci`) or an exact
uniform `InstallsOwned r.env c₀ ci` installation of a constant `c₀` decoded purely from
`(r.rt, b2m16PureAddr64, r.st.consts, r.st.blobs)` (`PlainDecodedFrom`) in some leaf `r ∈ rs`
(zero assumed constants are ever newly installed into `X`, and all single, mutual, and nested
uniform inductive blocks are covered with zero channel-7 advice). -/
def AggrOwnedFidelity (rs : List LeafRunSpec) (X : Env .anon) : Prop :=
  ∀ k ci, X.find? k = some ci → k.isAux = false →
    PinnedBasis ci ∨
    ∃ r ∈ rs, ∃ c₀, PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
      c₀.name = k ∧ InstallsOwned r.env c₀ ci

theorem aggrOwnedFidelity_empty (rs : List LeafRunSpec) :
    AggrOwnedFidelity rs (Env.empty (md := .anon)) := by
  intro k ci hf _
  simp [Env.find?, Env.empty] at hf

theorem aggrOwnedFidelity_mono_leaves {rs₁ rs₂ : List LeafRunSpec} {X : Env .anon}
    (hsub : ∀ r ∈ rs₁, r ∈ rs₂) (h : AggrOwnedFidelity rs₁ X) :
    AggrOwnedFidelity rs₂ X := by
  intro k ci hf hna
  rcases h k ci hf hna with hPin | ⟨r, hr, c₀, hPl, hnm, hIns⟩
  · exact Or.inl hPin
  · exact Or.inr ⟨r, hsub r hr, c₀, hPl, hnm, hIns⟩

/-- Inductive multi-leaf gluing state maintained across left-to-right tree-order folding of `rs`. -/
structure AggrStateValid (V : Type w) [SetTheory V] (rs : List LeafRunSpec) (X : Env .anon) : Prop where
  model       : EnvModelTU V .verified X
  noProjFn    : NoProjFnNames X
  auxOwned    : AuxOwnedByInd X
  basisClosed : BasisClosed X
  fidelity    : AggrOwnedFidelity rs X

theorem aggrStateValid_empty (V : Type w) [SetTheory V] (rs : List LeafRunSpec) :
    AggrStateValid V rs (Env.empty (md := .anon)) where
  model := EnvModelTU.empty
  noProjFn := NoProjFnNames.empty
  auxOwned := auxOwnedByInd_empty
  basisClosed := basisClosed_empty
  fidelity := aggrOwnedFidelity_empty rs

/-- **Binding-backed glued-`X` primitive validity:** any accepted `.binding` leaf whose
environment embeds theorem-blind into `X` (`EnvExtThmBlind e.r.env X`, automatic whenever `e`
is installed first in `aggrEnv`) discharges `PrimEnableValidND pe X ∧ PrimEnableValid pe X`
for every `pe : PrimEnable`. -/
theorem primEnableValidND_of_binding_entry (V : Type w) [SetTheory V]
    {e : VerifiedLeafEntry} {X : Env .anon}
    (hBindKind : e.r.kind = .binding)
    (hExtB : EnvExtThmBlind e.r.env X) (pe : PrimEnable) :
    PrimEnableValidND pe X ∧ PrimEnableValid pe X := by
  obtain ⟨r', hRun', _, _, _, _, _, _, _, _, _, _, hBind⟩ :=
    verify_leaf_fidelity V e.hver e.hKind
  have hrEq : r' = e.r := Option.some.inj (hRun'.symm.trans e.hrun)
  subst hrEq
  exact primEnableValidND_of_bindingPrimEqnEnv (hBind hBindKind).2.2.2.2.2.2.2.2.1 hExtB pe

/-- **Single-leaf fold step (`aggr_step_fidelity`):**
advances `AggrStateValid V rs X₀` along any verified leaf entry `e` (with `e.r ∈ rs`) satisfying
`LeafBase V e.r X₀` to `X₁ := installIdempSpec X₀ e.r.env.consts.reverse`, preserving all model,
structural, and owned-only fidelity invariants while establishing `EnvExtCoherent e.r.env X₁`,
`PublicFidelityFull e.r`, seed storage in `X₁`, and `.eval` / `.binding` meanings. -/
theorem aggr_step_fidelity (V : Type w) [SetTheory V]
    {rs : List LeafRunSpec} {e : VerifiedLeafEntry} {X₀ : Env .anon}
    (heMem : e.r ∈ rs)
    (hV₀ : AggrStateValid V rs X₀)
    (hBase : LeafBase V e.r X₀) :
    let X₁ := installIdempSpec X₀ e.r.env.consts.reverse
    EnvExt X₀ X₁ ∧
    AggrStateValid V rs X₁ ∧
    EnvExtCoherent e.r.env X₁ ∧
    PublicFidelityFull e.r ∧
    (∀ a ∈ e.r.seeds, LeafSeedStored e.r a) ∧
    (∀ a ∈ e.r.seeds,
      (X₁.find? (keyOfAddr e.r.rt a)).isSome = true ∨
      SeedStoredInEnvOfLoaded e.r.rt e.r.st X₁ a) ∧
    (e.r.kind = .eval → LeafEvalMeaning V e.r) ∧
    (e.r.kind = .binding → LeafBindingMeaning V e.r) := by
  obtain ⟨r', hRun', _, _, _, _, _, _, _, hSeeds, hExtAll, hEval, hBind⟩ :=
    verify_leaf_fidelity V e.hver e.hKind
  have hrEq : r' = e.r := Option.some.inj (hRun'.symm.trans e.hrun)
  subst hrEq
  obtain ⟨_, hExt, hMU, _, hnpf, hAux, hBas, hx, hPub, hNewFid⟩ := hExtAll X₀ hBase
  let X₁ := installIdempSpec X₀ e.r.env.consts.reverse
  have hFid₁ : AggrOwnedFidelity rs X₁ := by
    intro k ci hf₁ hna
    cases hf₀ : X₀.find? k with
    | some ci₀ =>
      have heq := hExt.find hf₀
      rw [hf₁] at heq; obtain rfl := Option.some.inj heq
      exact hV₀.fidelity k ci hf₀ hna
    | none =>
      rcases hNewFid k ci hf₁ hf₀ hna with hPin | ⟨c₀, hPl, hnm, hIns⟩
      · exact Or.inl hPin
      · exact Or.inr ⟨e.r, heMem, c₀, hPl, hnm, hIns⟩
  refine ⟨hExt, ⟨hMU, hnpf, hAux, hBas, hFid₁⟩, hx, hPub, hSeeds,
    fun a ha => leafSeedStored_mono_envExtCoherent hx (hSeeds a ha), hEval, hBind⟩

/-! ## Section 2: Tree-Order Fold Capstones (`aggregate_fidelity_of_inorder`, `_stored`) -/

/-- **Abstract Tree-Order Multi-Leaf Content-Fidelity Combinator (`aggregate_fidelity_of_inorder`):**
folds ANY closed `_root_.Aggr.InorderDischarged` leaf list `leaves` in left-to-right tree order
into the exact computable environment `X := aggrEnv (leaves.map (fun lf => (entryOf lf).r))`
with **ZERO `WellFounded Dep`**, **ZERO `TopoShardOrdered`**, and **ZERO `PartitionChannelConsistent`**. -/
theorem aggregate_fidelity_of_inorder (V : Type w) [SetTheory V]
    {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (entryOf : β → VerifiedLeafEntry)
    (InEnv : Env .anon → α → Prop)
    (hInMono : ∀ {X Y x}, EnvExt X Y → InEnv X x → InEnv Y x)
    (hOrd : _root_.Aggr.InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hBaseStep : ∀ lf ∈ leaves, ∀ X₀,
      AggrStateValid V (leaves.map (fun l => (entryOf l).r)) X₀ →
      (∀ a, asm lf a → InEnv X₀ a) →
      LeafBase V (entryOf lf).r X₀)
    (hSubjStored : ∀ lf ∈ leaves, ∀ X₁,
      EnvExtCoherent (entryOf lf).r.env X₁ →
      (∀ a ∈ (entryOf lf).r.seeds, LeafSeedStored (entryOf lf).r a) →
      ∀ s, subj lf s → InEnv X₁ s) :
    let rs := leaves.map (fun lf => (entryOf lf).r)
    let X := aggrEnv rs
    EnvModelTU V .verified X ∧
    EnvModelT V .verified X ∧
    Nonempty (Ix.Kernel.Model V X) ∧
    ((∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
    NoProjFnNames X ∧
    AuxOwnedByInd X ∧
    BasisClosed X ∧
    AggrOwnedFidelity rs X ∧
    (∀ lf ∈ leaves,
      EnvExtCoherent (entryOf lf).r.env X ∧
      PublicFidelityFull (entryOf lf).r ∧
      ((entryOf lf).r.kind = .eval → LeafEvalMeaning V (entryOf lf).r) ∧
      ((entryOf lf).r.kind = .binding → LeafBindingMeaning V (entryOf lf).r)) ∧
    (∀ s, rootS s → InEnv X s) := by
  let rs := leaves.map (fun lf => (entryOf lf).r)
  have hPref : ∀ (k : Nat), k ≤ leaves.length →
      let Xk := aggrEnv ((leaves.take k).map (fun lf => (entryOf lf).r))
      AggrStateValid V rs Xk ∧
      (∀ (j : Nat) (hj : j < k) (hjl : j < leaves.length),
        EnvExtCoherent (entryOf (leaves[j]'hjl)).r.env Xk ∧
        PublicFidelityFull (entryOf (leaves[j]'hjl)).r ∧
        ((entryOf (leaves[j]'hjl)).r.kind = .eval → LeafEvalMeaning V (entryOf (leaves[j]'hjl)).r) ∧
        ((entryOf (leaves[j]'hjl)).r.kind = .binding → LeafBindingMeaning V (entryOf (leaves[j]'hjl)).r) ∧
        (∀ s, subj (leaves[j]'hjl) s → InEnv Xk s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨aggrStateValid_empty V rs, fun _ hj => nomatch hj⟩
    | succ k ih =>
      intro hle
      have hkLt : k < leaves.length := Nat.lt_of_succ_le hle
      obtain ⟨hVk, hPrev⟩ := ih (Nat.le_of_lt hkLt)
      let lf := leaves[k]'hkLt
      let Xk := aggrEnv ((leaves.take k).map (fun l => (entryOf l).r))
      have hTakeSucc : (leaves.take (k + 1)).map (fun l => (entryOf l).r) =
          (leaves.take k).map (fun l => (entryOf l).r) ++ [(entryOf lf).r] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkLt, Option.toList_some, List.map_append]; rfl
      have hXSucc : aggrEnv ((leaves.take (k + 1)).map (fun l => (entryOf l).r)) =
          installIdempSpec Xk (entryOf lf).r.env.consts.reverse := by
        rw [hTakeSucc, aggrEnv_snoc]
      have hAsmIn : ∀ a, asm lf a → InEnv Xk a := by
        intro a ha
        obtain ⟨j, hj, hSubj⟩ := hOrd.discharged_left_closed hRootEmpty hkLt ha
        exact (hPrev j hj (Nat.lt_trans hj hkLt)).2.2.2.2 a hSubj
      have hBase := hBaseStep lf (List.getElem_mem hkLt) Xk hVk hAsmIn
      have heMem : (entryOf lf).r ∈ rs := List.mem_map.mpr ⟨lf, List.getElem_mem hkLt, rfl⟩
      obtain ⟨hExt, hV1, hx1, hPub1, hSeeds1, _, hEval1, hBind1⟩ :=
        aggr_step_fidelity V heMem hVk hBase
      rw [hXSucc]
      refine ⟨hV1, fun j hj hjl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjLt | rfl
      · obtain ⟨hxJ, hPubJ, hEvalJ, hBindJ, hInJ⟩ := hPrev j hjLt hjl
        exact ⟨hxJ.trans (EnvExtCoherent.of_envExt hExt), hPubJ, hEvalJ, hBindJ,
          fun s hs => hInMono hExt (hInJ s hs)⟩
      · exact ⟨hx1, hPub1, hEval1, hBind1,
          hSubjStored lf (List.getElem_mem hkLt) _ hx1 hSeeds1⟩
  have hAll := hPref leaves.length (Nat.le_refl _)
  rw [List.take_length] at hAll
  obtain ⟨hVFin, hLeavesFin⟩ := hAll
  have hMT : EnvModelT V .verified (aggrEnv rs) := hVFin.model.toT
  have ⟨⟨mp, _⟩, _⟩ := hMT
  refine ⟨hVFin.model, hMT, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    ⟨fun ci hci hty => no_constant_of_False mp ci hci hty,
     fun ci hci hty => no_constant_of_Empty mp ci hci hty⟩,
    hVFin.noProjFn, hVFin.auxOwned, hVFin.basisClosed, hVFin.fidelity, ?_, ?_⟩
  · intro lf hlf
    obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.mp hlf
    obtain ⟨hxJ, hPubJ, hEvalJ, hBindJ, _⟩ := hLeavesFin j hjl hjl
    exact ⟨hxJ, hPubJ, hEvalJ, hBindJ⟩
  · intro s hs
    obtain ⟨j, hjl, hSubj⟩ := (hOrd.subjects_iff_getElem s).mp hs
    exact (hLeavesFin j hjl hjl).2.2.2.2 s hSubj

/-- Direct Wave 11 `_root_.Aggr.ext_fold_of_inorder_closed` instantiation yielding the
existential extension-fold form with zero `WellFounded Dep`. -/
theorem aggregate_fidelity_of_inorder_via_treeOrder (V : Type w) [SetTheory V]
    {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (entryOf : β → VerifiedLeafEntry)
    (InEnv : Env .anon → α → Prop)
    (hInMono : ∀ {X Y x}, EnvExt X Y → InEnv X x → InEnv Y x)
    (hOrd : _root_.Aggr.InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hBaseStep : ∀ lf ∈ leaves, ∀ X₀,
      AggrStateValid V (leaves.map (fun l => (entryOf l).r)) X₀ →
      (∀ a, asm lf a → InEnv X₀ a) →
      LeafBase V (entryOf lf).r X₀)
    (hSubjStored : ∀ lf ∈ leaves, ∀ X₁,
      EnvExtCoherent (entryOf lf).r.env X₁ →
      (∀ a ∈ (entryOf lf).r.seeds, LeafSeedStored (entryOf lf).r a) →
      ∀ s, subj lf s → InEnv X₁ s) :
    let rs := leaves.map (fun lf => (entryOf lf).r)
    ∃ X : Env .anon,
      AggrStateValid V rs X ∧
      (∀ s, rootS s → InEnv X s) := by
  let rs := leaves.map (fun lf => (entryOf lf).r)
  obtain ⟨X, _, hV, hS⟩ :=
    _root_.Aggr.ext_fold_of_inorder_closed
      (In := InEnv) (Valid := AggrStateValid V rs) (Ext := EnvExt)
      EnvExt.refl (fun h1 h2 => h1.trans h2) hInMono hOrd hRootEmpty
      (fun lf hlf X₀ hV₀ hAsm =>
        let hBase := hBaseStep lf hlf X₀ hV₀ hAsm
        let heMem : (entryOf lf).r ∈ rs := List.mem_map.mpr ⟨lf, hlf, rfl⟩
        let ⟨hExt, hV₁, hx₁, _, hSeeds₁, _, _, _⟩ := aggr_step_fidelity V heMem hV₀ hBase
        ⟨installIdempSpec X₀ (entryOf lf).r.env.consts.reverse, hExt, hV₁,
          hSubjStored lf hlf _ hx₁ hSeeds₁⟩)
      (aggrStateValid_empty V rs)
  exact ⟨X, hV, hS⟩

/-- **Concrete `VSet.{u}` abstract tree-order aggregation fidelity & `no-False` combinator.** -/
theorem aggregate_fidelity_of_inorder_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {α : Type v} {β : Type z}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (entryOf : β → VerifiedLeafEntry)
    (InEnv : Env .anon → α → Prop)
    (hInMono : ∀ {X Y x}, EnvExt X Y → InEnv X x → InEnv Y x)
    (hOrd : _root_.Aggr.InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hBaseStep : letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ lf ∈ leaves, ∀ X₀,
        AggrStateValid Ix.Kernel.VSet.{u} (leaves.map (fun l => (entryOf l).r)) X₀ →
        (∀ a, asm lf a → InEnv X₀ a) →
        LeafBase Ix.Kernel.VSet.{u} (entryOf lf).r X₀)
    (hSubjStored : ∀ lf ∈ leaves, ∀ X₁,
      EnvExtCoherent (entryOf lf).r.env X₁ →
      (∀ a ∈ (entryOf lf).r.seeds, LeafSeedStored (entryOf lf).r a) →
      ∀ s, subj lf s → InEnv X₁ s) :
    letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let rs := leaves.map (fun lf => (entryOf lf).r)
    let X := aggrEnv rs
    EnvModelTU Ix.Kernel.VSet.{u} .verified X ∧
    EnvModelT Ix.Kernel.VSet.{u} .verified X ∧
    Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧
    AggrOwnedFidelity rs X ∧
    (∀ lf ∈ leaves, EnvExtCoherent (entryOf lf).r.env X ∧ PublicFidelityFull (entryOf lf).r) ∧
    (∀ s, rootS s → InEnv X s) ∧
    (∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
    (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False) ∧
    (∀ pName cvP hint ciT,
      X.find? pName = some (.defnInfo cvP (.const falseName []) hint) →
      cvP.levelParams = [] →
      ciT ∈ X.consts →
      ciT.toConstantVal.type = .const pName [] → False) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMU, hMT, ⟨hM⟩, ⟨hNF, hNE⟩, _, _, _, hFid, hLvs, hRoot⟩ :=
    aggregate_fidelity_of_inorder Ix.Kernel.VSet.{u} entryOf InEnv hInMono hOrd hRootEmpty
      hBaseStep hSubjStored
  exact ⟨hMU, hMT, ⟨hM⟩, hFid,
    (fun lf hlf => let h := hLvs lf hlf; ⟨h.1, h.2.1⟩), hRoot,
    hNF, hNE,
    (fun pName cvP hint ciT hfp hlps hciT htyT =>
      (no_model_of_alias_False Ix.Kernel.VSet.{u} hfp hlps hciT htyT).elim hM)⟩

/-- **Concrete `AddrStoredInEnv`-backed tree-order fidelity fold (`aggregate_fidelity_of_inorder_stored`):**
fixes `InEnv` permanently to `AddrStoredInEnv (leaves.map (fun l => (entryOf l).r))` (concrete
`X.find?` storage) and discharges subject storage automatically from
`hSubjSeed : ∀ lf ∈ leaves, ∀ s, subj lf s → WireLift.addr64OfAddress s ∈ (entryOf lf).r.seeds`. -/
theorem aggregate_fidelity_of_inorder_stored (V : Type w) [SetTheory V]
    {β : Type v}
    {subj asm : β → _root_.Address → Prop} {leaves : List β} {rootS rootA : _root_.Address → Prop}
    (entryOf : β → VerifiedLeafEntry)
    (hOrd : _root_.Aggr.InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hSubjSeed : ∀ lf ∈ leaves, ∀ s, subj lf s →
      WireLift.addr64OfAddress s ∈ (entryOf lf).r.seeds)
    (hBaseStep : ∀ lf ∈ leaves, ∀ X₀,
      AggrStateValid V (leaves.map (fun l => (entryOf l).r)) X₀ →
      (∀ a, asm lf a → AddrStoredInEnv (leaves.map (fun l => (entryOf l).r)) X₀ a) →
      LeafBase V (entryOf lf).r X₀) :
    let rs := leaves.map (fun lf => (entryOf lf).r)
    let X := aggrEnv rs
    EnvModelTU V .verified X ∧
    EnvModelT V .verified X ∧
    Nonempty (Ix.Kernel.Model V X) ∧
    ((∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
    NoProjFnNames X ∧
    AuxOwnedByInd X ∧
    BasisClosed X ∧
    AggrOwnedFidelity rs X ∧
    (∀ lf ∈ leaves,
      EnvExtCoherent (entryOf lf).r.env X ∧
      PublicFidelityFull (entryOf lf).r ∧
      ((entryOf lf).r.kind = .eval → LeafEvalMeaning V (entryOf lf).r) ∧
      ((entryOf lf).r.kind = .binding → LeafBindingMeaning V (entryOf lf).r)) ∧
    (∀ s, rootS s → AddrStoredInEnv rs X s) :=
  aggregate_fidelity_of_inorder V entryOf
    (AddrStoredInEnv (leaves.map (fun l => (entryOf l).r)))
    (fun hExt h => addrStoredInEnv_mono hExt h)
    hOrd hRootEmpty hBaseStep
    (fun lf hlf _ hx hSeeds s hs =>
      addrStoredInEnv_of_leafSeed (List.mem_map.mpr ⟨lf, hlf, rfl⟩) hx hSeeds
        (hSubjSeed lf hlf s hs))

/-- **Concrete `VSet.{u}` + `AddrStoredInEnv` tree-order fidelity & `no-False` capstone.** -/
theorem aggregate_fidelity_of_inorder_stored_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {β : Type z}
    {subj asm : β → _root_.Address → Prop} {leaves : List β} {rootS rootA : _root_.Address → Prop}
    (entryOf : β → VerifiedLeafEntry)
    (hOrd : _root_.Aggr.InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hSubjSeed : ∀ lf ∈ leaves, ∀ s, subj lf s →
      WireLift.addr64OfAddress s ∈ (entryOf lf).r.seeds)
    (hBaseStep : letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ lf ∈ leaves, ∀ X₀,
        AggrStateValid Ix.Kernel.VSet.{u} (leaves.map (fun l => (entryOf l).r)) X₀ →
        (∀ a, asm lf a → AddrStoredInEnv (leaves.map (fun l => (entryOf l).r)) X₀ a) →
        LeafBase Ix.Kernel.VSet.{u} (entryOf lf).r X₀) :
    letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let rs := leaves.map (fun lf => (entryOf lf).r)
    let X := aggrEnv rs
    EnvModelTU Ix.Kernel.VSet.{u} .verified X ∧
    EnvModelT Ix.Kernel.VSet.{u} .verified X ∧
    Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧
    AggrOwnedFidelity rs X ∧
    (∀ lf ∈ leaves, EnvExtCoherent (entryOf lf).r.env X ∧ PublicFidelityFull (entryOf lf).r) ∧
    (∀ s, rootS s → AddrStoredInEnv rs X s) ∧
    (∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
    (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False) ∧
    (∀ pName cvP hint ciT,
      X.find? pName = some (.defnInfo cvP (.const falseName []) hint) →
      cvP.levelParams = [] →
      ciT ∈ X.consts →
      ciT.toConstantVal.type = .const pName [] → False) :=
  aggregate_fidelity_of_inorder_VSet hΩ entryOf
    (AddrStoredInEnv (leaves.map (fun l => (entryOf l).r)))
    (fun hExt h => addrStoredInEnv_mono hExt h)
    hOrd hRootEmpty hBaseStep
    (fun lf hlf _ hx hSeeds s hs =>
      addrStoredInEnv_of_leafSeed (List.mem_map.mpr ⟨lf, hlf, rfl⟩) hx hSeeds
        (hSubjSeed lf hlf s hs))

/-! ## Section 3: Bound `AggregatePure.AggrTreeWitness` Leaf Extraction & `verifyAggregateRoot` Bridge -/

/-- Extract the 8-word claim digest (`words 2..9`) of a whole-batch IxVM (`kind = 0`)
child proof's canonical `claimsBytes` (`AggregatePure.verifyChildDigestWithFloor _ 0`). -/
def extractLeafChildDigest (claimsBytes : StarkWire.ByteList) : StarkWire.Digest32Words :=
  let pc := StarkWire.readClaims claimsBytes
  if pc.ok == 0 then AggregatePure.zeroDigest32Words
  else
    let oc := AggregatePure.aggrOnlyClaim pc.val
    if oc.ok == 0 then AggregatePure.zeroDigest32Words
    else AggregatePure.aggrClaimDigest oc.claim 2

theorem extractLeafChildDigest_of_accepted {ap : AggregatePure.AllowedParams}
    {allowedDigest dig : StarkWire.Digest32Words} {w : AggregatePure.ChildProofWitness}
    (h : AggregateSpec.ChildDigestAccepted 0 ap allowedDigest w dig) :
    extractLeafChildDigest w.claimsBytes = dig := by
  obtain ⟨c, hcl, _, h0, _⟩ := h.single_claim
  obtain ⟨_, _, hdig⟩ := h0 rfl
  unfold extractLeafChildDigest
  have hrcOk : (StarkWire.readClaims w.claimsBytes).ok = 1 := h.child.accepted.claims_ok
  simp only [hrcOk, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hcl,
    AggregatePure.aggrOnlyClaim, hdig]

/-- Subject address set extracted from a decoded `AggrNodeStmt` (definitionally equal to
`Refine.Aggr.FixedTraversalRel.stmtSubjects`). -/
def aggrStmtSubjects (dec : AggregateSpec.AggrTreeDecoders) (od : StarkWire.Digest32Words) :
    _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ S _ _ _ _ => S
  | _ => fun _ => False

/-- Typing-assumption address set extracted from a decoded `AggrNodeStmt` (definitionally equal
to `Refine.Aggr.FixedTraversalRel.stmtAssumptions`). -/
def aggrStmtAssumptions (dec : AggregateSpec.AggrTreeDecoders) (od : StarkWire.Digest32Words) :
    _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ _ A _ _ _ => A
  | _ => fun _ => False

/-- `CheckEnv`-joinable spine predicate on `AggregatePure.AggrTreeWitness` (shapes `0–9`, `12`,
`13–15`, and `18`; exact mirror of `FixedTraversalRel.IsCheckEnvJoinTree`). -/
def IsCheckEnvAggrTree : AggregatePure.AggrTreeWitness → Prop
  | .step0 s =>
    s.shape = 0 ∨ s.shape = 2 ∨ s.shape = 6 ∨ s.shape = 13 ∨ s.shape = 18
  | .step1 s sub =>
    match s.shape with
    | 1 | 3 | 4 | 7 | 8 | 14 => IsCheckEnvAggrTree sub
    | 12 => True
    | 18 => if s.auxKind0 == 1 then IsCheckEnvAggrTree sub else True
    | _ => False
  | .step2 s sub0 sub1 =>
    match s.shape with
    | 5 | 9 | 15 => IsCheckEnvAggrTree sub0 ∧ IsCheckEnvAggrTree sub1
    | 18 => IsCheckEnvAggrTree sub0
    | _ => False

/-- Left-to-right `CheckEnv`-spine leaves extracted directly from an `AggrTreeWitness` and its
root claim digest `outDig`. Each leaf pairs its exact verified claim digest `d : Digest32Words`
with `some w` for whole-batch IxVM (`kind = 0`) leaf proofs and `none` for Shape 12 range roots. -/
def aggrTreeCheckEnvLeaves (outDig : StarkWire.Digest32Words) :
    AggregatePure.AggrTreeWitness →
      List (StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness)
  | .step0 s =>
    match s.shape with
    | 0 => [(outDig, some s.child0)]
    | 2 | 6 =>
      [(extractLeafChildDigest s.child0.claimsBytes, some s.child0),
       (extractLeafChildDigest s.child1.claimsBytes, some s.child1)]
    | 13 | 18 => [(extractLeafChildDigest s.child0.claimsBytes, some s.child0)]
    | _ => []
  | .step1 s sub =>
    match s.shape with
    | 1 | 14 =>
      aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub
    | 3 | 7 =>
      [(extractLeafChildDigest s.child0.claimsBytes, some s.child0)] ++
        aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child1.claimsBytes) sub
    | 4 | 8 =>
      aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub ++
        [(extractLeafChildDigest s.child1.claimsBytes, some s.child1)]
    | 12 => [(outDig, none)]
    | 18 =>
      if s.auxKind0 == 1 then
        aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub
      else
        [(extractLeafChildDigest s.child0.claimsBytes, some s.child0)]
    | _ => []
  | .step2 s sub0 sub1 =>
    match s.shape with
    | 5 | 9 | 15 =>
      aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub0 ++
        aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child1.claimsBytes) sub1
    | 18 =>
      aggrTreeCheckEnvLeaves (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub0
    | _ => []

/-- Every whole-batch IxVM leaf `(d, some w)` extracted by `aggrTreeCheckEnvLeaves outDig t`
from an accepted `AggrTreeWitness` is an actual child proof witness invoked by `t`
(`TreeUsesChild t w`) whose `claimsBytes` decode to `d`. -/
theorem aggrTreeCheckEnvLeaves_child_uses {allowedDigest : StarkWire.Digest32Words} :
    ∀ {outDig : StarkWire.Digest32Words} {t : AggregatePure.AggrTreeWitness},
      AggregateSpec.AggregateRootAccepted allowedDigest outDig t →
      IsCheckEnvAggrTree t →
      ∀ d w, (d, some w) ∈ aggrTreeCheckEnvLeaves outDig t →
        AggregateSpec.TreeUsesChild t w ∧ extractLeafChildDigest w.claimsBytes = d
  | outDig, .step0 s, hacc, hce, d, w, hmem => by
    cases hacc with
    | step0 _ _ hstep =>
      have hp := hstep.shape_post
      rcases hce with hsh | hsh | hsh | hsh | hsh
      · simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_singleton, Prod.mk.injEq,
          Option.some.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        simp only [hsh] at hp
        exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh],
          extractLeafChildDigest_of_accepted hp⟩
      · simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Option.some.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
        · exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
      · simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Option.some.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
        · exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
      · simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_singleton, Prod.mk.injEq,
          Option.some.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
      · simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_singleton, Prod.mk.injEq,
          Option.some.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨by simp [AggregateSpec.TreeUsesChild, AggregateSpec.StepUsesChild, hsh], rfl⟩
  | outDig, .step1 s sub, hacc, hce, d, w, hmem => by
    cases hacc with
    | step1Left hr0 _ _ hsub =>
      match hsh : s.shape with
      | 1 | 14 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh] at hmem
        obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses hsub hce d w hmem
        exact ⟨Or.inr hu, hd⟩
      | 4 | 8 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, Option.some.injEq] at hmem
        rcases hmem with hL | ⟨rfl, rfl⟩
        · obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses hsub hce d w hL
          exact ⟨Or.inr hu, hd⟩
        · exact ⟨Or.inl (by simp [AggregateSpec.StepUsesChild, hsh]), rfl⟩
      | 12 =>
        simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_singleton, Prod.mk.injEq] at hmem
        cases hmem.2
      | 18 =>
        have hk0 : s.auxKind0 = 1 := by
          unfold AggregatePure.stepHasRecChild0 at hr0
          simp only [hsh, beq_self_eq_true, Bool.true_and, show (18 == 1) = false from rfl,
            show (18 == 4) = false from rfl, show (18 == 5) = false from rfl,
            show (18 == 8) = false from rfl, show (18 == 9) = false from rfl,
            show (18 == 11) = false from rfl, show (18 == 12) = false from rfl,
            show (18 == 14) = false from rfl, show (18 == 15) = false from rfl,
            show (18 == 16) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hr0
          split at hr0
          · rename_i hc; exact beq_iff_eq.mp hc
          · cases hr0
        simp only [IsCheckEnvAggrTree, hsh, hk0, beq_self_eq_true, ↓reduceIte] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh, hk0, beq_self_eq_true, ↓reduceIte] at hmem
        obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses hsub hce d w hmem
        exact ⟨Or.inr hu, hd⟩
      | 3 | 7 =>
        unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      | 0 | 2 | 5 | 6 | 9 | 10 | 11 | 13 | 15 | 16 | 17 | _ + 19 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
    | step1Right hr0 _ _ hsub =>
      match hsh : s.shape with
      | 3 | 7 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, Option.some.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hR
        · exact ⟨Or.inl (by simp [AggregateSpec.StepUsesChild, hsh]), rfl⟩
        · obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses hsub hce d w hR
          exact ⟨Or.inr hu, hd⟩
      | 18 =>
        have hk0ne : s.auxKind0 ≠ 1 := by
          intro hk1
          unfold AggregatePure.stepHasRecChild0 at hr0
          simp [hsh, hk1] at hr0
        have hbf : (s.auxKind0 == 1) = false := beq_false_of_ne hk0ne
        simp only [aggrTreeCheckEnvLeaves, hsh, hbf, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨Or.inl (by simp [AggregateSpec.StepUsesChild, hsh]), rfl⟩
      | 1 | 4 | 8 | 12 | 14 =>
        unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      | 0 | 2 | 5 | 6 | 9 | 10 | 11 | 13 | 15 | 16 | 17 | _ + 19 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
  | outDig, .step2 s sub0 sub1, hacc, hce, d, w, hmem => by
    cases hacc with
    | step2 _ _ _ h0 h1 =>
      match hsh : s.shape with
      | 5 | 9 | 15 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh, List.mem_append] at hmem
        rcases hmem with hL | hR
        · obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses h0 hce.1 d w hL
          exact ⟨Or.inr (Or.inl hu), hd⟩
        · obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses h1 hce.2 d w hR
          exact ⟨Or.inr (Or.inr hu), hd⟩
      | 18 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce
        simp only [aggrTreeCheckEnvLeaves, hsh] at hmem
        obtain ⟨hu, hd⟩ := aggrTreeCheckEnvLeaves_child_uses h0 hce d w hmem
        exact ⟨Or.inr (Or.inl hu), hd⟩
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | _ + 19 =>
        simp only [IsCheckEnvAggrTree, hsh] at hce

private theorem aggrStmt_checkEnv_eq {tbl : List ByteArray} {dec : AggregateSpec.AggrTreeDecoders}
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec) {bs : StarkWire.ByteList}
    (hok : (AggregatePure.aggrParseCheckEnv bs).ok = 1)
    (hm : CompressWrapSpec.byteListToByteArray bs ∈ tbl) :
    let p := AggregatePure.aggrParseCheckEnv bs
    aggrStmtSubjects dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      dec.addrSet p.root ∧
    aggrStmtAssumptions dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      AggregateSpec.optAddrSet dec.addrSet p.assumptions := by
  have hs := stmts.stmt_checkEnv hok hm
  simp only [aggrStmtSubjects, aggrStmtAssumptions, hs, and_self]

private theorem aggrStmt_evalAssumed_eq {tbl : List ByteArray} {dec : AggregateSpec.AggrTreeDecoders}
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec) {bs : StarkWire.ByteList}
    (hok : (AggregatePure.aggrParseEvalAssumed bs).ok = 1)
    (hm : CompressWrapSpec.byteListToByteArray bs ∈ tbl) :
    let p := AggregatePure.aggrParseEvalAssumed bs
    aggrStmtSubjects dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      dec.evalTargetSet p.tag p.target ∧
    aggrStmtAssumptions dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      AggregateSpec.optAddrSet dec.addrSet p.assumptions := by
  have hs := stmts.stmt_evalAssumed hok hm
  simp only [aggrStmtSubjects, aggrStmtAssumptions, hs, and_self]

private theorem aggrStmt_evalDischargeOut_eq {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec) {bs : StarkWire.ByteList} {t c0 : Nat}
    (hok : (AggregatePure.aggrParseEvalDischargeOut bs t c0).ok = 1)
    (hm : CompressWrapSpec.byteListToByteArray bs ∈ tbl) :
    let p := AggregatePure.aggrParseEvalDischargeOut bs t c0
    aggrStmtSubjects dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      dec.evalTargetSet t p.target ∧
    aggrStmtAssumptions dec (StarkWire.packDigest (StarkWire.blake3HashBytes bs)) =
      AggregateSpec.optAddrSet dec.addrSet p.assumptions := by
  have hs := stmts.stmt_evalDischargeOut hok hm
  simp only [aggrStmtSubjects, aggrStmtAssumptions, hs, and_self]

private theorem pairFlat_joinRel_of_step {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (com : AggregateSpec.AggrTreeCommitments tbl dec)
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {lk rk : Nat} {ap : AggregatePure.AllowedParams}
    {allowedDigest outDig : StarkWire.Digest32Words} {s : AggregatePure.AggrStepWitness}
    (hcov : AggregateSpec.AggrStepCovered tbl s)
    (hpf : AggregatePure.verifyShapePairFlat 1 lk rk ap allowedDigest outDig s = 1) :
    let dL := (AggregatePure.verifyChildDigestWithFloor 1 lk ap allowedDigest s.child0).digest
    let dR := (AggregatePure.verifyChildDigestWithFloor 1 rk ap allowedDigest s.child1).digest
    _root_.Aggr.JoinRel
      (aggrStmtSubjects dec dL) (aggrStmtAssumptions dec dL)
      (aggrStmtSubjects dec dR) (aggrStmtAssumptions dec dR)
      (aggrStmtSubjects dec outDig) (aggrStmtAssumptions dec outDig) := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, _, _, _, _, _,
    htLS, htRS, htLA, htRA, htOS, htOA, hdL, hdR, hdu, hdiff⟩ :=
    AggregateSpec.verifyShapePairFlat_extract hpf
  obtain ⟨sL, aL⟩ := aggrStmt_checkEnv_eq stmts hpL hcov.child0Preimage
  obtain ⟨sR, aR⟩ := aggrStmt_checkEnv_eq stmts hpR hcov.child1Preimage
  obtain ⟨sO, aO⟩ := aggrStmt_checkEnv_eq stmts hpO hcov.outputBytes
  rw [hpre0] at sL aL; rw [hpre1] at sR aR; rw [hpreO] at sO aO
  dsimp only
  rw [sL, aL, sR, aR, sO, aO]
  exact AggregateSpec.joinRel_of_canonical_addrSet com.addrSet_canonical
    htLS htRS htLA htRA htOS htOA
    hcov.leftSubjTree hcov.rightSubjTree hcov.leftAsmTree hcov.rightAsmTree
    hcov.outSubjTree hcov.outAsmTree hdL hdR hdu hdiff

private theorem pairStructural_joinRel_of_step {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (com : AggregateSpec.AggrTreeCommitments tbl dec)
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {lk rk : Nat} {ap : AggregatePure.AllowedParams}
    {allowedDigest outDig : StarkWire.Digest32Words} {s : AggregatePure.AggrStepWitness}
    (hcov : AggregateSpec.AggrStepCovered tbl s)
    (hps : AggregatePure.verifyShapePairStructural 1 lk rk ap allowedDigest outDig s = 1) :
    let dL := (AggregatePure.verifyChildDigestWithFloor 1 lk ap allowedDigest s.child0).digest
    let dR := (AggregatePure.verifyChildDigestWithFloor 1 rk ap allowedDigest s.child1).digest
    _root_.Aggr.JoinRel
      (aggrStmtSubjects dec dL) (aggrStmtAssumptions dec dL)
      (aggrStmtSubjects dec dR) (aggrStmtAssumptions dec dR)
      (aggrStmtSubjects dec outDig) (aggrStmtAssumptions dec outDig) := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, _, _, _, _, _,
    _, hnode, htLA, htRA, htOA, hdiff⟩ := AggregateSpec.verifyShapePairStructural_extract hps
  obtain ⟨sL, aL⟩ := aggrStmt_checkEnv_eq stmts hpL hcov.child0Preimage
  obtain ⟨sR, aR⟩ := aggrStmt_checkEnv_eq stmts hpR hcov.child1Preimage
  obtain ⟨sO, aO⟩ := aggrStmt_checkEnv_eq stmts hpO hcov.outputBytes
  rw [hpre0] at sL aL; rw [hpre1] at sR aR; rw [hpreO] at sO aO
  dsimp only
  rw [sL, aL, sR, aR, sO, aO]
  exact (AggregateSpec.structuralJoinRel_of_checks com.addrSet_canonical com.addrSet_nodeHash
    com.addrSet_merklePath hcov.structuralNode hnode htLA htRA htOA
    hcov.leftAsmTree hcov.rightAsmTree hcov.outAsmTree hcov.structuralPaths hdiff).toJoinRel

private theorem dischargeBinding_stmt_eq_of_step {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {k : Nat} {ap : AggregatePure.AllowedParams}
    {allowedDigest outDig : StarkWire.Digest32Words} {s : AggregatePure.AggrStepWitness}
    (hcov : AggregateSpec.AggrStepCovered tbl s)
    (hdb : AggregatePure.verifyShapeDischargeBinding 1 k ap allowedDigest outDig s = 1) :
    let d0 := (AggregatePure.verifyChildDigestWithFloor 1 k ap allowedDigest s.child0).digest
    aggrStmtSubjects dec d0 = aggrStmtSubjects dec outDig ∧
    aggrStmtAssumptions dec d0 = aggrStmtAssumptions dec outDig := by
  obtain ⟨hpre0, _, hpreO, hpC, _, hpO, _, _, _, _, _, hrt, hasm⟩ :=
    AggregateSpec.verifyShapeDischargeBinding_extract hdb
  obtain ⟨sL, aL⟩ := aggrStmt_checkEnv_eq stmts hpC hcov.child0Preimage
  obtain ⟨sO, aO⟩ := aggrStmt_checkEnv_eq stmts hpO hcov.outputBytes
  rw [hpre0] at sL aL; rw [hpreO] at sO aO
  exact ⟨by rw [sL, sO, hrt], by rw [aL, aO, hasm]⟩

private theorem crossBinding_joinRel_of_step {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (com : AggregateSpec.AggrTreeCommitments tbl dec)
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {ap : AggregatePure.AllowedParams}
    {allowedDigest outDig : StarkWire.Digest32Words} {s : AggregatePure.AggrStepWitness}
    (hcov : AggregateSpec.AggrStepCovered tbl s)
    (hcb : AggregatePure.verifyShapeCrossBinding 1 ap allowedDigest outDig s = 1) :
    let dL := (AggregatePure.verifyChildDigestWithFloor 1 1 ap allowedDigest s.child0).digest
    let dR := (AggregatePure.verifyChildDigestWithFloor 1 1 ap allowedDigest s.child1).digest
    _root_.Aggr.JoinRel
      (aggrStmtSubjects dec dL) (aggrStmtAssumptions dec dL)
      (aggrStmtSubjects dec dR) (aggrStmtAssumptions dec dR)
      (aggrStmtSubjects dec outDig) (aggrStmtAssumptions dec outDig) := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, _, _, _, _, _, _, _, hnode, haL, haR, haO⟩ :=
    AggregateSpec.verifyShapeCrossBinding_extract hcb
  obtain ⟨sL, aL⟩ := aggrStmt_checkEnv_eq stmts hpL hcov.child0Preimage
  obtain ⟨sR, aR⟩ := aggrStmt_checkEnv_eq stmts hpR hcov.child1Preimage
  obtain ⟨sO, aO⟩ := aggrStmt_checkEnv_eq stmts hpO hcov.outputBytes
  rw [hpre0] at sL aL; rw [hpre1] at sR aR; rw [hpreO] at sO aO
  dsimp only
  rw [sL, aL, sR, aR, sO, aO, haL, haR, haO]
  exact _root_.Aggr.JoinRel.of_closed_union fun x => by
    rw [hnode]; exact com.addrSet_nodeHash hcov.structuralNode

private theorem dischargeEval_stmt_eq_of_step {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {ap : AggregatePure.AllowedParams}
    {allowedDigest outDig : StarkWire.Digest32Words} {s : AggregatePure.AggrStepWitness}
    (hcov : AggregateSpec.AggrStepCovered tbl s)
    (hde : AggregatePure.verifyShapeDischargeEval 1 ap allowedDigest outDig s = 1) :
    let d0 := (AggregatePure.verifyChildDigestWithFloor 1 s.auxKind0 ap allowedDigest s.child0).digest
    (s.auxKind0 = 0 ∨ s.auxKind0 = 1) ∧
    AggregateSpec.ChildDigestAccepted s.auxKind0 ap allowedDigest s.child0 d0 ∧
    aggrStmtSubjects dec d0 = aggrStmtSubjects dec outDig ∧
    aggrStmtAssumptions dec d0 = aggrStmtAssumptions dec outDig := by
  obtain ⟨hk0, _, hc0, _, hpre0, _, hpreO, hp0, hpOut, _, _, htgt, hasm, _⟩ :=
    AggregateSpec.verifyShapeDischargeEval_extract hde
  obtain ⟨sL, aL⟩ := aggrStmt_evalAssumed_eq stmts hp0 hcov.child0Preimage
  obtain ⟨sO, aO⟩ := aggrStmt_evalDischargeOut_eq stmts hpOut hcov.outputBytes
  rw [hpre0] at sL aL; rw [hpreO] at sO aO
  exact ⟨hk0, hc0, by rw [sL, sO, htgt], by rw [aL, aO, hasm]⟩

/-- Construct a semantic `_root_.Aggr.JoinTree` whose in-order leaves are literally
`aggrTreeCheckEnvLeaves outDig t` directly from `AggregateRootAccepted`, `AggrTreeCovered`,
`IsCheckEnvAggrTree`, `AggrTreeCommitments`, and `AggrTreeWireStmts`. -/
def aggrTreeWitness_toJoinTree {tbl : List ByteArray} {dec : AggregateSpec.AggrTreeDecoders}
    (com : AggregateSpec.AggrTreeCommitments tbl dec)
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {allowedDigest : StarkWire.Digest32Words} :
    ∀ {outDig : StarkWire.Digest32Words} (t : AggregatePure.AggrTreeWitness),
      AggregateSpec.AggregateRootAccepted allowedDigest outDig t →
      AggregateSpec.AggrTreeCovered tbl t →
      IsCheckEnvAggrTree t →
      { jt : _root_.Aggr.JoinTree
          (fun lf : StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness =>
            aggrStmtSubjects dec lf.1)
          (fun lf : StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness =>
            aggrStmtAssumptions dec lf.1)
          (aggrStmtSubjects dec outDig)
          (aggrStmtAssumptions dec outDig) //
        jt.leaves = aggrTreeCheckEnvLeaves outDig t }
  | outDig, .step0 s, hacc, hcov, hce => by
    have hstep : AggregateSpec.AggregateStepAccepted allowedDigest outDig s := by
      cases hacc with | step0 _ _ hs => exact hs
    have hr0 : AggregatePure.stepHasRecChild0 s = 0 := by
      cases hacc with | step0 h0 _ _ => exact h0
    have hp := hstep.shape_post
    match hsh : s.shape with
    | 0 =>
      exact ⟨.leaf (outDig, some s.child0), by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 2 =>
      simp only [hsh] at hp
      obtain ⟨hpf, hcL, hcR⟩ := hp
      have hJ := pairFlat_joinRel_of_step com stmts hcov hpf
      have hdL := extractLeafChildDigest_of_accepted hcL
      have hdR := extractLeafChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      exact ⟨.join (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0))
          (.leaf (extractLeafChildDigest s.child1.claimsBytes, some s.child1)) hJ,
        by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 6 =>
      simp only [hsh] at hp
      obtain ⟨hps, hcL, hcR⟩ := hp
      have hJ := pairStructural_joinRel_of_step com stmts hcov hps
      have hdL := extractLeafChildDigest_of_accepted hcL
      have hdR := extractLeafChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      exact ⟨.join (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0))
          (.leaf (extractLeafChildDigest s.child1.claimsBytes, some s.child1)) hJ,
        by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 13 =>
      simp only [hsh] at hp
      obtain ⟨hdb, hc0, _, _, _⟩ := hp
      obtain ⟨hS, hA⟩ := dischargeBinding_stmt_eq_of_step stmts hcov hdb
      have hd0 := extractLeafChildDigest_of_accepted hc0
      rw [← hd0] at hS hA
      exact ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA])
          (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0)),
        by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 18 =>
      simp only [hsh] at hp
      obtain ⟨hde, _, _, _, _⟩ := hp
      obtain ⟨hk0, hc0, hS, hA⟩ := dischargeEval_stmt_eq_of_step stmts hcov hde
      have hk0eq : s.auxKind0 = 0 := by
        rcases hk0 with h0 | h1
        · exact h0
        · unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh, h1] at hr0
      simp only [hk0eq] at hc0 hS hA
      have hd0 := extractLeafChildDigest_of_accepted hc0
      rw [← hd0] at hS hA
      exact ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA])
          (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0)),
        by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 1 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 17 | _ + 19 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
      omega
  | outDig, .step1 s sub, hacc, hcov, hce => by
    have hstep : AggregateSpec.AggregateStepAccepted allowedDigest outDig s := by
      cases hacc with
      | step1Left _ _ hs _ => exact hs
      | step1Right _ _ hs _ => exact hs
    have hp := hstep.shape_post
    match hsh : s.shape with
    | 1 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub := by
        cases hacc with
        | step1Left _ _ _ hs => exact hs
        | step1Right hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      have hd0 := AggregateSpec.extractRecursiveChildDigest_of_accepted hp
      obtain ⟨jt, hlf⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.wrap (fun _ => by rw [hd0]) (fun _ => by rw [hd0]) jt, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlf]
    | 3 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child1.claimsBytes) sub := by
        cases hacc with
        | step1Right _ _ _ hs => exact hs
        | step1Left hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hpf, hcL, hcR⟩ := hp
      have hJ := pairFlat_joinRel_of_step com stmts hcov.1 hpf
      have hdL := extractLeafChildDigest_of_accepted hcL
      have hdR := AggregateSpec.extractRecursiveChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtR, hlfR⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.join (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0)) jtR hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfR]
    | 4 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub := by
        cases hacc with
        | step1Left _ _ _ hs => exact hs
        | step1Right hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hpf, hcL, hcR⟩ := hp
      have hJ := pairFlat_joinRel_of_step com stmts hcov.1 hpf
      have hdL := AggregateSpec.extractRecursiveChildDigest_of_accepted hcL
      have hdR := extractLeafChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtL, hlfL⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.join jtL (.leaf (extractLeafChildDigest s.child1.claimsBytes, some s.child1)) hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfL]
    | 7 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child1.claimsBytes) sub := by
        cases hacc with
        | step1Right _ _ _ hs => exact hs
        | step1Left hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hps, hcL, hcR⟩ := hp
      have hJ := pairStructural_joinRel_of_step com stmts hcov.1 hps
      have hdL := extractLeafChildDigest_of_accepted hcL
      have hdR := AggregateSpec.extractRecursiveChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtR, hlfR⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.join (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0)) jtR hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfR]
    | 8 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub := by
        cases hacc with
        | step1Left _ _ _ hs => exact hs
        | step1Right hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hps, hcL, hcR⟩ := hp
      have hJ := pairStructural_joinRel_of_step com stmts hcov.1 hps
      have hdL := AggregateSpec.extractRecursiveChildDigest_of_accepted hcL
      have hdR := extractLeafChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtL, hlfL⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.join jtL (.leaf (extractLeafChildDigest s.child1.claimsBytes, some s.child1)) hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfL]
    | 12 =>
      exact ⟨.leaf (outDig, none), by simp [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh]⟩
    | 14 =>
      have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
          (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub := by
        cases hacc with
        | step1Left _ _ _ hs => exact hs
        | step1Right hr0 _ _ _ => unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh] at hr0
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hdb, hc0, _, _, _⟩ := hp
      obtain ⟨hS, hA⟩ := dischargeBinding_stmt_eq_of_step stmts hcov.1 hdb
      have hd0 := AggregateSpec.extractRecursiveChildDigest_of_accepted hc0
      rw [← hd0] at hS hA
      obtain ⟨jt, hlf⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
      refine ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA]) jt, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlf]
    | 18 =>
      simp only [hsh] at hp
      obtain ⟨hde, _, _, _, _⟩ := hp
      obtain ⟨hk0, hc0, hS, hA⟩ := dischargeEval_stmt_eq_of_step stmts hcov.1 hde
      by_cases hk0eq : s.auxKind0 = 0
      · have hbf : (s.auxKind0 == 1) = false := by simp [hk0eq]
        simp only [hk0eq] at hc0 hS hA
        have hd0 := extractLeafChildDigest_of_accepted hc0
        rw [← hd0] at hS hA
        refine ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA])
            (.leaf (extractLeafChildDigest s.child0.claimsBytes, some s.child0)), ?_⟩
        simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hbf,
          Bool.false_eq_true, ↓reduceIte]
      · have hk0eq1 : s.auxKind0 = 1 := hk0.resolve_left hk0eq
        have hsub : AggregateSpec.AggregateRootAccepted allowedDigest
            (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub := by
          cases hacc with
          | step1Left _ _ _ hs => exact hs
          | step1Right hr0 _ _ _ =>
            unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh, hk0eq1] at hr0
        simp only [IsCheckEnvAggrTree, hsh, hk0eq1, beq_self_eq_true, ↓reduceIte] at hce
        simp only [hk0eq1] at hc0 hS hA
        have hd0 := AggregateSpec.extractRecursiveChildDigest_of_accepted hc0
        rw [← hd0] at hS hA
        obtain ⟨jt, hlf⟩ := aggrTreeWitness_toJoinTree com stmts sub hsub hcov.2 hce
        refine ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA]) jt, ?_⟩
        simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hk0eq1,
          beq_self_eq_true, ↓reduceIte, hlf]
    | 0 | 2 | 5 | 6 | 9 | 10 | 11 | 13 | 15 | 16 | 17 | _ + 19 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
  | outDig, .step2 s sub0 sub1, hacc, hcov, hce => by
    have hstep : AggregateSpec.AggregateStepAccepted allowedDigest outDig s := by
      cases hacc with | step2 _ _ hs _ _ => exact hs
    have hr0 : AggregatePure.stepHasRecChild0 s = 1 := by
      cases hacc with | step2 h0 _ _ _ _ => exact h0
    have hsub0 : AggregateSpec.AggregateRootAccepted allowedDigest
        (AggregatePure.extractRecursiveChildDigest s.child0.claimsBytes) sub0 := by
      cases hacc with | step2 _ _ _ h0 _ => exact h0
    have hsub1 : AggregateSpec.AggregateRootAccepted allowedDigest
        (AggregatePure.extractRecursiveChildDigest s.child1.claimsBytes) sub1 := by
      cases hacc with | step2 _ _ _ _ h1 => exact h1
    have hp := hstep.shape_post
    match hsh : s.shape with
    | 5 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hpf, hcL, hcR⟩ := hp
      have hJ := pairFlat_joinRel_of_step com stmts hcov.1 hpf
      have hdL := AggregateSpec.extractRecursiveChildDigest_of_accepted hcL
      have hdR := AggregateSpec.extractRecursiveChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtL, hlfL⟩ := aggrTreeWitness_toJoinTree com stmts sub0 hsub0 hcov.2.1 hce.1
      obtain ⟨jtR, hlfR⟩ := aggrTreeWitness_toJoinTree com stmts sub1 hsub1 hcov.2.2 hce.2
      refine ⟨.join jtL jtR hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfL, hlfR]
    | 9 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hps, hcL, hcR⟩ := hp
      have hJ := pairStructural_joinRel_of_step com stmts hcov.1 hps
      have hdL := AggregateSpec.extractRecursiveChildDigest_of_accepted hcL
      have hdR := AggregateSpec.extractRecursiveChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtL, hlfL⟩ := aggrTreeWitness_toJoinTree com stmts sub0 hsub0 hcov.2.1 hce.1
      obtain ⟨jtR, hlfR⟩ := aggrTreeWitness_toJoinTree com stmts sub1 hsub1 hcov.2.2 hce.2
      refine ⟨.join jtL jtR hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfL, hlfR]
    | 15 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hcb, hcL, hcR, _⟩ := hp
      have hJ := crossBinding_joinRel_of_step com stmts hcov.1 hcb
      have hdL := AggregateSpec.extractRecursiveChildDigest_of_accepted hcL
      have hdR := AggregateSpec.extractRecursiveChildDigest_of_accepted hcR
      rw [← hdL, ← hdR] at hJ
      obtain ⟨jtL, hlfL⟩ := aggrTreeWitness_toJoinTree com stmts sub0 hsub0 hcov.2.1 hce.1
      obtain ⟨jtR, hlfR⟩ := aggrTreeWitness_toJoinTree com stmts sub1 hsub1 hcov.2.2 hce.2
      refine ⟨.join jtL jtR hJ, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlfL, hlfR]
    | 18 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce
      simp only [hsh] at hp
      obtain ⟨hde, _, _, _, _⟩ := hp
      obtain ⟨hk0, hc0, hS, hA⟩ := dischargeEval_stmt_eq_of_step stmts hcov.1 hde
      have hk0eq : s.auxKind0 = 1 := by
        rcases hk0 with h0 | h1
        · unfold AggregatePure.stepHasRecChild0 at hr0; simp [hsh, h0] at hr0
        · exact h1
      simp only [hk0eq] at hc0 hS hA
      have hd0 := AggregateSpec.extractRecursiveChildDigest_of_accepted hc0
      rw [← hd0] at hS hA
      obtain ⟨jt, hlf⟩ := aggrTreeWitness_toJoinTree com stmts sub0 hsub0 hcov.2.1 hce
      refine ⟨.wrap (fun _ => by rw [hS]) (fun _ => by rw [hA]) jt, ?_⟩
      simp only [_root_.Aggr.JoinTree.leaves, aggrTreeCheckEnvLeaves, hsh, hlf]
    | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | _ + 19 =>
      simp only [IsCheckEnvAggrTree, hsh] at hce

/-- **In-order assumption discharge directly from `AggregateRootAccepted`:**
every `CheckEnv`-joinable `AggrTreeWitness` accepted by `verifyAggregateRoot` yields
`_root_.Aggr.InorderDischarged` on `aggrTreeCheckEnvLeaves outDig t` directly to
`aggrStmtSubjects dec outDig` and `aggrStmtAssumptions dec outDig`. -/
theorem aggrTreeWitness_inorderDischarged {tbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders}
    (com : AggregateSpec.AggrTreeCommitments tbl dec)
    (stmts : AggregateSpec.AggrTreeWireStmts tbl dec)
    {allowedDigest outDig : StarkWire.Digest32Words}
    {t : AggregatePure.AggrTreeWitness}
    (hacc : AggregateSpec.AggregateRootAccepted allowedDigest outDig t)
    (hcov : AggregateSpec.AggrTreeCovered tbl t)
    (hce : IsCheckEnvAggrTree t) :
    aggrTreeCheckEnvLeaves outDig t ≠ [] ∧
    _root_.Aggr.InorderDischarged
      (fun lf : StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness =>
        aggrStmtSubjects dec lf.1)
      (fun lf : StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness =>
        aggrStmtAssumptions dec lf.1)
      (aggrTreeCheckEnvLeaves outDig t)
      (aggrStmtSubjects dec outDig)
      (aggrStmtAssumptions dec outDig) := by
  obtain ⟨jt, hlf⟩ := aggrTreeWitness_toJoinTree com stmts t hacc hcov hce
  rw [← hlf]
  exact ⟨jt.leaves_ne_nil, jt.inorder_discharged⟩

/-- **Concrete cryptographic & seed binding for a leaf of `AggregatePure.AggrTreeWitness`:**
ties a `VerifiedLeafEntry` `e` directly to an extracted tree leaf `lf = (d, w?)`, the witness
preimage table `tbl`, and decoder `dec`:
1. `e.d.lo = digestWordsOfDigest32Words lf.1` (forcing `(b2m16PureAddr64 e.p.claim).lo = digestWordsOfDigest32Words lf.1`),
2. `byteArrayOfByteList e.p.claim ∈ tbl` (ties `e.p.claim` directly to `tbl`), and
3. every subject address decoded by `dec` for `lf.1` is one of `e.r.seeds` (discharging
   concrete `AddrStoredInEnv` automatically). -/
structure AggrTreeLeafEntryBound (tbl : List ByteArray) (dec : AggregateSpec.AggrTreeDecoders)
    (lf : StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness)
    (e : VerifiedLeafEntry) : Prop where
  digest_eq : e.d.lo = digestWordsOfDigest32Words lf.1
  claim_in_tbl : byteArrayOfByteList e.p.claim ∈ tbl
  subj_in_seeds : ∀ s, aggrStmtSubjects dec lf.1 s → WireLift.addr64OfAddress s ∈ e.r.seeds

/-- **Bound Pure `verifyAggregateRoot` Tree-Order Content-Fidelity Capstone
(`aggregate_fidelity_verifyAggregateRoot_pure`):**
genuinely bridges `AggregatePure.verifyAggregateRoot allowedDigest outClaimDigest t = 1`
(on any `CheckEnv`-joinable `t`) to multi-leaf owned-only advice-free content fidelity on the
exact left-to-right leaves `aggrTreeCheckEnvLeaves outClaimDigest t` extracted from `t`, with
ZERO unbound parameters, ZERO caller-supplied `hOrd`, and concrete `X.find?`-backed
`AddrStoredInEnv` storage! -/
theorem aggregate_fidelity_verifyAggregateRoot_pure (V : Type w) [SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : StarkWire.Digest32Words}
    {t : AggregatePure.AggrTreeWitness} {tbl : List ByteArray}
    (hok : AggregatePure.verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    (hcov : AggregateSpec.AggrTreeCovered tbl t)
    (hce : IsCheckEnvAggrTree t)
    (entryOf : (StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness) → VerifiedLeafEntry)
    (hBound : ∀ lf ∈ aggrTreeCheckEnvLeaves outClaimDigest t,
      AggrTreeLeafEntryBound tbl ctx.dec lf (entryOf lf))
    (hRootEmpty : ∀ x, ¬ aggrStmtAssumptions ctx.dec outClaimDigest x)
    (hBaseStep :
      let leaves := aggrTreeCheckEnvLeaves outClaimDigest t
      let rs := leaves.map (fun l => (entryOf l).r)
      ∀ lf ∈ leaves, ∀ X₀,
        AggrStateValid V rs X₀ →
        (∀ a, aggrStmtAssumptions ctx.dec lf.1 a → AddrStoredInEnv rs X₀ a) →
        LeafBase V (entryOf lf).r X₀) :
    let leaves := aggrTreeCheckEnvLeaves outClaimDigest t
    let rs := leaves.map (fun lf => (entryOf lf).r)
    let X := aggrEnv rs
    AggregateSpec.AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (AggregateSpec.PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) ∧
    leaves ≠ [] ∧
    EnvModelTU V .verified X ∧
    EnvModelT V .verified X ∧
    Nonempty (Ix.Kernel.Model V X) ∧
    ((∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
    AggrOwnedFidelity rs X ∧
    (∀ lf ∈ leaves,
      EnvExtCoherent (entryOf lf).r.env X ∧
      PublicFidelityFull (entryOf lf).r ∧
      (b2m16PureAddr64 (entryOf lf).p.claim).lo = digestWordsOfDigest32Words lf.1 ∧
      byteArrayOfByteList (entryOf lf).p.claim ∈ tbl ∧
      (∀ w, lf.2 = some w →
        AggregateSpec.TreeUsesChild t w ∧
        digestWordsOfDigest32Words (extractLeafChildDigest w.claimsBytes) = (entryOf lf).d.lo) ∧
      ((entryOf lf).r.kind = .eval → LeafEvalMeaning V (entryOf lf).r) ∧
      ((entryOf lf).r.kind = .binding → LeafBindingMeaning V (entryOf lf).r)) ∧
    (∀ s, aggrStmtSubjects ctx.dec outClaimDigest s → AddrStoredInEnv rs X s) := by
  obtain ⟨hAcc, hPure, hDeriv, hHolds⟩ :=
    AggregateSpec.verifyAggregateRoot_to_pureAcceptedAggrTree_on hok ctx hcov (fun _ _ => trivial)
  obtain ⟨hNe, hOrd⟩ := aggrTreeWitness_inorderDischarged ctx.com ctx.stmts hAcc hcov hce
  obtain ⟨hMU, hMT, hM, hCons, _, _, _, hFid, hLvs, hRoot⟩ :=
    aggregate_fidelity_of_inorder_stored V entryOf hOrd hRootEmpty
      (fun lf hlf => (hBound lf hlf).subj_in_seeds) hBaseStep
  refine ⟨hAcc, hPure, hDeriv, hHolds, hNe, hMU, hMT, hM, hCons, hFid, ?_, hRoot⟩
  intro lf hlf
  obtain ⟨hx, hpub, heval, hbind⟩ := hLvs lf hlf
  have hb := hBound lf hlf
  refine ⟨hx, hpub, (entryOf lf).claim_hash_eq.trans hb.digest_eq, hb.claim_in_tbl, ?_, heval, hbind⟩
  intro w hw
  rcases lf with ⟨d, w?⟩
  dsimp only at hw hb hlf ⊢
  subst hw
  obtain ⟨hUses, hExtDig⟩ := aggrTreeCheckEnvLeaves_child_uses hAcc hce d w hlf
  exact ⟨hUses, by rw [hExtDig, hb.digest_eq]⟩

/-! ## Section 4: Positive Non-Vacuity Controls & Axiom Hygiene Fences -/

private def smokeAggrEmptyRoleBytes : ByteList :=
  byteListOfNatList [0xE8, 0x03, 0x04, 0x00, 0x00]

private def smokeAggrPropDefBytes : ByteList :=
  byteListOfNatList [0xD0, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00]

private def smokeAggrParams : VerifyParams :=
  let roleAddr := b2m16PureAddr64 smokeAggrEmptyRoleBytes
  let constAddr := b2m16PureAddr64 smokeAggrPropDefBytes
  let claim :=
    byteListAppend (byteListOfNatList [228, 4, 3])
      (prependAddr64 specDigest64
        (prependAddr64 roleAddr
          (.cons 0 (prependAddr64 constAddr (.cons 0 .nil)))))
  { claim
    consts := [(constAddr.lo, smokeAggrPropDefBytes)]
    roles := [(roleAddr.lo, smokeAggrEmptyRoleBytes)] }

private def smokeAggrDigest : Addr64 :=
  b2m16PureAddr64 smokeAggrParams.claim

-- 1. Positive `aggrEnv` and concrete `X.find?` (`AddrStoredInEnv`) smoke control
#guard match leafRun? smokeAggrParams.index
    smokeAggrDigest.lo.w0 smokeAggrDigest.lo.w1 smokeAggrDigest.lo.w2 smokeAggrDigest.lo.w3
    smokeAggrDigest.lo.w4 smokeAggrDigest.lo.w5 smokeAggrDigest.lo.w6 smokeAggrDigest.lo.w7
    smokeAggrDigest.hi.w0 smokeAggrDigest.hi.w1 smokeAggrDigest.hi.w2 smokeAggrDigest.hi.w3
    smokeAggrDigest.hi.w4 smokeAggrDigest.hi.w5 smokeAggrDigest.hi.w6 smokeAggrDigest.hi.w7 with
  | some r =>
    let constAddr := b2m16PureAddr64 smokeAggrPropDefBytes
    (aggrEnv [r]).consts.length == r.env.consts.length &&
    r.env.consts.length > 0 &&
    ((aggrEnv [r]).find? (keyOfAddr r.rt constAddr)).isSome
  | none => false

-- 2. Positive cross-stack digest parity controls (`StarkWire` BLAKE3 & 64-byte `B2M16`)
#guard
  let ba := byteArrayOfByteList smokeAggrParams.claim
  (digestWordsOfDigest32Words
    (StarkWire.packDigest (StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba))) ==
   blake3PureWords smokeAggrParams.claim) &&
  (WireLift.digestWordsOfAddress (_root_.Address.b2m16Pure ba) == smokeAggrDigest.lo)

-- 3. Positive `aggrTreeCheckEnvLeaves` extraction control on a shape-0 wrap witness
#guard
  let dig := digest32WordsOfDigestWords smokeAggrDigest.lo
  let t : AggregatePure.AggrTreeWitness := .step0 AggregatePure.emptyStepWitness
  (aggrTreeCheckEnvLeaves dig t).length == 1 &&
  (aggrTreeCheckEnvLeaves dig t).head?.map Prod.fst == some dig

end IxCCAiur.Compression.AggrFidelityCore

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_via_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_via_treeOrder

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_VSet

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_stored

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_stored_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_of_inorder_stored_VSet

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggrTreeWitness_inorderDischarged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggrTreeWitness_inorderDischarged

/-- info: 'IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_verifyAggregateRoot_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.AggrFidelityCore.aggregate_fidelity_verifyAggregateRoot_pure
