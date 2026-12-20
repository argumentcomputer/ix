import IxVM_A_Refinement.Ordinary.PhysicalRows
import IxVM_A_Refinement.Lib.Words

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def DigestAt (h : Heap F) (ptr : SV) (raw : ByteArray) : Prop :=
  ∃ (v : SV) (bytes : List UInt8), raw = ⟨bytes.toArray⟩ ∧ loadValue h ptr = .ok v ∧
    ∀ i, (hi : i < 32) → projectValue v i = .ok (Ingress.bv (Blake3.Pure.digest bytes)[i])

theorem DigestAt.eq {h : Heap F} {ptr : SV} {raw : ByteArray} {a : ByteAddr}
    (digest : DigestAt h ptr raw) (base : AddressRef h a ptr) :
    _root_.Address.blake3Pure raw = Core.ixAddr a := by
  obtain ⟨_, _, rfl, loaded, projections⟩ := digest
  rw [Ingress.blake3Pure_eq, Ingress.digest_eq_of_proj (Ingress.load_repAddressRef base loaded) projections]
  rfl

/-- `Ingress::load_verified_constant` on any argument: the run hashed fewer than `2^32` bytes
that decode exactly to a record the returned value represents. -/
private theorem lvc_decode_any {a r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Ingress::load_verified_constant" [a] h r h' cs) :
    ∃ (raw : ByteArray) (c : Ixon.Constant), raw.size < 4294967296 ∧ DigestAt h a raw ∧ Hashed cs raw ∧
      Ixon.deConstantExact raw = .ok c ∧ Ingress.RepConstant h' c r := by
  obtain ⟨v1, m14, cs24, x_idx, x_len, v55, m56, cs66, v92, m93, cs103, m123, cs133, x_constant,
    x_rest, ld11, -⟩ := Obs.«Ingress::load_verified_constant».obs ev
  obtain ⟨bytes, inp, rest, m, cs', length, -, hst, hashed, pins, hget, hrest, -⟩ :=
    Ingress.load_verified_constant_spec ld11 ev
  have hst0 : Ingress.Stream m (bytes.drop 0) inp := by
    rw [List.drop_zero]
    exact hst
  obtain ⟨-, c, n, cVal, restPtr, hok, heq, -, -, -, -, -, cRep, hdropRep⟩ :=
    Ingress.get_constant_spec hst0 hget
  simp only [Nat.zero_add] at hok hdropRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨_, _⟩ := heq
  subst cVal restPtr
  have hdrop_nil : bytes.drop n = [] := Ingress.repList_nil_of_load hdropRep hrest
  have hlen_le : bytes.length ≤ n := List.drop_eq_nil_iff.mp hdrop_nil
  have hspan := Ixon.Verify.ConstantBounds.getConstant_bound
    { idx := 0, bytes := ⟨bytes.toArray⟩ } { idx := n, bytes := ⟨bytes.toArray⟩ } c
    (Nat.zero_le _) hok
  have hn_le : n ≤ bytes.length := by simpa [ByteArray.size] using hspan.within
  have hn_eq : n = (⟨bytes.toArray⟩ : ByteArray).size := by
    simp only [ByteArray.size, List.size_toArray]
    omega
  have hexact : Ixon.deConstantExact ⟨bytes.toArray⟩ = .ok c := by
    unfold Ixon.deConstantExact Ixon.runGetExact EStateM.run
    rw [hok]
    simp [hn_eq]
  exact ⟨⟨bytes.toArray⟩, c, by simpa only [ByteArray.size, List.size_toArray] using length,
    ⟨_, _, rfl, ld11, pins⟩, hashed, hexact, cRep⟩

private theorem convert_definition_ne_induct {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_definition" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] h r h' cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Induct" vs := by
  intro hr
  match Obs.«Convert::convert_definition».obs ev with
  | .Definition (he242 := he) .. | .Opaque (he329 := he) .. | .Theorem (he373 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_axiom_ne_induct {a₁ a₂ a₃ a₄ a₅ a₆ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_axiom" [a₁, a₂, a₃, a₄, a₅, a₆] h r h' cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Induct" vs := by
  intro hr
  match Obs.«Convert::convert_axiom».obs ev with
  | .run (he107 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_quotient_ne_induct {a₁ a₂ a₃ a₄ a₅ a₆ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_quotient" [a₁, a₂, a₃, a₄, a₅, a₆] h r h' cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Induct" vs := by
  intro hr
  match Obs.«Convert::convert_quotient».obs ev with
  | .run (he107 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_constructor_ne_induct {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_constructor" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉] h r h'
      cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Induct" vs := by
  intro hr
  match Obs.«Convert::convert_constructor».obs ev with
  | .run (he134 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

private theorem convert_recursor_ne_induct {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "Convert::convert_recursor" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉] h r h'
      cs)
    (vs : List (SourceValue F)) : r ≠ .construct "KernelTypes::KConstantInfo" "Induct" vs := by
  intro hr
  match Obs.«Convert::convert_recursor».obs ev with
  | .run (he237 := he) .. =>
    rw [hr] at he
    injection he with _ htag _
    exact absurd htag (by decide)

/-- An inductive target always comes from a checked inductive projection.
Even an arbitrary input pointer determines the owner by the record's
serialized projection, and the owner must itself load successfully. -/
theorem targetParent {x_addr r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (bounded : Bounded calls)
    (ev : ObsFn Obs.W "Ingress::get_ci" [x_addr] h r h' calls)
    {nl ty np ni nc u x_blk idx : SourceValue F}
    (hld : loadValue h' r = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [nl, ty, np, ni, nc, u, x_blk, idx])) :
    ∃ (b : ByteAddr) (bytes raw : ByteArray) (c : Ixon.Constant) (ip : Ixon.InductiveProj)
      (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
      AddressRef h' b x_blk ∧
      raw.size < 4294967296 ∧ DigestAt h x_addr raw ∧ Hashed calls raw ∧ Ixon.deConstantExact raw = .ok c ∧
      c.info = .iPrj ip ∧ ip.block = Core.ixAddr b ∧
      Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
      Ixon.deConstantExact bytes = .ok cb ∧ cb.info = .muts ms ∧
      ms[ip.idx.toNat]? = some (.indc ind) ∧ ip.idx.toNat < 72057594037927936 ∧
      ind.ctors.size < 72057594037927936 ∧ ind.indices.toNat < 72057594037927936 ∧ idx = .field (ip.idx.toNat : F) ∧
      nc = .field (ind.ctors.size : F) ∧ ni = .field (ind.indices.toNat : F) ∧
      nl = .field (ind.lvls.toNat : F) ∧ np = .field (ind.params.toNat : F) ∧
      ind.lvls.toNat < 4294967296 ∧ ind.params.toNat < 72057594037927936 ∧
      ∃ blobs, Ingress.HashedPairs calls blobs ∧
        Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs (Core.ixAddr b) ms.toList)
          cb.univs.toList cb.sharing.toList blobs h' 4294967295 ind.typ ty := by
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (he219 := hr) (hm218 := hh) (ev225 := conv) .. =>
    rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
    exact absurd (Except.ok.inj hld) (convert_definition_ne_induct conv _)
  | .Defn_other (he340 := hr) (hm339 := hh) (ev346 := conv) .. =>
    rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
    exact absurd (Except.ok.inj hld) (convert_definition_ne_induct conv _)
  | .Axio (he441 := hr) (hm440 := hh) (ev447 := conv) .. =>
    rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
    exact absurd (Except.ok.inj hld) (convert_axiom_ne_induct conv _)
  | .Quot (he532 := hr) (hm531 := hh) (ev538 := conv) .. =>
    rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
    exact absurd (Except.ok.inj hld) (convert_quotient_ne_induct conv _)
  | .Recr (he981 := hr) (hm980 := hh) (ev987 := conv) .. =>
    rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
    exact absurd (Except.ok.inj hld) (convert_recursor_ne_induct conv _)
  | .DPrj (ev650 := ev650) .. =>
    match Obs.«Ingress::get_ci_dprj».obs ev650 with
    | .run (he230 := hr) (hm229 := hh) (ev236 := conv) .. =>
      rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
      exact absurd (Except.ok.inj hld) (convert_definition_ne_induct conv _)
  | .CPrj (ev800 := ev800) .. =>
    match Obs.«Ingress::get_ci_cprj».obs ev800 with
    | .run (he251 := hr) (hm250 := hh) (ev257 := conv) .. =>
      rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
      exact absurd (Except.ok.inj hld) (convert_constructor_ne_induct conv _)
  | .RPrj (ev896 := ev896) .. =>
    match Obs.«Ingress::get_ci_rprj».obs ev896 with
    | .run (he170 := hr) (hm169 := hh) (ev176 := conv) .. =>
      rw [hr, hh, Aiur.Generic.Refinement.Stream.loadValue_snoc] at hld
      exact absurd (Except.ok.inj hld) (convert_recursor_ne_induct conv _)
  | .IPrj (m2 := m2) (x_idx := x_idx) (x_block_addr := x_blk') (cs718 := csi) (v722 := v722)
      (m731 := m731) (cs12 := cs12) (ev14 := ev14) (ev741 := ev741) (ev720 := ev720)
      (hc750 := hc) .. =>
    obtain ⟨raw, c₀, hsz, digest, hh, hx, cRep⟩ := lvc_decode_any ev14
    obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfo, -, -, -, -⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨⟨idx', blk⟩, hci, hx_idx, hblk_ix⟩ := Ingress.repConstantInfo_iPrj_inv hinfo
    have hx_idx' : x_idx = TagN.u64Value idx'.toNat := hx_idx
    subst hx_idx'
    obtain ⟨hidx56, hv722, hm731⟩ :=
      Lib.u64_to_field_spec (Deserialize.repU64_u64Value m2 idx') ev741
    subst v722 m731
    obtain ⟨b, hb_eq, hb_rep⟩ := Ingress.repIxonAddressRef_to_core_ing hblk_ix
    have hb_eq' : Core.ixAddr b = blk := hb_eq

    have hsubi : ∀ x ∈ csi, x ∈ calls := by rw [hc]; intro x hit; simp [hit]
    have hsub12 : ∀ x ∈ cs12, x ∈ calls := by rw [hc]; intro x hit; simp [hit]
    obtain ⟨_, _, bytes, cb, ms, ind, _, _, hashed, hash, decoded, _, shape, mem,
      pairs, loaded, rawRep⟩ := Ingress.get_ci_iprj_spec (RomBound.bounded_mono bounded hsubi) hb_rep ev720
    rw [Ingress.val_cast_u56_ing hidx56] at mem rawRep
    obtain ⟨levelSmall, paramSmall, indexSmall, count, _, _, _, b', same, base, represented, rawType⟩ := rawRep
    have args := (Value.construct.inj ((Except.ok.inj (hld.symm.trans loaded)).trans represented)).2.2
    simp only [List.cons.injEq] at args
    obtain ⟨levels, typeEq, params, indices, ctors, _, ptr, slot, _⟩ := args
    rw [ptr, typeEq]
    rw [← same] at rawType
    exact ⟨b', bytes, raw, c₀, ⟨idx', blk⟩, cb, ms, ind, base, hsz, digest,
      Core.hashed_mono hsub12 hh, hx, hci, hb_eq'.symm.trans same.symm,
      Core.hashed_mono hsubi hashed, hash.trans same.symm, decoded, shape,
      by rwa [← Array.getElem?_toList], hidx56, count, indexSmall, slot, ctors, indices,
      levels, params, levelSmall, paramSmall, _, Ingress.HashedPairs.sub hsubi pairs, rawType⟩

end IxVM_A.Ordinary
