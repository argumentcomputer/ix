import IxCCAiur.Compression.Refine.Aggr.ShapesRep

import IxCCAiur.Compression.CompressWrapCoreSpec
import Ix.Cert.IxVMBridge.Digest
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.Lookup

/-! # The packed BLAKE3 digest of a stream against the mirror (`Refine.Aggregation`)

The aggregation shapes check a preimage by `Blake3::pack_digest(Blake3::hash(bytes)) == digest`
(`aggr_load_preimage`, the output-claim check of every shape); the mirror checks
`packDigest (blake3HashBytes bytes) == digest` (`AggregatePure.checkPreimageDigest`). Both are the
eight little-endian 32-bit words of BLAKE3 of the bytes:

* the deployed `Blake3::hash` returns the library model's chaining value `hashModel l`
  (`MultiStarkSource.Aggregate.Hash.hash_spec`), whose bytes are BLAKE3 for fewer than `2^64`
  bytes (`Aiur.Library.Blake3.hash_model_spec`);
* the mirror's `blake3HashBytes` has the same bytes (`CompressWrapSpec.blake3HashBytes_eq_pure`);
* a chaining value is determined by its bytes (`cv_eq_of_cvBytes`), and `Blake3::pack_digest`
  packs word `k` back to its value (`pack_digest_spec_ix`, proven directly from the `Blake3` and
  `UInt32` observation lemmas without importing `IxVMRefinement.Claim.Decode`). -/

set_option autoImplicit false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Transfer
open WireBridge (ofBytes byteListLen_ofBytes)

/-- **A packed digest** `[Field; 8]` as the deployed value. -/
def digestWV (w : Digest32Words) : SourceValue F :=
  .tuple [natV w.w0, natV w.w1, natV w.w2, natV w.w3, natV w.w4, natV w.w5, natV w.w6, natV w.w7]

/-! ## Chaining values and their bytes -/

/-- A word of a chaining value is the little-endian value of its four bytes. -/
theorem cv_word_toNat (cv : _root_.Blake3.Pure.CV) (k : Nat) (hk : k < 8) :
    (cv[k]).toNat = ((_root_.Blake3.Pure.cvBytes cv)[4 * k]'(by omega)).toNat +
      256 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 1]'(by omega)).toNat +
      65536 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 2]'(by omega)).toNat +
      16777216 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 3]'(by omega)).toNat := by
  have hw : (cv[k]).toNat < 4294967296 := (cv[k]).toNat_lt
  interval_cases k <;>
  · simp [_root_.Blake3.Pure.cvBytes, Vector.getElem_ofFn, _root_.Blake3.Pure.wordBytes]; omega

/-- A chaining value is determined by its bytes. -/
theorem cv_eq_of_cvBytes {cv cv' : _root_.Blake3.Pure.CV}
    (h : _root_.Blake3.Pure.cvBytes cv = _root_.Blake3.Pure.cvBytes cv') : cv = cv' := by
  apply Vector.ext
  intro k hk
  apply UInt32.toNat_inj.mp
  rw [cv_word_toNat cv k hk, cv_word_toNat cv' k hk, h]

/-- **The mirror's BLAKE3 is the library model**: on fewer than `2^64` bytes, the chaining
value of `blake3HashBytes` is `hashModel`. -/
theorem digest32ToCV_blake3HashBytes (l : List UInt8) (hl : l.length < 2 ^ 64) :
    CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes l)) =
      Aiur.Library.Blake3.hashModel l := by
  apply cv_eq_of_cvBytes
  have hlen : byteListLen (ofBytes l) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes]; omega
  have e := CompressWrapSpec.blake3HashBytes_eq_pure (validBytes_ofBytes l) hlen
  rw [toUInt8List_ofBytes] at e
  rw [Aiur.Library.Blake3.hash_model_spec l hl]
  exact e

/-! ## Fast world-agreement helpers via pre-proved lookup facts -/

private theorem closed_mono {w₁ w₂ : World F} {S₁ S₂ : String → Prop}
    (hsub : ∀ n, S₁ n → S₂ n) : ∀ {types : Types} {e : Generic.Expr F},
    Closed w₁ w₂ S₁ types e → Closed w₁ w₂ S₂ types e
  | _, _, .literal => .literal
  | _, _, .var => .var
  | _, _, .global agree body => .global agree fun p b hp hb => closed_mono hsub (body p b hp hb)
  | _, _, .globalNone => .globalNone
  | _, _, .tuple items => .tuple fun e he => closed_mono hsub (items e he)
  | _, _, .array items => .array fun e he => closed_mono hsub (items e he)
  | _, _, .repeat v => .repeat (closed_mono hsub v)
  | _, _, .index v => .index (closed_mono hsub v)
  | _, _, .slice v => .slice (closed_mono hsub v)
  | _, _, .construct items => .construct fun e he => closed_mono hsub (items e he)
  | _, _, .constructAs items => .constructAs fun e he => closed_mono hsub (items e he)
  | _, _, .record items => .record fun e he => closed_mono hsub (items e he)
  | _, _, .member v => .member (closed_mono hsub v)
  | _, _, .update items => .update fun e he => closed_mono hsub (items e he)
  | _, _, .builtin items => .builtin fun e he => closed_mono hsub (items e he)
  | _, _, .project v => .project (closed_mono hsub v)
  | _, _, .letValue pat v b => .letValue pat (closed_mono hsub v) (closed_mono hsub b)
  | _, _, .store v => .store (closed_mono hsub v)
  | _, _, .load v => .load (closed_mono hsub v)
  | _, _, .hint typed k => .hint typed (closed_mono hsub k)
  | _, _, .neg v => .neg (closed_mono hsub v)
  | _, _, .binary l r => .binary (closed_mono hsub l) (closed_mono hsub r)
  | _, _, .call callee items => .call (hsub _ callee) fun e he => closed_mono hsub (items e he)
  | _, _, .matchValue v pats bodies =>
    .matchValue (closed_mono hsub v) pats fun a ha => closed_mono hsub (bodies a ha)
  | _, _, .control b => .control (closed_mono hsub b)

private theorem agree_fn {s₁ s₂ : Source F} {S : List String} {name : String}
    {f g : SourceFunction F}
    (h₁ : s₁.program.sourceFunction? name = some f)
    (h₂ : s₂.program.sourceFunction? name = some g)
    (hfg : f = g)
    (hfree : f.params.all (fun p => coreFree p.2) = true)
    (hchk : chk s₁.world s₂.world S coreFree 0 f.types f.body = true) :
    (∀ args, s₁.world.prepare name args = s₂.world.prepare name args) ∧
    (∀ args types locals expr, s₁.world.prepare name args = .ok (types, locals, expr) →
      Closed s₁.world s₂.world (· ∈ S) types expr) := by
  refine ⟨fun args => ?_, fun args types locals expr hprep => ?_⟩
  · simp only [Source.world, sourceWorld, h₁, h₂, hfg]
    rw [← hfg]
    exact prepare_enums _ _ f hfree args
  · obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h₁ hprep
    exact chk_sound (fun T hT c => typed_agree T hT c)
      (source_constDepth s₁) (source_constDepth s₂) 0 _ _ hchk

/-! ## `Blake3::pack_digest` -/

/-- The functions and maps `Blake3::pack_digest` reaches in the aggregator. -/
def packDigestNames : List String :=
  multistark_closure% "Blake3::pack_digest"

private theorem packDigest_fn_agree (name : String) (hn : name ∈ packDigestNames) :
    (∀ args, MultiStarkSource.Aggregate.W.prepare name args = IxVM_A_Refinement.Blake3World.source.world.prepare name args) ∧
    (∀ args types locals expr, MultiStarkSource.Aggregate.W.prepare name args = .ok (types, locals, expr) →
      Closed MultiStarkSource.Aggregate.W IxVM_A_Refinement.Blake3World.source.world (· ∈ packDigestNames) types expr) := by
  simp only [packDigestNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact agree_fn MultiStarkSource.Aggregate.UInt8.to_field.lookup IxVM_A_Refinement.Blake3World.UInt8.to_field.lookup
      rfl (by simp [MultiStarkSource.Aggregate.UInt8.to_field, Ty.toCore, coreFree])
      (by decide)
  · exact agree_fn MultiStarkSource.Aggregate.UInt32.compact.lookup IxVM_A_Refinement.Blake3World.UInt32.compact.lookup
      rfl (by simp [MultiStarkSource.Aggregate.UInt32.compact, Ty.toCore, coreFree, coreFreeList])
      (by decide)
  · exact agree_fn MultiStarkSource.Aggregate.UInt32.compact_field.lookup IxVM_A_Refinement.Blake3World.UInt32.compact_field.lookup
      rfl (by simp [MultiStarkSource.Aggregate.UInt32.compact_field, Ty.toCore, coreFree])
      (by decide)
  · exact agree_fn MultiStarkSource.Aggregate.Blake3.pack_word.lookup IxVM_A_Refinement.Blake3World.Blake3.pack_word.lookup
      rfl (by simp [MultiStarkSource.Aggregate.Blake3.pack_word, Ty.toCore, coreFree, coreFreeList])
      (by decide)
  · exact agree_fn MultiStarkSource.Aggregate.Blake3.pack_digest.lookup IxVM_A_Refinement.Blake3World.Blake3.pack_digest.lookup
      rfl (by simp [MultiStarkSource.Aggregate.Blake3.pack_digest, Ty.toCore, coreFree, coreFreeList])
      (by decide)

/-- The aggregator's world and IxVM's agree on `Blake3::pack_digest`. -/
theorem packDigest_agree :
    Agree MultiStarkSource.Aggregate.W IxVM_A_Refinement.Blake3World.source.world (· ∈ packDigestNames) where
  prepare name hn := (packDigest_fn_agree name hn).1
  closed name hn := (packDigest_fn_agree name hn).2

/-- A historical BLAKE3 chaining value has eight words. Their indices embed into the full packer. -/
theorem packDigest_cvBytes (cv : _root_.Blake3.Pure.CV) (k : Fin 8) :
    IxVM.Refinement.packDigest ⟨⟨(_root_.Blake3.Pure.cvBytes cv).toArray⟩⟩ ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ =
      ((cv[k.val]).toNat : F) := by
  unfold IxVM.Refinement.packDigest
  dsimp only
  have getD_cv : ∀ m (hm : m < 32),
      ((⟨⟨(_root_.Blake3.Pure.cvBytes cv).toArray⟩⟩ : _root_.Address).hash.data.getD m 0) =
        (_root_.Blake3.Pure.cvBytes cv)[m] := by
    intro m hm
    simp [Array.getD, hm]
  have hk8 : k.val < 8 := k.isLt
  rw [getD_cv _ (by omega), getD_cv _ (by omega), getD_cv _ (by omega), getD_cv _ (by omega),
    cv_word_toNat cv k.val hk8]

private theorem pack_word_spec_ix {w : UInt32} {r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)}
    (ev : ObsFn IxVM_A_Refinement.Blake3World.source.world "Blake3::pack_word" [IxVM.Refinement.Ingress.wv w] h r h' calls) :
    r = .field (((_root_.Blake3.Pure.wordBytes w)[0].toNat +
      256 * (_root_.Blake3.Pure.wordBytes w)[1].toNat +
      65536 * (_root_.Blake3.Pure.wordBytes w)[2].toNat +
      16777216 * (_root_.Blake3.Pure.wordBytes w)[3].toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨cs4, v7, m9, cs17, ev19, ev6, _⟩ := IxVM.Refinement.Obs.«Blake3::pack_word».obs ev
  obtain ⟨rfl, rfl, _⟩ := IxVM.Refinement.Obs.«UInt32::compact_field».obs ev6
  obtain ⟨hr, rfl⟩ := IxVM.Refinement.Ingress.u32_compact
    (b0 := (_root_.Blake3.Pure.wordBytes w)[0]) (b1 := (_root_.Blake3.Pure.wordBytes w)[1])
    (b2 := (_root_.Blake3.Pure.wordBytes w)[2]) (b3 := (_root_.Blake3.Pure.wordBytes w)[3]) ev19
  rw [hr, Aiur.Library.Blake3.wordOfBytes_toNat]
  exact ⟨rfl, rfl⟩

private theorem wordBytes_packed (w : UInt32) :
    ((_root_.Blake3.Pure.wordBytes w)[0].toNat +
      256 * (_root_.Blake3.Pure.wordBytes w)[1].toNat +
      65536 * (_root_.Blake3.Pure.wordBytes w)[2].toNat +
      16777216 * (_root_.Blake3.Pure.wordBytes w)[3].toNat : Nat) = w.toNat := by
  have hw : w.toNat < 4294967296 := w.toNat_lt
  simp [_root_.Blake3.Pure.wordBytes]
  omega

theorem pack_digest_spec_ix {cv : _root_.Blake3.Pure.CV} {r : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn IxVM_A_Refinement.Blake3World.source.world "Blake3::pack_digest" [IxVM.Refinement.Ingress.vecV cv] h r h' calls) :
    r = .tuple [natV (cv[0]).toNat, natV (cv[1]).toNat, natV (cv[2]).toNat, natV (cv[3]).toNat,
                natV (cv[4]).toNat, natV (cv[5]).toNat, natV (cv[6]).toNat, natV (cv[7]).toNat] ∧
      h' = h := by
  obtain ⟨v3, v4, v5, v6, v7, v8, v9, v10, m13, cs21, v24, m36, cs44, v47, m59, cs67, v70,
    m82, cs90, v93, m105, cs113, v116, m128, cs136, v139, m151, cs159, v162, m174, cs182, v185,
    rfl, pr33, ev23, pr56, ev46, pr79, ev69, pr102, ev92, pr125, ev115, pr148, ev138, pr171,
    ev161, pr194, ev184, rfl, _⟩ := IxVM.Refinement.Obs.«Blake3::pack_digest».obs ev
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 0 (by decide)).symm.trans pr33)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 1 (by decide)).symm.trans pr56)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 2 (by decide)).symm.trans pr79)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 3 (by decide)).symm.trans pr102)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 4 (by decide)).symm.trans pr125)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 5 (by decide)).symm.trans pr148)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 6 (by decide)).symm.trans pr171)
  obtain rfl := IxVM.Refinement.Ingress.ok_inj ((IxVM.Refinement.Ingress.proj_vecV cv 7 (by decide)).symm.trans pr194)
  obtain ⟨hv3, rfl⟩ := pack_word_spec_ix ev23
  obtain ⟨hv4, rfl⟩ := pack_word_spec_ix ev46
  obtain ⟨hv5, rfl⟩ := pack_word_spec_ix ev69
  obtain ⟨hv6, rfl⟩ := pack_word_spec_ix ev92
  obtain ⟨hv7, rfl⟩ := pack_word_spec_ix ev115
  obtain ⟨hv8, rfl⟩ := pack_word_spec_ix ev138
  obtain ⟨hv9, rfl⟩ := pack_word_spec_ix ev161
  obtain ⟨hv10, rfl⟩ := pack_word_spec_ix ev184
  rw [hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10,
    wordBytes_packed, wordBytes_packed, wordBytes_packed, wordBytes_packed,
    wordBytes_packed, wordBytes_packed, wordBytes_packed, wordBytes_packed]
  exact ⟨rfl, rfl⟩

/-- **`Blake3::pack_digest` of `Blake3::hash`** on a stream of fewer than `2^64` bytes is the
mirror's packed digest `packDigest (blake3HashBytes bytes)`, in an extension of the heap. -/
theorem pack_hash_spec {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F}
    (hs : MultiStarkSource.Aggregate.Leaf.Stream h l s) (hl : l.length < 2 ^ 64)
    (evh : EvalFn MultiStarkSource.Aggregate.W "Blake3::hash" [s] h d h1)
    (evp : EvalFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [d] h1 r h2) :
    Heap.Extends h h2 ∧ r = digestWV (packDigest (blake3HashBytes (ofBytes l))) := by
  obtain ⟨ext1, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evh hs
  obtain ⟨cs, ob⟩ := (EvalFn.transfer packDigest_agree evp (by simp [packDigestNames])).observe
  obtain ⟨rfl, rfl⟩ := pack_digest_spec_ix ob
  refine ⟨ext1, ?_⟩
  have hcv := digest32ToCV_blake3HashBytes l hl
  rw [← hcv]
  simp only [digestWV, packDigest, CompressWrapSpec.digest32ToCV]
  rfl

/-! ## `Blake3::bytes_to_addr` -/

/-- The bytes of a chaining value, as a mirror address, are the mirror's digest words laid out
as bytes. -/
theorem addrDB_cvBytes (D : Digest32) :
    addrDB (_root_.Blake3.Pure.cvBytes (CompressWrapSpec.digest32ToCV D)) =
      digest32ToDigestBytes D := by
  have h0 := D.w0.toNat_lt
  have h1 := D.w1.toNat_lt
  have h2 := D.w2.toNat_lt
  have h3 := D.w3.toNat_lt
  have h4 := D.w4.toNat_lt
  have h5 := D.w5.toNat_lt
  have h6 := D.w6.toNat_lt
  have h7 := D.w7.toNat_lt
  simp [addrDB, _root_.Blake3.Pure.cvBytes, Vector.getElem_ofFn, _root_.Blake3.Pure.wordBytes,
    CompressWrapSpec.digest32ToCV, digest32ToDigestBytes, u64OfTwoU32, u64OfBytes]
  and_intros <;> omega

/-- The functions and maps `Blake3::bytes_to_addr` reaches in the aggregator. -/
def bytesToAddrNames : List String :=
  multistark_closure% "Blake3::bytes_to_addr" ++ [instanceName [] "Lists::is_empty" (some [.field])]

private theorem blake3Names_subset_bytesToAddrNames :
    ∀ n, n ∈ MultiStarkSource.Aggregate.Hash.blake3Names → n ∈ bytesToAddrNames := by
  intro n hn
  simp only [MultiStarkSource.Aggregate.Hash.blake3Names, bytesToAddrNames,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
  rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    simp

private theorem bytesToAddr_fn_agree (name : String) (hn : name ∈ bytesToAddrNames) :
    (∀ args, MultiStarkSource.Aggregate.W.prepare name args = IxVM_A_Refinement.Blake3World.source.world.prepare name args) ∧
    (∀ args types locals expr, MultiStarkSource.Aggregate.W.prepare name args = .ok (types, locals, expr) →
      Closed MultiStarkSource.Aggregate.W IxVM_A_Refinement.Blake3World.source.world (· ∈ bytesToAddrNames) types expr) := by
  by_cases hmem : name ∈ MultiStarkSource.Aggregate.Hash.blake3Names
  · exact ⟨MultiStarkSource.Aggregate.Hash.blake3_agree.prepare name hmem,
      fun args types locals expr hp =>
        closed_mono blake3Names_subset_bytesToAddrNames
          (MultiStarkSource.Aggregate.Hash.blake3_agree.closed name hmem args types locals expr hp)⟩
  · have hextra : name = "UInt32::to_bytes" ∨ name = "Blake3::digest_bytes" ∨
        name = "Blake3::bytes_to_addr" := by
      simp only [bytesToAddrNames, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hn
      rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | exact .inl rfl
        | exact .inr (.inl rfl)
        | exact .inr (.inr rfl)
        | exact absurd (by simp [MultiStarkSource.Aggregate.Hash.blake3Names]) hmem
    rcases hextra with rfl | rfl | rfl
    · exact agree_fn MultiStarkSource.Aggregate.UInt32.to_bytes.lookup IxVM_A_Refinement.Blake3World.UInt32.to_bytes.lookup
        rfl (by simp [MultiStarkSource.Aggregate.UInt32.to_bytes, Ty.toCore, coreFree, coreFreeList])
        (by decide)
    · exact agree_fn MultiStarkSource.Aggregate.Blake3.digest_bytes.lookup IxVM_A_Refinement.Blake3World.Blake3.digest_bytes.lookup
        rfl (by simp [MultiStarkSource.Aggregate.Blake3.digest_bytes, Ty.toCore, coreFree, coreFreeList])
        (by decide)
    · exact agree_fn MultiStarkSource.Aggregate.Blake3.bytes_to_addr.lookup IxVM_A_Refinement.Blake3World.Blake3.bytes_to_addr.lookup
        rfl (by simp [MultiStarkSource.Aggregate.Blake3.bytes_to_addr, Ty.toCore, coreFree])
        (by decide)

/-- The aggregator's world and IxVM's agree on `Blake3::bytes_to_addr`. -/
theorem bytesToAddr_agree :
    Agree MultiStarkSource.Aggregate.W IxVM_A_Refinement.Blake3World.source.world (· ∈ bytesToAddrNames) where
  prepare name hn := (bytesToAddr_fn_agree name hn).1
  closed name hn := (bytesToAddr_fn_agree name hn).2

private theorem digestV_type_local (d : Vector UInt8 32) :
    (IxVM.Refinement.Ingress.digestV d).type = addrTy := by
  rw [IxVM.Refinement.Ingress.digestV, Value.type, addrTy]
  congr 1
  apply List.ext_getElem
    (by simp only [List.length_map, Vector.length_toList, List.length_replicate])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_replicate, IxVM.Refinement.Ingress.bv, Value.type]

private theorem repAddressRef_of_load_digestV_local {h : Heap F} {r : SourceValue F}
    {d : Vector UInt8 32} (hl : loadValue h r = .ok (IxVM.Refinement.Ingress.digestV d)) :
    Aiur.Library.Bytes.RepAddressRef addrTy h d r := by
  cases r with
  | ptr ty n =>
    cases cell : h[n]? with
    | none => simp [loadValue, cell] at hl
    | some v =>
      by_cases ht : v.type = ty
      · subst ht
        have hv : v = IxVM.Refinement.Ingress.digestV d := by
          have e : loadValue h (.ptr v.type n) = .ok v := by
            simp [loadValue, cell, bind, Except.bind, pure, Except.pure]
          exact Except.ok.inj (e.symm.trans hl)
        subst hv
        rw [digestV_type_local]
        exact ⟨n, IxVM.Refinement.Ingress.digestV d, rfl, cell, rfl⟩
      · simp [loadValue, cell, ht, bind, Except.bind] at hl
  | _ => simp [loadValue] at hl

/-- **`Blake3::bytes_to_addr`** on a stream of fewer than `2^64` bytes stores the mirror's
`bytesToAddr` of the bytes, in an extension of the heap. -/
theorem bytes_to_addr_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    (hs : MultiStarkSource.Aggregate.Leaf.Stream h l s) (hl : l.length < 2 ^ 64)
    (ev : EvalFn MultiStarkSource.Aggregate.W "Blake3::bytes_to_addr" [s] h r h') :
    Heap.Extends h h' ∧ RepAddr h' (bytesToAddr (ofBytes l)) r := by
  obtain ⟨cs, ob⟩ := (EvalFn.transfer bytesToAddr_agree ev (by simp [bytesToAddrNames])).observe
  obtain ⟨ext, ld, -⟩ := IxVM.Refinement.Ingress.bytes_to_addr_spec hs ob
  refine ⟨ext, _, ?_, repAddressRef_of_load_digestV_local ld⟩
  rw [bytesToAddr, ← digest32ToCV_blake3HashBytes l hl, addrDB_cvBytes]

end Refine.Aggregation
