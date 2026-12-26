import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.Range.ParseRange

/-! # Shard headers in an aggregation preamble

The active flags and log degrees are byte streams with separately decoded
counts. The digest cap has exactly one element, as enforced by the reader.
Every parsed list and the trailing stream survive the allocations that follow.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedHeaders

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open StarkWire
open Refine.Range hiding W
open Refine.SysDes (repList_nil_snoc repList_cons_snoc natV_succ_ne_zero natV_sub_one)

variable {s : ByteList} {sp v rest : SourceValue F} {h t : Heap F} {cs : List (Call F)}

private theorem byte (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_byte" [sp] h (.tuple [v, rest]) t cs) :
    (readU8 s).ok = 1 ∧ RepNat t (readU8 s).val v ∧ RepBytes t (readU8 s).rest rest := by
  obtain ⟨l, rfl, stream⟩ := hs
  obtain ⟨rfl, _, b, l', q, rfl, eq, next⟩ := Refine.Aggr.B2M16.read_byte_refines64 stream ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rw [SysDes.readU8_cons]
  exact ⟨rfl, ⟨rfl, lt_of_lt_of_le b.toNat_lt (by decide)⟩, l', rfl, next⟩

private def byteReader (active : Bool) : String :=
  if active then "Aggregation::aggr_read_bits_n" else "Aggregation::aggr_read_bytes_n"

private theorem vector (active : Bool) {n : Nat} (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W (byteReader active) [sp, natV n] h (.tuple [v, rest]) t cs) :
    (readU8VecN s n).ok = 1 ∧ RepNatList t (readU8VecN s n).val v ∧
      RepBytes t (readU8VecN s n).rest rest := by
  induction n generalizing s sp v rest h t cs with
  | zero =>
    have result :
        v = .ptr (.enum fieldNodeEnum) h.length ∧ rest = sp ∧
        t = h ++ [.construct fieldNodeEnum "Nil" []] := by
      rw [fieldNodeEnum_eq]
      cases active
      · cases «Aggregation::aggr_read_bytes_n».obs ob with
        | n0 _ _ eq alloc heap _ =>
          cases eq
          exact ⟨rfl, rfl, heap.trans alloc⟩
        | other => exact absurd (by simp) (by assumption : natV 0 ≠ (.field 0 : SourceValue F))
      · cases «Aggregation::aggr_read_bits_n».obs ob with
        | n0 _ _ eq alloc heap _ =>
          cases eq
          exact ⟨rfl, rfl, heap.trans alloc⟩
        | other => exact absurd (by simp) (by assumption : natV 0 ≠ (.field 0 : SourceValue F))
    obtain ⟨rfl, rfl, rfl⟩ := result
    rw [readU8VecN]
    exact ⟨rfl, repList_nil_snoc fieldNodeEnum RepNat h, hs.mono (Heap.Extends.snoc _ _)⟩
  | succ n ih =>
    have step : ∃ m q b sp' xs calls₁ calls₂,
        ObsFn W "Aggregation::aggr_read_byte" [sp] h (.tuple [b, sp']) m calls₁ ∧
        ObsFn W (byteReader active) [sp', natV n] m (.tuple [xs, rest]) q calls₂ ∧
        v = .ptr (.enum fieldNodeEnum) q.length ∧
        t = q ++ [.construct fieldNodeEnum "Cons" [b, xs]] := by
      rw [fieldNodeEnum_eq]
      cases active
      · cases «Aggregation::aggr_read_bytes_n».obs ob with
        | n0 _ z => exact (natV_succ_ne_zero hn z).elim
        | other _ _ _ _ _ _ _ _ _ _ _ rb sub loop eq alloc heap _ =>
          cases eq
          obtain rfl := natV_sub_one sub
          exact ⟨_, _, _, _, _, _, _, rb, loop, rfl, heap.trans alloc⟩
      · cases «Aggregation::aggr_read_bits_n».obs ob with
        | n0 _ z => exact (natV_succ_ne_zero hn z).elim
        | other _ _ _ _ _ _ _ _ _ _ _ _ _ _ rb sub loop eq alloc cast heap _ =>
          cases eq
          obtain rfl := natV_sub_one sub
          obtain ⟨rfl, rfl, _⟩ := Refine.Aggr.B2M16.to_field_refines64 cast
          exact ⟨_, _, _, _, _, _, _, rb, loop, rfl, heap.trans alloc⟩
    obtain ⟨_, _, _, _, _, _, _, rb, loop, rfl, rfl⟩ := step
    obtain ⟨ok, head, next⟩ := byte hs rb
    obtain ⟨ok', tail, rem⟩ := ih next (Nat.lt_of_succ_lt hn) loop
    simp only [readU8VecN, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ok', repList_cons_snoc repNat_mono (repNat_mono loop.heap_extends head) tail,
      rem.mono (Heap.Extends.snoc _ _)⟩

private theorem word (hs : RepBytes h s sp)
    (ob : ObsFn W "ProofDeserialize::read_u64" [sp] h (.tuple [v, rest]) t cs) :
    (readU64LE s).ok = 1 ∧ v = u64V (readU64LE s).val ∧ U64Ok (readU64LE s).val ∧
      RepBytes t (readU64LE s).rest rest := by
  obtain ⟨_, ok, _, eq, wf, next⟩ := ProofDeserialize.read_u64_refines hs ob.erase
  cases eq
  exact ⟨ok, rfl, wf, next⟩

private theorem digest (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_digest" [sp] h (.tuple [v, rest]) t cs) :
    (readDigest s).ok = 1 ∧ RepDigestP t (readDigest s).val v ∧
      RepBytes t (readDigest s).rest rest := by
  cases «Aggregation::aggr_read_digest».obs ob
  rename_i e₁ e₂ e₃ e₄ eq alloc heap _
  obtain ⟨ok₁, rfl, wf₁, s₁⟩ := word hs e₁
  obtain ⟨ok₂, rfl, wf₂, s₂⟩ := word s₁ e₂
  obtain ⟨ok₃, rfl, wf₃, s₃⟩ := word s₂ e₃
  obtain ⟨ok₄, rfl, wf₄, s₄⟩ := word s₃ e₄
  cases eq
  subst alloc heap
  refine ⟨by simp [readDigest, ok₁, ok₂, ok₃, ok₄], ?_, s₄.mono (Heap.Extends.snoc _ _)⟩
  exact ⟨_, by simp [digestValTy, u64V, Value.type, List.replicate],
    List.getElem?_concat_length, wf₁, wf₂, wf₃, wf₄⟩

private theorem cap (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_cap_n" [sp, .field 1] h (.tuple [v, rest]) t cs) :
    (readDigest s).ok = 1 ∧ RepMerkleCap t (.cons (readDigest s).val .nil) v ∧
      RepBytes t (readDigest s).rest rest := by
  cases «Aggregation::aggr_read_cap_n».obs ob with
  | n0 _ z => exact (one_ne_zero (Value.field.inj z)).elim
  | other _ _ _ _ _ _ _ _ _ _ _ read sub loop eq alloc heap _ =>
    have hz : _ = natV 0 := natV_sub_one (c := 0) (by simpa [natV] using sub)
    rw [hz] at loop
    obtain ⟨ok, ptr, next⟩ := digest hs read
    cases «Aggregation::aggr_read_cap_n».obs loop with
    | other _ _ _ _ _ _ _ _ _ _ nz => exact (nz (by simp)).elim
    | n0 _ _ nilEq nilAlloc nilHeap _ =>
      cases nilEq
      cases eq
      subst nilAlloc nilHeap alloc heap
      refine ⟨ok, ?_, next.mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))⟩
      unfold RepMerkleCap
      rw [digestPNodeEnum_eq]
      exact repList_cons_snoc repDigestP_mono (repDigestP_mono (Heap.Extends.snoc _ _) ptr)
        (repList_nil_snoc _ _ _)

private theorem count (hs : RepBytes h s sp)
    (ob : ObsFn W "ProofDeserialize::read_count" [sp] h (.tuple [v, rest]) t cs) :
    (readCountLax s).ok = 1 ∧ v = natV (readCountLax s).val ∧ Canon (readCountLax s).val ∧
      RepBytes t (readCountLax s).rest rest := by
  obtain ⟨_, ok, _, eq, lt, next⟩ := ProofDeserialize.read_count_refines hs ob.erase
  cases eq
  exact ⟨ok, rfl, lt_of_lt_of_le lt (by decide), next⟩

variable {n first : SourceValue F} {m : Heap F} {ds : List (Call F)}

private theorem countedVector (active : Bool) (hs : RepBytes h s sp)
    (cnt : ObsFn W "ProofDeserialize::read_count" [sp] h (.tuple [n, first]) m cs)
    (ob : ObsFn W (byteReader active) [first, n] m (.tuple [v, rest]) t ds) :
    (readU8VecLax s).ok = 1 ∧ RepNatList t (readU8VecLax s).val v ∧
      RepBytes t (readU8VecLax s).rest rest := by
  obtain ⟨ok, rfl, canon, next⟩ := count hs cnt
  simp only [readU8VecLax, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact vector active next canon ob

private theorem countedCap (hs : RepBytes h s sp)
    (cnt : ObsFn W "ProofDeserialize::read_count" [sp] h (.tuple [n, first]) m cs)
    (one : n = .field 1)
    (ob : ObsFn W "Aggregation::aggr_read_cap_n" [first, n] m (.tuple [v, rest]) t ds) :
    (readMerkleCapLax s).ok = 1 ∧ RepMerkleCap t (readMerkleCapLax s).val v ∧
      RepBytes t (readMerkleCapLax s).rest rest := by
  subst n
  obtain ⟨ok, eq, canon, next⟩ := count hs cnt
  have one' : (readCountLax s).val = 1 := natCast_inj canon (by unfold Canon p; decide)
    (by simpa [natV] using Value.field.inj eq.symm)
  obtain ⟨ok', result, rem⟩ := cap next ob
  simp [readMerkleCapLax, ok, one', ok', result, rem]

private theorem claimsEq (bs : ByteList) (n : Nat) :
    readClaimsNLax bs n = SysDes.readClaimsNLax bs n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [readClaimsNLax, SysDes.readClaimsNLax]
    simp only [ih]
    rfl

private theorem claims (hs : RepBytes h s sp)
    (ob : ObsFn W "StarkVerifier::read_claims" [sp] h (.tuple [v, rest]) t cs) :
    (readClaimsLax s).ok = 1 ∧ RepU64ListList t (readClaimsLax s).val v ∧
      RepBytes t (readClaimsLax s).rest rest := by
  obtain ⟨_, ok, _, _, eq, result, rem⟩ := StarkVerifier.read_claims_refines_lax ob hs
  cases eq
  have same : readClaimsLax s = SysDes.readClaimsLax s := by
    simp only [readClaimsLax, SysDes.readClaimsLax, claimsEq]
    rfl
  rw [same]
  exact ⟨ok, result, rem⟩

private theorem header (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_header" [sp] h (.tuple [v, rest]) t cs) :
    (readShardHeaderLax s).ok = 1 ∧ RepShardHeader t (readShardHeaderLax s).val v ∧
      RepBytes t (readShardHeaderLax s).rest rest := by
  cases «Aggregation::aggr_read_header».obs ob
  rename_i cnt₁ active cnt₂ one capRead cnt₃ logs claimRead eq heap _
  cases eq
  subst heap
  obtain ⟨ok₁, flags, next₁⟩ := countedVector true hs cnt₁ active
  obtain ⟨ok₂, digests, next₂⟩ := countedCap next₁ cnt₂ one capRead
  obtain ⟨ok₃, degrees, next₃⟩ := countedVector false next₂ cnt₃ logs
  obtain ⟨ok₄, rows, rem⟩ := claims next₃ claimRead
  have extend₂ := cnt₃.heap_extends.trans (logs.heap_extends.trans claimRead.heap_extends)
  have extend₁ := cnt₂.heap_extends.trans (capRead.heap_extends.trans extend₂)
  simp only [readShardHeaderLax, ok₁, ok₂, ok₃, ok₄, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, ⟨_, _, _, _, rfl, repNatList_mono extend₁ flags,
    repMerkleCap_mono extend₂ digests, repNatList_mono claimRead.heap_extends degrees, rows⟩,
    rem⟩

/-- The represented headers and remaining stream are the values decoded
from the preamble bytes, including the zero-count case. -/
theorem result {n : Nat} (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W "Aggregation::aggr_read_headers_n" [sp, natV n] h (.tuple [v, rest]) t cs) :
    (readShardHeaderVecNLax s n).ok = 1 ∧ RepShardHeaderList t (readShardHeaderVecNLax s n).val v ∧
      RepBytes t (readShardHeaderVecNLax s n).rest rest := by
  induction n generalizing s sp v rest h t cs with
  | zero =>
    cases «Aggregation::aggr_read_headers_n».obs ob with
    | n0 _ _ eq alloc heap _ =>
      cases eq
      subst alloc heap
      rw [readShardHeaderVecNLax]
      refine ⟨rfl, ?_, hs.mono (Heap.Extends.snoc _ _)⟩
      unfold RepShardHeaderList
      rw [headerNodeEnum_eq]
      exact repList_nil_snoc _ _ _
    | other _ _ _ _ _ _ _ _ _ _ nz => exact (nz (by simp)).elim
  | succ n ih =>
    cases «Aggregation::aggr_read_headers_n».obs ob with
    | n0 _ z => exact (natV_succ_ne_zero hn z).elim
    | other _ _ _ _ _ _ _ _ _ _ _ read sub loop eq alloc heap _ =>
      cases eq
      subst alloc heap
      obtain rfl := natV_sub_one sub
      obtain ⟨ok, head, next⟩ := header hs read
      obtain ⟨ok', tail, rem⟩ := ih next (Nat.lt_of_succ_lt hn) loop
      simp only [readShardHeaderVecNLax, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ok', ?_, rem.mono (Heap.Extends.snoc _ _)⟩
      unfold RepShardHeaderList at tail ⊢
      rw [headerNodeEnum_eq] at tail ⊢
      exact repList_cons_snoc repShardHeader_mono (repShardHeader_mono loop.heap_extends head) tail

/-- info: 'Refine.Aggr.FixedHeaders.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedHeaders
