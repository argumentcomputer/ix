import IxCCAiur.Compression.Refine.Rep.Names
import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import IxCCAiur.Compression.Refine.SysDes.Claims
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # Stage-one pinned rows in the aggregation preamble -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedReadPins

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs hiding W
open StarkWire Refine.Range
open Aiur.Library.List
open Refine.SysDes (repList_cons_snoc repList_nil_snoc natV_sub_one natV_succ_ne_zero)
variable {s : ByteList} {sp pv rest : SourceValue F} {h t : Heap F} {cs : List (Call F)} {n : Nat}

private theorem coordinate {x v : SourceValue F} {m i j k u : Heap F}
    {a b c : List (Call F)}
    (hs : RepBytes h s sp)
    (read : ObsFn W "ProofDeserialize::read_u64" [sp] h (.tuple [x, rest]) m a)
    (lt : ObsFn W "Goldilocks::gl_lt_p" [x] i (.field 1) j b)
    (value : ObsFn W "Goldilocks::gl_val" [x] k v u c) :
    j = i ∧ u = k ∧ (readGlCanonical s).ok = 1 ∧
    v = natV (readGlCanonical s).val ∧ Canon (readGlCanonical s).val ∧
    RepBytes m (readGlCanonical s).rest rest := by
  obtain ⟨_, ok, _, eq, word, tail⟩ := ProofDeserialize.read_u64_refines hs read.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨rfl, valid⟩ := ProofDes.gl_lt_p_word word lt
  obtain ⟨small, test⟩ := valid rfl
  obtain ⟨rfl, rfl⟩ := ProofDes.gl_val_spec value
  simp only [readGlCanonical, ok, test, Nat.one_mul, beq_self_eq_true, ↓reduceIte,
    CompressWrapSpec.glValBytes_eq_mod, Nat.mod_eq_of_lt small]
  exact ⟨trivial, trivial, trivial, trivial, ProofDes.small_canon small, tail⟩

private theorem element (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_ext" [sp] h (.tuple [pv, rest]) t cs) :
    (readExtGl s).ok = 1 ∧ RepExt t (readExtGl s).val pv ∧
      RepBytes t (readExtGl s).rest rest := by
  cases «Aggregation::aggr_read_ext».obs ob
  rename_i ra rb rc la ea lb eb lc ec out va vb vc ht _
  subst ea eb ec ht
  obtain ⟨rfl, rfl, oa, pa, ca, sa⟩ := coordinate hs ra la va
  obtain ⟨rfl, rfl, okB, pb, cb, sb⟩ := coordinate sa rb lb vb
  obtain ⟨rfl, rfl, oc, pc, cc, sc⟩ := coordinate sb rc lc vc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at out
  obtain ⟨rfl, rfl⟩ := out
  subst pa pb pc
  simp only [readExtGl, oa, okB, oc, Nat.one_mul, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, ⟨rfl, ca, cb, cc⟩, sc⟩

private theorem elements (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W "Aggregation::aggr_read_exts_n" [sp, natV n] h (.tuple [pv, rest]) t cs) :
    (readExtVecN s n).ok = 1 ∧ RepExtList t (readExtVecN s n).val pv ∧
      RepBytes t (readExtVecN s n).rest rest := by
  induction n generalizing s sp pv rest h t cs with
  | zero =>
    cases «Aggregation::aggr_read_exts_n».obs ob with
    | other => exact absurd (by simp) (by assumption : natV 0 ≠ (.field 0 : SourceValue F))
    | n0 m _ eq hm ht _ =>
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [readExtVecN]
      refine ⟨rfl, ?_, RepBytes.mono (Heap.Extends.snoc _ _) hs⟩
      unfold RepExtList
      rw [extNodeEnum_eq]
      exact repList_nil_snoc _ _ _
  | succ n ih =>
    cases «Aggregation::aggr_read_exts_n».obs ob with
    | n0 => exact (natV_succ_ne_zero hn (by assumption)).elim
    | other =>
      rename_i head sub tail eq hm ht _
      obtain rfl := natV_sub_one sub
      obtain ⟨ok, item, next⟩ := element hs head
      obtain ⟨done, items, finish⟩ := ih next (Nat.lt_of_succ_lt hn) tail
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [readExtVecN]
      simp only [ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨done, ?_, RepBytes.mono (Heap.Extends.snoc _ _) finish⟩
      unfold RepExtList at items ⊢
      rw [extNodeEnum_eq] at items ⊢
      exact repList_cons_snoc repExt_mono (repExt_mono tail.heap_extends item) items

private theorem rows (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W "Aggregation::aggr_read_pin_rows_n" [sp, natV n] h (.tuple [pv, rest]) t cs) :
    (readExtVecVecNLax s n).ok = 1 ∧ RepExtListList t (readExtVecVecNLax s n).val pv ∧
      RepBytes t (readExtVecVecNLax s n).rest rest := by
  induction n generalizing s sp pv rest h t cs with
  | zero =>
    cases «Aggregation::aggr_read_pin_rows_n».obs ob with
    | other => exact absurd (by simp) (by assumption : natV 0 ≠ (.field 0 : SourceValue F))
    | n0 m _ eq hm ht _ =>
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [readExtVecVecNLax]
      refine ⟨rfl, ?_, RepBytes.mono (Heap.Extends.snoc _ _) hs⟩
      unfold RepExtListList
      rw [extListNodeEnum_eq]
      exact repList_nil_snoc _ _ _
  | succ n ih =>
    cases «Aggregation::aggr_read_pin_rows_n».obs ob with
    | n0 => exact (natV_succ_ne_zero hn (by assumption)).elim
    | other =>
      rename_i count head sub tail eq hm ht _
      obtain rfl := natV_sub_one sub
      obtain ⟨_, cnt, _, pair, fit, bytes⟩ := ProofDeserialize.read_count_refines hs count.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      have canon : Canon (SysDes.readCountLax s).val := ProofDes.small_canon (by omega)
      obtain ⟨ok, item, next⟩ := elements bytes canon head
      obtain ⟨done, items, finish⟩ := ih next (Nat.lt_of_succ_lt hn) tail
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [show SysDes.readCountLax s = readCountLax s from rfl] at cnt ok done item items finish
      rw [readExtVecVecNLax]
      simp only [readExtVecLax, cnt, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨done, ?_, RepBytes.mono (Heap.Extends.snoc _ _) finish⟩
      unfold RepExtListList at items ⊢
      rw [extListNodeEnum_eq] at items ⊢
      exact repList_cons_snoc repExtList_mono (repExtList_mono tail.heap_extends item) items

theorem result (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W "Aggregation::aggr_read_pins_n" [sp, natV n] h (.tuple [pv, rest]) t cs) :
    (readOpenedRoundNLax s n).ok = 1 ∧ RepOpenedRound t (readOpenedRoundNLax s n).val pv ∧
      RepBytes t (readOpenedRoundNLax s n).rest rest := by
  induction n generalizing s sp pv rest h t cs with
  | zero =>
    cases «Aggregation::aggr_read_pins_n».obs ob with
    | other => exact absurd (by simp) (by assumption : natV 0 ≠ (.field 0 : SourceValue F))
    | n0 m _ eq hm ht _ =>
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [readOpenedRoundNLax]
      refine ⟨rfl, ?_, RepBytes.mono (Heap.Extends.snoc _ _) hs⟩
      unfold RepOpenedRound
      rw [roundNodeEnum_eq]
      exact repList_nil_snoc _ _ _
  | succ n ih =>
    cases «Aggregation::aggr_read_pins_n».obs ob with
    | n0 => exact (natV_succ_ne_zero hn (by assumption)).elim
    | other =>
      rename_i count head sub tail eq hm ht _
      obtain rfl := natV_sub_one sub
      obtain ⟨_, cnt, _, pair, fit, bytes⟩ := ProofDeserialize.read_count_refines hs count.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      have canon : Canon (SysDes.readCountLax s).val := ProofDes.small_canon (by omega)
      obtain ⟨ok, item, next⟩ := rows bytes canon head
      obtain ⟨done, items, finish⟩ := ih next (Nat.lt_of_succ_lt hn) tail
      subst ht hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [show SysDes.readCountLax s = readCountLax s from rfl] at cnt ok done item items finish
      rw [readOpenedRoundNLax]
      simp only [cnt, ok, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨done, ?_, RepBytes.mono (Heap.Extends.snoc _ _) finish⟩
      unfold RepOpenedRound at items ⊢
      rw [roundNodeEnum_eq] at items ⊢
      exact repList_cons_snoc repExtListList_mono (repExtListList_mono tail.heap_extends item) items

/-- info: 'Refine.Aggr.FixedReadPins.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedReadPins
