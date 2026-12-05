import IxCCAiur.Compression.Refine.ProofDes.Wf
import Ix.Cert.MultiStarkSource.Obs.MProofDeserialize

/-! # Counted reader loops (`Refine.ProofDes.Loop`)

Every list reader of `ProofDeserialize` is a loop over a field counter:

```
fn read_x_vec_n(i: Field, n: Field) -> (Lists::List<X>, Field) {
  match n {
    0 => ((&(Lists::Node::Nil)), i),
    _ => { let (x, j) = read_x(i); let (rest, j2) = read_x_vec_n(j, n - 1);
           ((&(Lists::Node::Cons(x, rest))), j2) },
  }
}
```

`loop_shape` states what every such loop returns, from what one step returns: a list of `n.val`
elements, each a value the step returns, and the cursor after their bytes. Each step is
abstracted as `LoopStep`: the observed derivation either ends at `n = 0` with an empty list, or
reads one element `x` (represented by `R`, satisfying `P`, of `sz x` bytes) and recurses on
`n - 1` with a strictly shorter call list. -/

set_option autoImplicit false

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)

/-- The source world of the aggregator. -/
abbrev W := MultiStarkSource.Aggregate.W

/-- The decrement of a nonzero field element. -/
theorem val_sub_one {n : F} (hn : n ≠ 0) : (n - 1).val = n.val - 1 := by
  have h1 : (1 : F).val = 1 := ZMod.val_one _
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h | h
    · exact absurd ((ZMod.val_eq_zero n).mp h) hn
    · exact h
  rw [ZMod.val_sub (by omega), h1]

/-- **One step of a counted loop** `fname(i, n)`: at `n = 0` an empty list at the next cell;
otherwise one element `x` of `sz x` bytes, the loop on `n - 1` with fewer calls, and the
element's value `v` (built after the recursive call, e.g. stored behind a pointer) in a heap `m3`
extending the recursion's, before the `Cons` cell. -/
def LoopStep {α : Type} (fname enm : String) (R : Heap F → α → SourceValue F → Prop)
    (P : α → Prop) (sz : α → Nat) : Prop :=
  ∀ {i n : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
    ObsFn W fname [.field i, .field n] h r h' cs →
    (n = 0 ∧ r = .tuple [.ptr (.enum enm) h.length, .field i] ∧
        h' = h ++ [.construct enm "Nil" []]) ∨
    (n ≠ 0 ∧ ∃ (x : α) (m : Heap F) (res rest j2 : SourceValue F) (m2 : Heap F)
        (cs2 : List (Call F)) (m3 : Heap F) (v : SourceValue F),
      Heap.Extends h m ∧ P x ∧
      ObsFn W fname [.field (i + (sz x : F)), .field (n - 1)] m res m2 cs2 ∧
      cs2.length < cs.length ∧ res = .tuple [rest, j2] ∧ Heap.Extends m2 m3 ∧ R m3 x v ∧
      r = .tuple [.ptr (.enum enm) m3.length, j2] ∧
      h' = m3 ++ [.construct enm "Cons" [v, rest]])

/-- The bytes of a list of elements. -/
def sumSz {α : Type} (sz : α → Nat) (xs : List α) : Nat := (xs.map sz).sum

/-- **A counted loop's result**: a list of `n.val` elements satisfying `P`, represented in the
final heap, and the cursor after their bytes. -/
theorem loop_shape {α : Type} {fname enm : String} {R : Heap F → α → SourceValue F → Prop}
    {P : α → Prop} {sz : α → Nat} (hR : HeapMono₂ R) (step : LoopStep fname enm R P sz) :
    ∀ (k : Nat) {i n : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      cs.length ≤ k → ObsFn W fname [.field i, .field n] h r h' cs →
      Heap.Extends h h' ∧ ∃ (xs : List α) (ptr : SourceValue F), xs.length = n.val ∧
        (∀ x ∈ xs, P x) ∧ r = .tuple [ptr, .field (i + (sumSz sz xs : F))] ∧
        Aiur.Library.List.RepList enm R h' xs ptr := by
  intro k
  induction k with
  | zero =>
    intro i n h h' r cs hk ev
    rcases step ev with ⟨rfl, rfl, rfl⟩ | ⟨-, _, _, _, _, _, _, _, _, _, -, -, -, hlt, -⟩
    · exact ⟨Heap.Extends.snoc h _, [], .ptr (.enum enm) h.length, by simp, by simp,
        by simp [sumSz],
        RepLinkedList.nil (addr := h.length) (by simp)⟩
    · omega
  | succ k ih =>
    intro i n h h' r cs hk ev
    rcases step ev with ⟨rfl, rfl, rfl⟩ |
      ⟨hn, x, m, res, rest, j2, m2, cs2, m3, v, ext, hx, ev2, hlt, rfl, ext23, hv, rfl, rfl⟩
    · exact ⟨Heap.Extends.snoc h _, [], .ptr (.enum enm) h.length, by simp, by simp,
        by simp [sumSz],
        RepLinkedList.nil (addr := h.length) (by simp)⟩
    · obtain ⟨ext2, xs, ptr, hlen, hxs, hres, hrep⟩ := ih (by omega) ev2
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨hp, hj⟩ := hres
      subst hp hj
      have ext3 := Heap.Extends.snoc m3 (.construct enm "Cons" [v, rest])
      refine ⟨ext.trans (ext2.trans (ext23.trans ext3)), x :: xs, .ptr (.enum enm) m3.length,
        ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, hlen, val_sub_one hn]
        have : n.val ≠ 0 := fun h0 => hn ((ZMod.val_eq_zero n).mp h0)
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hxs y hy
      · simp only [sumSz, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc]
      · exact RepLinkedList.cons (by simp) (hR ext3 hv)
          (RepLinkedList.mono hR (ext23.trans ext3) hrep)

end Refine.ProofDes
