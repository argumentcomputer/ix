import IxCCAiur.Compression.Refine.Mmcs.Pcs
import Ix.Cert.MultiStarkSource.Obs.MMmcs

/-! # Sorting the MMCS frontier against the mirror (`Refine.Mmcs.Frontier`)

* `frontier_split_refines`: `Mmcs::frontier_split` is `CompressWrapPure.frontierSplit`;
* `frontier_merge_refines`: `Mmcs::frontier_merge` is `frontierMergeFuel fuel` for every
  `fuel ≥ len xs + len ys + 1`, and the mirror accepts;
* `frontier_sort_refines`: `Mmcs::frontier_sort` is `frontierSortFuel fuel` for every
  `fuel ≥ len xs`, and the mirror accepts.

**Fuel.** The deployed functions recurse on the lists; the mirror's merge and sort carry fuel and
give up (merge: `ok = 0`; sort: the list unsorted) when it runs out. Every merge step consumes
one node of `xs ++ ys` and the last step needs one more unit, so `len xs + len ys + 1` suffices;
every sort level halves a list of at least two nodes (`frontierSplit_len`), so the length
suffices. The mirror's own choices meet these bounds: `frontierSortFuel` merges with
`len sl + len sr + 1`, and `mmcsVerifyMulti` sorts with `len + 2`. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.LeafHash (sub_eval)

/-! ## The mirror's lists -/

theorem frontierLen_cons (x : FrontierNode) (l : FrontierList) :
    frontierLen (.cons x l) = frontierLen l + 1 := by
  rw [frontierLen]; omega

theorem frontierLen_nil : frontierLen .nil = 0 := by rw [frontierLen]

theorem frontierSplit_len : ∀ xs : FrontierList,
    frontierLen (frontierSplit xs).left + frontierLen (frontierSplit xs).right = frontierLen xs ∧
      frontierLen (frontierSplit xs).right ≤ frontierLen (frontierSplit xs).left ∧
      frontierLen (frontierSplit xs).left ≤ frontierLen (frontierSplit xs).right + 1
  | .nil => by simp [frontierSplit, frontierLen_nil]
  | .cons x .nil => by simp [frontierSplit, frontierLen_nil, frontierLen_cons]
  | .cons x (.cons y tail) => by
    have ih := frontierSplit_len tail
    simp only [frontierSplit, frontierLen_cons]
    omega

/-- What a frontier pointer loads. -/
theorem RepFrontier.inv {h : Heap F} {xs : FrontierList} {p w : SourceValue F}
    (hr : RepFrontier h xs p) (hl : loadValue h p = .ok w) :
    (xs = .nil ∧ w = .construct frontierNodeEnum "Nil" []) ∨
      ∃ x xs' hv tp, xs = .cons x xs' ∧ w = .construct frontierNodeEnum "Cons" [hv, tp] ∧
        RepNode h x hv ∧ RepFrontier h xs' tp := by
  cases xs with
  | nil =>
    rcases repList_inv hr hl with ⟨-, hw⟩ | ⟨_, _, _, _, he, -⟩
    · exact .inl ⟨rfl, hw⟩
    · simp [nodesL] at he
  | cons x xs =>
    rcases repList_inv hr hl with ⟨he, -⟩ | ⟨y, ys, hv, tp, he, hw, hy, ht⟩
    · simp [nodesL] at he
    · simp only [nodesL, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ⟨x, xs, hv, tp, rfl, hw, hy, ht⟩

theorem repFrontier_nil (h : Heap F) :
    RepFrontier (h ++ [.construct frontierNodeEnum "Nil" []]) .nil
      (.ptr (.enum frontierNodeEnum) h.length) :=
  repList_snoc_nil h

theorem repFrontier_cons {h : Heap F} {x : FrontierNode} {xs : FrontierList} {hv tp : SourceValue F}
    (hx : RepNode h x hv) (ht : RepFrontier h xs tp) :
    RepFrontier (h ++ [.construct frontierNodeEnum "Cons" [hv, tp]]) (.cons x xs)
      (.ptr (.enum frontierNodeEnum) h.length) :=
  repList_snoc_cons repNode_mono hx ht

/-! ## `Mmcs::frontier_split` -/

theorem frontier_split_obs : ∀ (xs : FrontierList) {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepFrontier h xs v →
    ObsFn W "Mmcs::frontier_split" [v] h r h' cs →
    Heap.Extends h h' ∧ ∃ lp rp, r = .tuple [lp, rp] ∧
      RepFrontier h' (frontierSplit xs).left lp ∧ RepFrontier h' (frontierSplit xs).right rp
  | xs, v, r, h, h', cs, hx, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_split».obs ev with
      ⟨m1, m2, ld, hr, h1, h2, hh, -⟩ |
      ⟨x, rest, mg, mo, mb, ld, ldr, hr, hg, ho, hb, hh, -⟩ |
      ⟨x, rest, y, tail, m1, cs1, left, right, m2, m3, ld, ldr, evs, hr, h2, h3, hh, -⟩
    · rcases RepFrontier.inv hx ld with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr h1 h2 hh
        refine ⟨ext, _, _, rfl, ?_, repFrontier_nil _⟩
        exact repFrontier_mono (Heap.Extends.snoc _ _) (repFrontier_nil h)
      · ctor_absurd he
    · rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, hw, hn, ht⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      rcases RepFrontier.inv ht ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr hg ho hb hh
        refine ⟨ext, _, _, rfl, ?_, repFrontier_nil _⟩
        refine repFrontier_mono (Heap.Extends.snoc _ _) ?_
        exact repFrontier_cons (repNode_mono (Heap.Extends.snoc _ _) hn) (repFrontier_nil h)
      · ctor_absurd he
    · rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, hw, hn, ht⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      rcases RepFrontier.inv ht ldr with ⟨-, he⟩ | ⟨y0, tl, hv', tp', rfl, hw', hn', ht'⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw'
      obtain ⟨ext1, lp, rp, he, hl, hr'⟩ := frontier_split_obs tl ht' evs
      obtain ⟨rfl, rfl⟩ : left = lp ∧ right = rp := by
        simpa using he
      subst hr h2 h3 hh
      refine ⟨ext, _, _, rfl, ?_, ?_⟩
      · exact repFrontier_mono (Heap.Extends.snoc _ _)
          (repFrontier_cons (repNode_mono ext1 hn) hl)
      · exact repFrontier_cons
          (repNode_mono (ext1.trans (Heap.Extends.snoc _ _)) hn')
          (repFrontier_mono (Heap.Extends.snoc _ _) hr')

/-- **`Mmcs::frontier_split(xs)`** returns the two halves `frontierSplit xs`. -/
theorem frontier_split_refines {xs : FrontierList} {v r : SourceValue F} {h h' : Heap F}
    (hx : RepFrontier h xs v) (ev : EvalFn W "Mmcs::frontier_split" [v] h r h') :
    Heap.Extends h h' ∧ ∃ lp rp, r = .tuple [lp, rp] ∧
      RepFrontier h' (frontierSplit xs).left lp ∧ RepFrontier h' (frontierSplit xs).right rp := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_split_obs xs hx ob

/-! ## `Mmcs::frontier_merge` -/

theorem frontier_merge_le : ∀ (n : Nat) (xs ys : FrontierList) (fuel : Nat)
    {vx vy r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    frontierLen xs + frontierLen ys ≤ n → frontierLen xs + frontierLen ys + 1 ≤ fuel →
    RepFrontier h xs vx → RepFrontier h ys vy →
    ObsFn W "Mmcs::frontier_merge" [vx, vy] h r h' cs →
    Heap.Extends h h' ∧ (frontierMergeFuel fuel xs ys).ok = 1 ∧
      RepFrontier h' (frontierMergeFuel fuel xs ys).nodes r
  | n, xs, ys, fuel, vx, vy, r, h, h', cs, hn, hf, hx, hy, ev => by
    have ext := ev.heap_extends
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_merge».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨x, xrest, ld, ldy, hr, hh, -⟩ |
      ⟨xrest, yrest, xi, xb, xr, xd, yi, yb, yr, yd, m1, cs1, v, m2, cs2, ld, ldy, evlt, hr, hh,
        evr, -⟩ |
      ⟨xrest, yrest, xi, xb, xr, xd, yi, yb, yr, yd, lt, m1, cs1, m2, cs2, z, dq, m3, cs3, sc, m4,
        cs4, v, m5, cs5, ld, ldy, evlt, hlt, hsub, evz, evd, hdq, evc, hsc, hr, hh, evr, -⟩ |
      ⟨xrest, yrest, xi, xb, xr, xd, yi, yb, yr, yd, lt, m1, cs1, zv, m2, cs2, z, v, m3, cs3, ld,
        ldy, evlt, hlt, hsub, evz, hz, hr, hh, evr, -⟩
    · -- `xs` is empty
      rcases RepFrontier.inv hx ld with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr hh
        exact ⟨ext, by simp [frontierMergeFuel], by simpa [frontierMergeFuel] using hy⟩
      · ctor_absurd he
    · -- `ys` is empty
      rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, -, -, -⟩
      · ctor_absurd he
      rcases RepFrontier.inv hy ldy with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr hh
        exact ⟨ext, by simp [frontierMergeFuel], by simpa [frontierMergeFuel] using hx⟩
      · ctor_absurd he
    all_goals
      rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, hw, hnx, htx⟩
      · ctor_absurd he
      rcases RepFrontier.inv hy ldy with ⟨-, he⟩ | ⟨y0, ys0, hv', tp', rfl, hw', hny, hty⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      obtain ⟨rfl, rfl⟩ := cons_inj hw'
      obtain ⟨rfl, cx, -, -, -, hxr, -, hxd⟩ := RepNode.mk_inv hnx
      obtain ⟨rfl, cy, -, -, -, hyr, -, hyd⟩ := RepNode.mk_inv hny
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [frontierLen_cons] at hn; omega⟩
      simp only [frontierLen_cons] at hn hf
    · -- `x.idx < y.idx`: take `x`
      obtain ⟨hiff, rfl⟩ := lt_nat cx cy evlt
      have hl : x0.idx < y0.idx := hiff.mp rfl
      obtain ⟨ext1, hok, hrep⟩ := frontier_merge_le n xs0 (.cons y0 ys0) f
        (by simp only [frontierLen_cons]; omega) (by simp only [frontierLen_cons]; omega)
        htx hy evr
      subst hr hh
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · simp only [frontierMergeFuel, hl, ↓reduceIte]
        exact hok
      · simp only [frontierMergeFuel, hl, ↓reduceIte]
        exact repFrontier_cons (repNode_mono ext1 hnx) hrep
    · -- equal indices: the two nodes agree, keep `x`
      obtain ⟨hiff, rfl⟩ := lt_nat cx cy evlt
      have hl : ¬ x0.idx < y0.idx := fun e => hlt (hiff.mpr e)
      obtain ⟨hiffz, rfl⟩ := is_zero_sub cx cy hsub evz
      have he : x0.idx = y0.idx := hiffz.mp rfl
      obtain ⟨rfl, hdq'⟩ := digest_eq_refines hxd hyd evd.erase
      rw [hdq'] at hdq
      have hdeq : digestBytesEq x0.digest y0.digest = 1 := by
        rw [digestBytesEq_eq] at hdq ⊢
        split_ifs at hdq ⊢ with c
        · rfl
        · exact absurd (Value.field.inj hdq) (by simp)
      obtain ⟨rfl, hsc', -⟩ := assert_same_claims_refines evc.erase hxr hyr
      obtain ⟨ext1, hok, hrep⟩ := frontier_merge_le n xs0 ys0 f (by omega) (by omega)
        htx hty evr
      subst hr hh
      have hne : (x0.idx == y0.idx) = true := by simpa using he
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · simp only [frontierMergeFuel, hl, hne, hdeq, hsc', hok, ↓reduceIte, Bool.and_self,
          beq_self_eq_true]
      · simp only [frontierMergeFuel, hl, hne, ↓reduceIte]
        exact repFrontier_cons (repNode_mono ext1 hnx) hrep
    · -- `y.idx < x.idx`: take `y`
      obtain ⟨hiff, rfl⟩ := lt_nat cx cy evlt
      have hl : ¬ x0.idx < y0.idx := fun e => hlt (hiff.mpr e)
      obtain ⟨hiffz, rfl⟩ := is_zero_sub cx cy hsub evz
      have he : ¬ x0.idx = y0.idx := fun e => hz (hiffz.mpr e)
      obtain ⟨ext1, hok, hrep⟩ := frontier_merge_le n (.cons x0 xs0) ys0 f
        (by simp only [frontierLen_cons]; omega) (by simp only [frontierLen_cons]; omega)
        hx hty evr
      subst hr hh
      have hne : (x0.idx == y0.idx) = false := by simpa using he
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · simp only [frontierMergeFuel, hl, hne, ↓reduceIte, Bool.false_eq_true]
        exact hok
      · simp only [frontierMergeFuel, hl, hne, ↓reduceIte, Bool.false_eq_true]
        exact repFrontier_cons (repNode_mono ext1 hny) hrep

/-- **`Mmcs::frontier_merge(xs, ys)`** is the mirror's `frontierMergeFuel fuel xs ys` for every
`fuel` above `len xs + len ys`, which accepts. -/
theorem frontier_merge_refines {xs ys : FrontierList} {fuel : Nat} {vx vy r : SourceValue F}
    {h h' : Heap F} (hf : frontierLen xs + frontierLen ys + 1 ≤ fuel)
    (hx : RepFrontier h xs vx) (hy : RepFrontier h ys vy)
    (ev : EvalFn W "Mmcs::frontier_merge" [vx, vy] h r h') :
    Heap.Extends h h' ∧ (frontierMergeFuel fuel xs ys).ok = 1 ∧
      RepFrontier h' (frontierMergeFuel fuel xs ys).nodes r := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_merge_le _ xs ys fuel le_rfl hf hx hy ob

/-! ## `Mmcs::frontier_sort` -/

theorem frontier_sort_le : ∀ (n : Nat) (xs : FrontierList) (fuel : Nat)
    {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    frontierLen xs ≤ n → frontierLen xs ≤ fuel → RepFrontier h xs v →
    ObsFn W "Mmcs::frontier_sort" [v] h r h' cs →
    Heap.Extends h h' ∧ (frontierSortFuel fuel xs).ok = 1 ∧
      RepFrontier h' (frontierSortFuel fuel xs).nodes r
  | n, xs, fuel, v, r, h, h', cs, hn, hf, hx, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_sort».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨x, rest, ld, ldr, hr, hh, -⟩ |
      ⟨x, rest, y, tail, m1, cs1, left, right, cs2, v1, v2, m2, cs3, m3, cs4, ld, ldr, evs, evl,
        evr, evm, -⟩
    · rcases RepFrontier.inv hx ld with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr hh
        cases fuel <;> exact ⟨ext, by simp [frontierSortFuel], by simpa [frontierSortFuel] using hx⟩
      · ctor_absurd he
    · rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, hw, -, ht⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      rcases RepFrontier.inv ht ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · subst hr hh
        cases fuel <;> exact ⟨ext, by simp [frontierSortFuel], by simpa [frontierSortFuel] using hx⟩
      · ctor_absurd he
    · rcases RepFrontier.inv hx ld with ⟨-, he⟩ | ⟨x0, xs0, hv, tp, rfl, hw, -, ht⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      rcases RepFrontier.inv ht ldr with ⟨-, he⟩ | ⟨y0, tl, hv', tp', rfl, hw', -, -⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw'
      simp only [frontierLen_cons] at hn hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hsl := frontierSplit_len (.cons x0 (.cons y0 tl))
      simp only [frontierLen_cons] at hsl
      obtain ⟨ext1, lp, rp, he, hl, hr'⟩ := frontier_split_obs _ hx evs
      obtain ⟨rfl, rfl⟩ : left = lp ∧ right = rp := by simpa using he
      obtain ⟨ext2, okl, repl⟩ := frontier_sort_le n _ f (by omega) (by omega) hl evl
      obtain ⟨ext3, okr, repr⟩ := frontier_sort_le n _ f (by omega) (by omega)
        (repFrontier_mono ext2 hr') evr
      obtain ⟨ext4, okm, repm⟩ := frontier_merge_refines (fuel :=
          frontierLen (frontierSortFuel f (frontierSplit (.cons x0 (.cons y0 tl))).left).nodes +
          frontierLen (frontierSortFuel f (frontierSplit (.cons x0 (.cons y0 tl))).right).nodes + 1)
        le_rfl (repFrontier_mono ext3 repl) repr evm.erase
      refine ⟨ext, ?_, ?_⟩
      · simp only [frontierSortFuel, okl, okr, okm, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · simp only [frontierSortFuel]
        exact repm

/-- **`Mmcs::frontier_sort(xs)`** is the mirror's `frontierSortFuel fuel xs` for every `fuel` at
least `len xs`, which accepts. -/
theorem frontier_sort_refines {xs : FrontierList} {fuel : Nat} {v r : SourceValue F}
    {h h' : Heap F} (hf : frontierLen xs ≤ fuel) (hx : RepFrontier h xs v)
    (ev : EvalFn W "Mmcs::frontier_sort" [v] h r h') :
    Heap.Extends h h' ∧ (frontierSortFuel fuel xs).ok = 1 ∧
      RepFrontier h' (frontierSortFuel fuel xs).nodes r := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_sort_le _ xs fuel le_rfl hf hx ob

end Refine.Mmcs
