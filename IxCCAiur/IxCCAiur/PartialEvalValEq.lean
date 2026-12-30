import IxCCAiur.PartialEvalWorld

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

/-! ## Section 3: Heap-Modulo Structural Value Equivalence (`ValEq`) & Transfer -/

section ValEqPure

variable {F : Type}

mutual

/-- Heap-modulo structural value equivalence, bounded on `hOpt` addresses `< bOpt`.
Requires ZERO acyclic-heap invariant because recursive pointer dereference strictly
decreases `bOpt` (`a1 < bOpt`). -/
def ValEq (hOpt hOrig : Heap F) (bOpt : Nat) : SourceValue F → SourceValue F → Prop
  | .field x, .field y => x = y
  | .tuple xs, .tuple ys => ValEqList hOpt hOrig bOpt xs ys
  | .construct en1 c1 xs, .construct en2 c2 ys =>
      en1 = en2 ∧ c1 = c2 ∧ ValEqList hOpt hOrig bOpt xs ys
  | .ptr t1 a1, .ptr t2 a2 =>
      t1 = t2 ∧ ∃ (_ : a1 < bOpt) (w1 w2 : SourceValue F),
        hOpt[a1]? = some w1 ∧ hOrig[a2]? = some w2 ∧
        w1.type = t1 ∧ w2.type = t2 ∧ ValEq hOpt hOrig a1 w1 w2
  | _, _ => False
termination_by v1 _ => (bOpt, sizeOf v1)

def ValEqList (hOpt hOrig : Heap F) (bOpt : Nat) :
    List (SourceValue F) → List (SourceValue F) → Prop
  | [], [] => True
  | x :: xs, y :: ys => ValEq hOpt hOrig bOpt x y ∧ ValEqList hOpt hOrig bOpt xs ys
  | _, _ => False
termination_by xs _ => (bOpt, sizeOf xs)

end

theorem valEqList_iff_forall₂ {hOpt hOrig : Heap F} {bOpt : Nat}
    {xs ys : List (SourceValue F)} :
    ValEqList hOpt hOrig bOpt xs ys ↔ List.Forall₂ (ValEq hOpt hOrig bOpt) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [ValEqList]
    | cons _ _ => simp [ValEqList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [ValEqList]
    | cons y ys =>
      rw [ValEqList, List.forall₂_cons, ih]

theorem ValEqList.length_eq {hOpt hOrig : Heap F} {bOpt : Nat}
    {xs ys : List (SourceValue F)} (h : ValEqList hOpt hOrig bOpt xs ys) :
    xs.length = ys.length :=
  (valEqList_iff_forall₂.mp h).length_eq

theorem ValEqList.getElem?_some {hOpt hOrig : Heap F} {bOpt : Nat}
    {xs ys : List (SourceValue F)} (h : ValEqList hOpt hOrig bOpt xs ys)
    {i : Nat} {x : SourceValue F} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ ValEq hOpt hOrig bOpt x y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x0 xs ih =>
    cases ys with
    | nil => simp [ValEqList] at h
    | cons y0 ys =>
      rw [ValEqList] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ⊢
        subst hx; exact ⟨y0, rfl, h.1⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx ⊢
        exact ih h.2 hx

theorem ValEqList.getElem?_none {hOpt hOrig : Heap F} {bOpt : Nat}
    {xs ys : List (SourceValue F)} (h : ValEqList hOpt hOrig bOpt xs ys)
    {i : Nat} (hx : xs[i]? = none) : ys[i]? = none := by
  have hlen := h.length_eq
  rw [List.getElem?_eq_none_iff] at hx ⊢
  omega

mutual

theorem ValEq.mono {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig') :
    ∀ {b1 b2 : Nat} {v1 v2 : SourceValue F},
      b1 ≤ b2 → ValEq hOpt hOrig b1 v1 v2 → ValEq hOpt' hOrig' b2 v1 v2
  | b1, b2, .field x, .field y, _, h => by rw [ValEq] at h ⊢; exact h
  | b1, b2, .tuple xs, .tuple ys, hle, h => by
    rw [ValEq] at h ⊢; exact ValEqList.mono extOpt extOrig hle h
  | b1, b2, .construct en1 c1 xs, .construct en2 c2 ys, hle, h => by
    rw [ValEq] at h ⊢
    exact ⟨h.1, h.2.1, ValEqList.mono extOpt extOrig hle h.2.2⟩
  | b1, b2, .ptr t1 a1, .ptr t2 a2, hle, h => by
    rw [ValEq] at h ⊢
    rcases h with ⟨ht, hlt, w1, w2, h1, h2, hty1, hty2, hw⟩
    refine ⟨ht, Nat.lt_of_lt_of_le hlt hle, w1, w2,
      extOpt.getElem?_eq h1, extOrig.getElem?_eq h2, hty1, hty2,
      ValEq.mono extOpt extOrig (Nat.le_refl a1) hw⟩
  | _, _, .field _, .tuple _, _, h | _, _, .field _, .construct _ _ _, _, h
  | _, _, .field _, .ptr _ _, _, h | _, _, .tuple _, .field _, _, h
  | _, _, .tuple _, .construct _ _ _, _, h | _, _, .tuple _, .ptr _ _, _, h
  | _, _, .construct _ _ _, .field _, _, h | _, _, .construct _ _ _, .tuple _, _, h
  | _, _, .construct _ _ _, .ptr _ _, _, h | _, _, .ptr _ _, .field _, _, h
  | _, _, .ptr _ _, .tuple _, _, h | _, _, .ptr _ _, .construct _ _ _, _, h => by
    simp [ValEq] at h
termination_by b1 _ v1 _ _ _ => (b1, sizeOf v1)

theorem ValEqList.mono {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig') :
    ∀ {b1 b2 : Nat} {xs ys : List (SourceValue F)},
      b1 ≤ b2 → ValEqList hOpt hOrig b1 xs ys → ValEqList hOpt' hOrig' b2 xs ys
  | _, _, [], [], _, _ => by rw [ValEqList]; trivial
  | _, _, x :: xs, y :: ys, hle, h => by
    rw [ValEqList] at h ⊢
    exact ⟨ValEq.mono extOpt extOrig hle h.1, ValEqList.mono extOpt extOrig hle h.2⟩
  | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by
    simp [ValEqList] at h
termination_by b1 _ xs _ _ _ => (b1, sizeOf xs)

end

theorem ValEq.mono_bound {hOpt hOrig : Heap F} {b1 b2 : Nat} {v1 v2 : SourceValue F}
    (hle : b1 ≤ b2) (h : ValEq hOpt hOrig b1 v1 v2) : ValEq hOpt hOrig b2 v1 v2 :=
  ValEq.mono (Heap.Extends.refl hOpt) (Heap.Extends.refl hOrig) hle h

theorem ValEq.mono_heaps {hOpt hOpt' hOrig hOrig' : Heap F} {v1 v2 : SourceValue F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    (h : ValEq hOpt hOrig hOpt.length v1 v2) : ValEq hOpt' hOrig' hOpt'.length v1 v2 :=
  ValEq.mono extOpt extOrig extOpt.length_le h

theorem ValEqList.mono_heaps {hOpt hOpt' hOrig hOrig' : Heap F} {xs ys : List (SourceValue F)}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    (h : ValEqList hOpt hOrig hOpt.length xs ys) : ValEqList hOpt' hOrig' hOpt'.length xs ys :=
  ValEqList.mono extOpt extOrig extOpt.length_le h

mutual

theorem ValEq.type_eq {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {v1 v2 : SourceValue F}, ValEq hOpt hOrig b v1 v2 → v1.type = v2.type
  | .field _, .field _, _ => by simp [Value.type]
  | .tuple xs, .tuple ys, h => by
    rw [ValEq] at h
    simp only [Value.type, ValEqList.map_type_eq h]
  | .construct en1 _ _, .construct en2 _ _, h => by
    rw [ValEq] at h
    simp only [Value.type, h.1]
  | .ptr t1 _, .ptr t2 _, h => by
    rw [ValEq] at h
    simp only [Value.type, h.1]
  | .field _, .tuple _, h | .field _, .construct _ _ _, h | .field _, .ptr _ _, h
  | .tuple _, .field _, h | .tuple _, .construct _ _ _, h | .tuple _, .ptr _ _, h
  | .construct _ _ _, .field _, h | .construct _ _ _, .tuple _, h | .construct _ _ _, .ptr _ _, h
  | .ptr _ _, .field _, h | .ptr _ _, .tuple _, h | .ptr _ _, .construct _ _ _, h => by
    simp [ValEq] at h
termination_by v1 _ _ => sizeOf v1

theorem ValEqList.map_type_eq {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {xs ys : List (SourceValue F)}, ValEqList hOpt hOrig b xs ys →
      xs.map Value.type = ys.map Value.type
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [ValEqList] at h
    simp only [List.map_cons, ValEq.type_eq h.1, ValEqList.map_type_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by
    simp [ValEqList] at h
termination_by xs _ _ => sizeOf xs

end

mutual

theorem ValEq.pointerFree_eq {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {v1 v2 : SourceValue F}, ValEq hOpt hOrig b v1 v2 → v1.pointerFree = v2.pointerFree
  | .field _, .field _, _ => by simp [Value.pointerFree]
  | .ptr _ _, .ptr _ _, _ => by simp [Value.pointerFree]
  | .tuple xs, .tuple ys, h => by
    rw [ValEq] at h
    simp only [Value.pointerFree, ValEqList.map_pointerFree_eq h]
  | .construct _ _ xs, .construct _ _ ys, h => by
    rw [ValEq] at h
    simp only [Value.pointerFree, ValEqList.map_pointerFree_eq h.2.2]
  | .field _, .tuple _, h | .field _, .construct _ _ _, h | .field _, .ptr _ _, h
  | .tuple _, .field _, h | .tuple _, .construct _ _ _, h | .tuple _, .ptr _ _, h
  | .construct _ _ _, .field _, h | .construct _ _ _, .tuple _, h | .construct _ _ _, .ptr _ _, h
  | .ptr _ _, .field _, h | .ptr _ _, .tuple _, h | .ptr _ _, .construct _ _ _, h => by
    simp [ValEq] at h
termination_by v1 _ _ => sizeOf v1

theorem ValEqList.map_pointerFree_eq {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {xs ys : List (SourceValue F)}, ValEqList hOpt hOrig b xs ys →
      xs.map Value.pointerFree = ys.map Value.pointerFree
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [ValEqList] at h
    simp only [List.map_cons, ValEq.pointerFree_eq h.1, ValEqList.map_pointerFree_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by
    simp [ValEqList] at h
termination_by xs _ _ => sizeOf xs

end

mutual

theorem ValEq.eq_of_pointerFree {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {v1 v2 : SourceValue F},
      v1.pointerFree = true → ValEq hOpt hOrig b v1 v2 → v1 = v2
  | .field x, .field y, _, h => by rw [ValEq] at h; rw [h]
  | .tuple xs, .tuple ys, hpf, h => by
    rw [ValEq] at h
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at hpf
    have hxs : ∀ x ∈ xs, x.pointerFree = true := fun x hx => hpf x.pointerFree ⟨x, hx, rfl⟩
    rw [ValEqList.eq_of_pointerFree hxs h]
  | .construct en1 c1 xs, .construct en2 c2 ys, hpf, h => by
    rw [ValEq] at h
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at hpf
    have hxs : ∀ x ∈ xs, x.pointerFree = true := fun x hx => hpf x.pointerFree ⟨x, hx, rfl⟩
    rw [h.1, h.2.1, ValEqList.eq_of_pointerFree hxs h.2.2]
  | .ptr _ _, _, hpf, _ => by simp [Value.pointerFree] at hpf
  | .field _, .tuple _, _, h | .field _, .construct _ _ _, _, h | .field _, .ptr _ _, _, h
  | .tuple _, .field _, _, h | .tuple _, .construct _ _ _, _, h | .tuple _, .ptr _ _, _, h
  | .construct _ _ _, .field _, _, h | .construct _ _ _, .tuple _, _, h | .construct _ _ _, .ptr _ _, _, h => by
    simp [ValEq] at h
termination_by v1 _ _ _ => sizeOf v1

theorem ValEqList.eq_of_pointerFree {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {xs ys : List (SourceValue F)},
      (∀ x ∈ xs, x.pointerFree = true) → ValEqList hOpt hOrig b xs ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hpf, h => by
    rw [ValEqList] at h
    rw [ValEq.eq_of_pointerFree (hpf x List.mem_cons_self) h.1,
      ValEqList.eq_of_pointerFree (fun z hz => hpf z (List.mem_cons_of_mem _ hz)) h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    simp [ValEqList] at h
termination_by xs _ _ _ => sizeOf xs

end

mutual

theorem ValEq.refl_of_pointerFree {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {v : SourceValue F}, v.pointerFree = true → ValEq hOpt hOrig b v v
  | .field _, _ => by rw [ValEq]
  | .tuple xs, hpf => by
    rw [ValEq]
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at hpf
    exact ValEqList.refl_of_pointerFree (fun x hx => hpf x.pointerFree ⟨x, hx, rfl⟩)
  | .construct _ _ xs, hpf => by
    rw [ValEq]
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at hpf
    exact ⟨rfl, rfl, ValEqList.refl_of_pointerFree (fun x hx => hpf x.pointerFree ⟨x, hx, rfl⟩)⟩
  | .ptr _ _, hpf => by simp [Value.pointerFree] at hpf
termination_by v _ => sizeOf v

theorem ValEqList.refl_of_pointerFree {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {xs : List (SourceValue F)}, (∀ x ∈ xs, x.pointerFree = true) → ValEqList hOpt hOrig b xs xs
  | [], _ => by rw [ValEqList]; trivial
  | x :: xs, hpf => by
    rw [ValEqList]
    exact ⟨ValEq.refl_of_pointerFree (hpf x List.mem_cons_self),
      ValEqList.refl_of_pointerFree (fun z hz => hpf z (List.mem_cons_of_mem _ hz))⟩
termination_by xs _ => sizeOf xs

end

theorem value_empty_pointerFree : ∀ (v : Value F Empty), v.pointerFree = true
  | .field _ => by simp [Value.pointerFree]
  | .ptr _ a => a.elim
  | .tuple xs => by
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    have _ : sizeOf x < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega
    exact value_empty_pointerFree x
  | .construct _ _ xs => by
    simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    have _ : sizeOf x < sizeOf (Value.construct ‹_› ‹_› xs) := by
      have := List.sizeOf_lt_of_mem hx; simp [Value.construct.sizeOf_spec]; omega
    exact value_empty_pointerFree x
termination_by v => sizeOf v

theorem Constant.toValue_pointerFree (c : Constant F) :
    (c.toValue (Address := Nat)).pointerFree = true := by
  unfold Constant.toValue
  rw [Value.pointerFree_mapAddress]
  exact value_empty_pointerFree c

/-- Pointwise `ValEq` on two runtime environments with identical variable keys and order. -/
def EnvValEq (hOpt hOrig : Heap F) (bOpt : Nat)
    (locOpt locOrig : Environment F Nat) : Prop :=
  locOpt.map Prod.fst = locOrig.map Prod.fst ∧
  ValEqList hOpt hOrig bOpt (locOpt.map Prod.snd) (locOrig.map Prod.snd)

theorem EnvValEq.nil (hOpt hOrig : Heap F) (b : Nat) : EnvValEq hOpt hOrig b [] [] :=
  ⟨rfl, by simp [ValEqList]⟩

theorem EnvValEq.mono {hOpt hOpt' hOrig hOrig' : Heap F} {b1 b2 : Nat}
    {locOpt locOrig : Environment F Nat}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig') (hle : b1 ≤ b2)
    (h : EnvValEq hOpt hOrig b1 locOpt locOrig) : EnvValEq hOpt' hOrig' b2 locOpt locOrig :=
  ⟨h.1, ValEqList.mono extOpt extOrig hle h.2⟩

theorem ValEqList.append {hOpt hOrig : Heap F} {b : Nat}
    {xs1 xs2 ys1 ys2 : List (SourceValue F)}
    (h1 : ValEqList hOpt hOrig b xs1 ys1) (h2 : ValEqList hOpt hOrig b xs2 ys2) :
    ValEqList hOpt hOrig b (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction xs1 generalizing ys1 with
  | nil =>
    cases ys1 with
    | nil => exact h2
    | cons _ _ => simp [ValEqList] at h1
  | cons x xs ih =>
    cases ys1 with
    | nil => simp [ValEqList] at h1
    | cons y ys =>
      rw [ValEqList] at h1
      simp only [List.cons_append]
      rw [ValEqList]
      exact ⟨h1.1, ih h1.2⟩

theorem EnvValEq.append {hOpt hOrig : Heap F} {b : Nat}
    {l1 l2 r1 r2 : Environment F Nat}
    (h1 : EnvValEq hOpt hOrig b l1 r1) (h2 : EnvValEq hOpt hOrig b l2 r2) :
    EnvValEq hOpt hOrig b (l1 ++ l2) (r1 ++ r2) :=
  ⟨by simp [h1.1, h2.1], by simp only [List.map_append]; exact h1.2.append h2.2⟩

theorem EnvValEq.zip {hOpt hOrig : Heap F} {b : Nat}
    {ks : List String} {vs1 vs2 : List (SourceValue F)}
    (hv : ValEqList hOpt hOrig b vs1 vs2) :
    EnvValEq hOpt hOrig b (ks.zip vs1) (ks.zip vs2) := by
  induction ks generalizing vs1 vs2 with
  | nil => exact EnvValEq.nil hOpt hOrig b
  | cons k ks ih =>
    cases vs1 with
    | nil =>
      cases vs2 with
      | nil => exact EnvValEq.nil hOpt hOrig b
      | cons _ _ => simp [ValEqList] at hv
    | cons v1 vs1 =>
      cases vs2 with
      | nil => simp [ValEqList] at hv
      | cons v2 vs2 =>
        rw [ValEqList] at hv
        have ⟨hk, hvs⟩ := ih hv.2
        exact ⟨by simp [hk], by simp only [List.zip_cons_cons, List.map_cons]; rw [ValEqList]; exact ⟨hv.1, hvs⟩⟩

theorem EnvValEq.find?_some {hOpt hOrig : Heap F} {b : Nat}
    {locOpt locOrig : Environment F Nat}
    (h : EnvValEq hOpt hOrig b locOpt locOrig)
    {x : String} {vOpt : SourceValue F}
    (hf : locOpt.find? (·.1 == x) = some (x, vOpt)) :
    ∃ vOrig, locOrig.find? (·.1 == x) = some (x, vOrig) ∧ ValEq hOpt hOrig b vOpt vOrig := by
  rcases h with ⟨hkeys, hvals⟩
  induction locOpt generalizing locOrig with
  | nil => simp at hf
  | cons hd1 tl1 ih =>
    cases locOrig with
    | nil => simp at hkeys
    | cons hd2 tl2 =>
      rcases hd1 with ⟨k1, v1⟩
      rcases hd2 with ⟨k2, v2⟩
      simp only [List.map_cons, List.cons.injEq] at hkeys
      rcases hkeys with ⟨rfl, hkeysTl⟩
      simp only [List.map_cons] at hvals
      rw [ValEqList] at hvals
      simp only [List.find?] at hf ⊢
      cases hkx : (k1 == x) with
      | true =>
        rw [hkx] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨v2, rfl, hvals.1⟩
      | false =>
        rw [hkx] at hf
        exact ih hf hkeysTl hvals.2

mutual

private theorem ValEq.heapValueEq_refl {hOpt hOrig : Heap F} :
    ∀ {b : Nat} {v x y : SourceValue F},
      ValEq hOpt hOrig b v x → ValEq hOpt hOrig b v y → HeapValueEq hOrig x y
  | _, .field _, .field _, .field _, hx, hy => by
    rw [ValEq] at hx hy; subst hx; subst hy; exact .refl _
  | _, .tuple xs, .tuple ys, .tuple zs, hx, hy => by
    rw [ValEq] at hx hy
    exact .tuple (ValEqList.heapValueEq_refl hx hy)
  | _, .construct en1 c1 xs, .construct en2 c2 ys, .construct en3 c3 zs, hx, hy => by
    rw [ValEq] at hx hy
    obtain ⟨rfl, rfl, hxs⟩ := hx
    obtain ⟨rfl, rfl, hys⟩ := hy
    exact .construct (ValEqList.heapValueEq_refl hxs hys)
  | _, .ptr t a, .ptr tx ax, .ptr ty ay, hx, hy => by
    rw [ValEq] at hx hy
    obtain ⟨rfl, hlt, w1, wx, h1, h2x, _, htyx, hwx⟩ := hx
    obtain ⟨rfl, _, w1', wy, h1', h2y, _, htyy, hwy⟩ := hy
    rw [h1, Option.some.injEq] at h1'; subst h1'
    exact .ptr h2x h2y htyx htyy (ValEq.heapValueEq_refl hwx hwy)
  | _, .field _, .tuple _, _, hx, _ | _, .field _, .construct _ _ _, _, hx, _ | _, .field _, .ptr _ _, _, hx, _
  | _, .field _, .field _, .tuple _, _, hy | _, .field _, .field _, .construct _ _ _, _, hy | _, .field _, .field _, .ptr _ _, _, hy
  | _, .tuple _, .field _, _, hx, _ | _, .tuple _, .construct _ _ _, _, hx, _ | _, .tuple _, .ptr _ _, _, hx, _
  | _, .tuple _, .tuple _, .field _, _, hy | _, .tuple _, .tuple _, .construct _ _ _, _, hy | _, .tuple _, .tuple _, .ptr _ _, _, hy
  | _, .construct _ _ _, .field _, _, hx, _ | _, .construct _ _ _, .tuple _, _, hx, _ | _, .construct _ _ _, .ptr _ _, _, hx, _
  | _, .construct _ _ _, .construct _ _ _, .field _, _, hy | _, .construct _ _ _, .construct _ _ _, .tuple _, _, hy | _, .construct _ _ _, .construct _ _ _, .ptr _ _, _, hy
  | _, .ptr _ _, .field _, _, hx, _ | _, .ptr _ _, .tuple _, _, hx, _ | _, .ptr _ _, .construct _ _ _, _, hx, _
  | _, .ptr _ _, .ptr _ _, .field _, _, hy | _, .ptr _ _, .ptr _ _, .tuple _, _, hy | _, .ptr _ _, .ptr _ _, .construct _ _ _, _, hy => by
    first | simp [ValEq] at hx | simp [ValEq] at hy
termination_by b v _ _ _ _ => (b, sizeOf v)

private theorem ValEqList.heapValueEq_refl {hOpt hOrig : Heap F} :
    ∀ {b : Nat} {vs xs ys : List (SourceValue F)},
      ValEqList hOpt hOrig b vs xs → ValEqList hOpt hOrig b vs ys →
      List.Forall₂ (HeapValueEq hOrig) xs ys
  | _, [], [], [], _, _ => .nil
  | _, v :: vs, x :: xs, y :: ys, hx, hy => by
    rw [ValEqList] at hx hy
    exact .cons (ValEq.heapValueEq_refl hx.1 hy.1) (ValEqList.heapValueEq_refl hx.2 hy.2)
  | _, [], _ :: _, _, hx, _ | _, [], [], _ :: _, _, hy
  | _, _ :: _, [], _, hx, _ | _, _ :: _, _ :: _, [], _, hy => by
    first | simp [ValEqList] at hx | simp [ValEqList] at hy
termination_by b vs _ _ _ _ => (b, sizeOf vs)

end

private def HeapTransferVal (hOpt hOrig : Heap F) (x1 y1 : SourceValue F) : Prop :=
  ∀ {b1 b2 : Nat} {x2 y2 : SourceValue F},
    ValEq hOpt hOrig b1 x1 x2 → ValEq hOpt hOrig b2 y1 y2 → HeapValueEq hOrig x2 y2

private def HeapTransferList (hOpt hOrig : Heap F) (xs1 ys1 : List (SourceValue F)) : Prop :=
  ∀ {b1 b2 : Nat} {xs2 ys2 : List (SourceValue F)},
    ValEqList hOpt hOrig b1 xs1 xs2 → ValEqList hOpt hOrig b2 ys1 ys2 →
    List.Forall₂ (HeapValueEq hOrig) xs2 ys2

private theorem ValEq.heapValueEq_transfer {hOpt hOrig : Heap F} {x1 y1 : SourceValue F}
    (heq : HeapValueEq hOpt x1 y1) :
    ∀ {b1 b2 : Nat} {x2 y2 : SourceValue F},
      ValEq hOpt hOrig b1 x1 x2 → ValEq hOpt hOrig b2 y1 y2 → HeapValueEq hOrig x2 y2 := by
  change HeapTransferVal hOpt hOrig x1 y1
  induction heq using HeapValueEq.rec
    (motive_2 := fun xs1 ys1 _ => HeapTransferList hOpt hOrig xs1 ys1) with
  | refl _ =>
    unfold HeapTransferVal
    intro b1 b2 x2 y2 hx hy
    exact ValEq.heapValueEq_refl
      (hx.mono_bound (Nat.le_max_left b1 b2))
      (hy.mono_bound (Nat.le_max_right b1 b2))
  | tuple _ ih =>
    unfold HeapTransferVal
    unfold HeapTransferList at ih
    intro b1 b2 x2 y2 hx hy
    cases x2 with
    | field _ | construct _ _ _ | ptr _ _ => simp [ValEq] at hx
    | tuple xs2 =>
      cases y2 with
      | field _ | construct _ _ _ | ptr _ _ => simp [ValEq] at hy
      | tuple ys2 =>
        rw [ValEq] at hx hy
        exact .tuple (ih hx hy)
  | construct _ ih =>
    unfold HeapTransferVal
    unfold HeapTransferList at ih
    intro b1 b2 x2 y2 hx hy
    cases x2 with
    | field _ | tuple _ | ptr _ _ => simp [ValEq] at hx
    | construct _ _ xs2 =>
      cases y2 with
      | field _ | tuple _ | ptr _ _ => simp [ValEq] at hy
      | construct _ _ ys2 =>
        rw [ValEq] at hx hy
        obtain ⟨rfl, rfl, hxs⟩ := hx
        obtain ⟨rfl, rfl, hys⟩ := hy
        exact .construct (ih hxs hys)
  | ptr h1 h2 _ _ _ ih =>
    unfold HeapTransferVal at ih ⊢
    intro b1 b2 x2 y2 hx hy
    cases x2 with
    | field _ | tuple _ | construct _ _ _ => simp [ValEq] at hx
    | ptr _ _ =>
      cases y2 with
      | field _ | tuple _ | construct _ _ _ => simp [ValEq] at hy
      | ptr _ _ =>
        rw [ValEq] at hx hy
        obtain ⟨rfl, _, _, _, h1', h2x, _, htyx, hwx⟩ := hx
        obtain ⟨rfl, _, _, _, h2', h2y, _, htyy, hwy⟩ := hy
        rw [h1, Option.some.injEq] at h1'; subst h1'
        rw [h2, Option.some.injEq] at h2'; subst h2'
        exact .ptr h2x h2y htyx htyy (ih hwx hwy)
  | nil =>
    unfold HeapTransferList
    intro b1 b2 xs2 ys2 hx hy
    cases xs2 with
    | cons _ _ => simp [ValEqList] at hx
    | nil =>
      cases ys2 with
      | cons _ _ => simp [ValEqList] at hy
      | nil => exact .nil
  | cons _ _ ih1 ih2 =>
    unfold HeapTransferVal at ih1
    unfold HeapTransferList at ih2 ⊢
    intro b1 b2 xs2 ys2 hx hy
    cases xs2 with
    | nil => simp [ValEqList] at hx
    | cons _ _ =>
      cases ys2 with
      | nil => simp [ValEqList] at hy
      | cons _ _ =>
        rw [ValEqList] at hx hy
        exact .cons (ih1 hx.1 hy.1) (ih2 hx.2 hy.2)

end ValEqPure

section ValEqOps

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Operation Congruence Lemmas under `ValEq` -/

omit [DecidableEq F] in
theorem evalNeg_valEq {hOpt hOrig : Heap F} {b : Nat} {v1 v2 r1 : SourceValue F}
    (hv : ValEq hOpt hOrig b v1 v2) (hop : evalNeg v1 = .ok r1) :
    evalNeg v2 = .ok r1 ∧ ValEq hOpt hOrig b r1 r1 := by
  cases v1 with
  | field x =>
    cases v2 with
    | field y =>
      rw [ValEq] at hv; subst hv
      simp only [evalNeg, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, by rw [ValEq]⟩
    | _ => simp [ValEq] at hv
  | _ => simp [evalNeg] at hop

theorem evalBinOp_valEq {hOpt hOrig : Heap F} {b : Nat} {op : BinOp}
    {x1 x2 y1 y2 r1 : SourceValue F}
    (hx : ValEq hOpt hOrig b x1 x2) (hy : ValEq hOpt hOrig b y1 y2)
    (hop : evalBinOp op x1 y1 = .ok r1) :
    evalBinOp op x2 y2 = .ok r1 ∧ ValEq hOpt hOrig b r1 r1 := by
  cases x1 with
  | field a =>
    cases x2 with
    | field a' =>
      rw [ValEq] at hx; subst hx
      cases y1 with
      | field c =>
        cases y2 with
        | field c' =>
          rw [ValEq] at hy; subst hy
          refine ⟨hop, ?_⟩
          cases op <;> simp [evalBinOp] at hop
          · subst hop; rw [ValEq]
          · subst hop; rw [ValEq]
          · subst hop; rw [ValEq]
          · split at hop
            · cases hop
            · simp only [Except.ok.injEq] at hop; subst hop; rw [ValEq]
        | _ => simp [ValEq] at hy
      | _ => simp [evalBinOp] at hop
    | _ => simp [ValEq] at hx
  | _ => simp [evalBinOp] at hop

omit [Field F] [DecidableEq F] in
theorem projectValue_valEq {hOpt hOrig : Heap F} {b : Nat} {v1 v2 r1 : SourceValue F} {i : Nat}
    (hv : ValEq hOpt hOrig b v1 v2) (hp : projectValue v1 i = .ok r1) :
    ∃ r2, projectValue v2 i = .ok r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases v1 with
  | tuple xs =>
    cases v2 with
    | tuple ys =>
      rw [ValEq] at hv
      unfold projectValue at hp ⊢
      cases hx : xs[i]? with
      | none => simp [hx] at hp
      | some xi =>
        simp [hx] at hp; subst hp
        obtain ⟨yi, hy, heq⟩ := hv.getElem?_some hx
        exact ⟨yi, by simp [hy], heq⟩
    | _ => simp [ValEq] at hv
  | _ => simp [projectValue] at hp

private theorem forall₂_take {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      List.Forall₂ R (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h tl => .cons h (forall₂_take n tl)

private theorem forall₂_drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ tl => forall₂_drop n tl

private theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate h n)

omit [Field F] [DecidableEq F] in
theorem sliceValue_valEq {hOpt hOrig : Heap F} {b : Nat} {v1 v2 r1 : SourceValue F}
    {start : Nat} {stop : Option Nat}
    (hv : ValEq hOpt hOrig b v1 v2) (hs : sliceValue v1 start stop = .ok r1) :
    ∃ r2, sliceValue v2 start stop = .ok r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases v1 with
  | tuple xs =>
    cases v2 with
    | tuple ys =>
      rw [ValEq] at hv
      have hlen := hv.length_eq
      unfold sliceValue at hs ⊢
      dsimp only at hs ⊢
      rw [← hlen]
      split at hs
      · cases hs
      · next hcond =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
        subst hs
        refine ⟨.tuple ((ys.drop start).take (stop.getD xs.length - start)), by simp [hcond], ?_⟩
        rw [ValEq, valEqList_iff_forall₂]
        have hf := valEqList_iff_forall₂.mp hv
        exact forall₂_take _ (forall₂_drop _ hf)
    | _ => simp [ValEq] at hv
  | _ => simp [sliceValue] at hs

omit [Field F] [DecidableEq F] in
theorem memberValue_valEq {hOpt hOrig : Heap F} {b : Nat} {types : Types} {field : FieldRef}
    {v1 v2 r1 : SourceValue F}
    (hv : ValEq hOpt hOrig b v1 v2) (hm : memberValue types field v1 = .ok r1) :
    ∃ r2, memberValue types field v2 = .ok r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases v1 with
  | construct en1 c1 xs =>
    cases v2 with
    | construct en2 c2 ys =>
      rw [ValEq] at hv
      obtain ⟨rfl, rfl, hxs⟩ := hv
      have hlen := hxs.length_eq
      unfold memberValue at hm ⊢
      dsimp only at hm ⊢
      rw [← hlen]
      split at hm
      · cases hm
      · next hcond =>
        cases hx : xs[field.index]? with
        | none => simp [hx, bind, Except.bind, pure, Except.pure] at hm
        | some xi =>
          simp only [hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hm
          subst hm
          obtain ⟨yi, hy, heq⟩ := hxs.getElem?_some hx
          exact ⟨yi, by simp [hcond, hy], heq⟩
    | _ => simp [ValEq] at hv
  | _ => simp [memberValue] at hm

omit [Field F] [DecidableEq F] in
theorem loadValue_valEq {hOpt hOrig : Heap F} {b : Nat} {v1 v2 r1 : SourceValue F}
    (hv : ValEq hOpt hOrig b v1 v2) (hl : loadValue hOpt v1 = .ok r1) :
    ∃ r2, loadValue hOrig v2 = .ok r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases v1 with
  | ptr t1 a1 =>
    cases v2 with
    | ptr t2 a2 =>
      rw [ValEq] at hv
      obtain ⟨rfl, hlt, w1, w2, h1, h2, hty1, hty2, hw⟩ := hv
      unfold loadValue at hl ⊢
      simp only [h1, hty1, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, Except.ok.injEq] at hl
      subst hl
      exact ⟨w2, by simp [h2, hty2], hw.mono_bound (Nat.le_of_lt hlt)⟩
    | _ => simp [ValEq] at hv
  | _ => simp [loadValue] at hl

theorem builtin_apply_valEq {hOpt hOrig : Heap F} {b : Nat} {op : Builtin}
    {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : ValEqList hOpt hOrig b vs1 vs2) (ha : op.eval hOpt vs1 r1) :
    ∃ r2, op.eval hOrig vs2 r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases op with
  | ascribe _ =>
    cases vs1 with
    | nil => simp [Builtin.eval, Builtin.apply] at ha
    | cons x1 tl1 =>
      cases tl1 with
      | cons _ _ => simp [Builtin.eval, Builtin.apply] at ha
      | nil =>
        cases vs2 with
        | nil => simp [ValEqList] at hvs
        | cons x2 tl2 =>
          cases tl2 with
          | cons _ _ => rw [ValEqList] at hvs; have h2 := hvs.2; simp [ValEqList] at h2
          | nil =>
            rw [ValEqList] at hvs
            simp only [Builtin.eval, Builtin.apply, Except.ok.injEq] at ha; subst ha
            exact ⟨x2, rfl, hvs.1⟩
  | debug _ =>
    simp only [Builtin.eval, Builtin.apply, Except.ok.injEq] at ha; subst ha
    exact ⟨.tuple [], rfl, by simp [ValEq, ValEqList]⟩
  | assertEq msg =>
    cases vs1 with
    | nil => simp [Builtin.eval, Builtin.apply] at ha
    | cons x1 tl1 =>
      cases tl1 with
      | nil => simp [Builtin.eval, Builtin.apply] at ha
      | cons y1 tl1' =>
        cases tl1' with
        | cons _ _ => simp [Builtin.eval, Builtin.apply] at ha
        | nil =>
          cases vs2 with
          | nil => simp [ValEqList] at hvs
          | cons x2 tl2 =>
            cases tl2 with
            | nil => rw [ValEqList] at hvs; have h2 := hvs.2; simp [ValEqList] at h2
            | cons y2 tl2' =>
              cases tl2' with
              | cons _ _ =>
                rw [ValEqList] at hvs
                have h2 := hvs.2; rw [ValEqList] at h2
                have h3 := h2.2; simp [ValEqList] at h3
              | nil =>
                rw [ValEqList] at hvs
                have h2 := hvs.2; rw [ValEqList] at h2
                simp only [Builtin.eval, Builtin.apply] at ha ⊢
                obtain ⟨hpf, heq, rfl⟩ := evalAssertEq_ok.mp ha
                subst heq
                have hx := hvs.1.eq_of_pointerFree hpf
                have hy := h2.1.eq_of_pointerFree hpf
                subst hx; subst hy
                exact ⟨.tuple [], evalAssertEq_ok.mpr ⟨hpf, rfl, rfl⟩,
                  by simp [ValEq, ValEqList]⟩
  | ptrEq =>
    cases vs1 with
    | nil => simp [Builtin.eval, Builtin.ptrEqEval] at ha
    | cons x1 tl1 =>
      cases tl1 with
      | nil => simp [Builtin.eval, Builtin.ptrEqEval] at ha
      | cons y1 tl1' =>
        cases tl1' with
        | cons _ _ => simp [Builtin.eval, Builtin.ptrEqEval] at ha
        | nil =>
          cases vs2 with
          | nil => simp [ValEqList] at hvs
          | cons x2 tl2 =>
            cases tl2 with
            | nil => rw [ValEqList] at hvs; have h2 := hvs.2; simp [ValEqList] at h2
            | cons y2 tl2' =>
              cases tl2' with
              | cons _ _ =>
                rw [ValEqList] at hvs
                have h2 := hvs.2; rw [ValEqList] at h2
                have h3 := h2.2; simp [ValEqList] at h3
              | nil =>
                rw [ValEqList] at hvs
                have h2 := hvs.2; rw [ValEqList] at h2
                cases x1 with
                | field _ | tuple _ | construct _ _ _ => simp [Builtin.eval, Builtin.ptrEqEval] at ha
                | ptr _ _ =>
                  cases y1 with
                  | field _ | tuple _ | construct _ _ _ => simp [Builtin.eval, Builtin.ptrEqEval] at ha
                  | ptr _ _ =>
                    obtain ⟨rfl, _, _, equal, rfl, hsound⟩ := ha
                    have hx := hvs.1
                    have hy := h2.1
                    cases x2 with
                    | field _ | tuple _ | construct _ _ _ => simp [ValEq] at hx
                    | ptr _ _ =>
                      cases y2 with
                      | field _ | tuple _ | construct _ _ _ => simp [ValEq] at hy
                      | ptr _ _ =>
                        have hx' := hx
                        have hy' := hy
                        rw [ValEq] at hx' hy'
                        obtain ⟨rfl, _, _, _, _, h2x, _, _, _⟩ := hx'
                        obtain ⟨rfl, _, _, _, _, h2y, _, _, _⟩ := hy'
                        exact ⟨.field (if equal then 1 else 0),
                          ⟨rfl, (List.getElem?_eq_some_iff.mp h2x).1,
                            (List.getElem?_eq_some_iff.mp h2y).1, equal, rfl,
                            fun heq => ValEq.heapValueEq_transfer (hsound heq) hx hy⟩,
                          by rw [ValEq]⟩

omit [Field F] [DecidableEq F] in
theorem recordHead_order_valEq {hOpt hOrig : Heap F} {b : Nat} (head : RecordHead)
    {xs ys : List (SourceValue F)} {d1 d2 : SourceValue F}
    (hxy : ValEqList hOpt hOrig b xs ys) (hd : ValEq hOpt hOrig b d1 d2) :
    ValEqList hOpt hOrig b (head.order xs d1) (head.order ys d2) := by
  unfold RecordHead.order
  rw [ValEqList.length_eq hxy]
  rw [valEqList_iff_forall₂]
  have hmem : ∀ (slot : Option Nat),
      ValEq hOpt hOrig b ((slot.bind (xs[·]?)).getD d1) ((slot.bind (ys[·]?)).getD d2) := by
    intro slot
    cases slot with
    | none => exact hd
    | some i =>
      dsimp only [Option.bind]
      cases hx : xs[i]? with
      | none =>
        rw [ValEqList.getElem?_none hxy hx]; exact hd
      | some xi =>
        obtain ⟨yi, hy, heq⟩ := ValEqList.getElem?_some hxy hx
        rw [hy]; exact heq
  clear hd hxy
  induction head.positions ys.length with
  | nil => exact .nil
  | cons s ss ih => exact .cons (hmem s) ih

omit [Field F] [DecidableEq F] in
theorem update_replace_valEq {hOpt hOrig : Heap F} {b : Nat} (types : Types) :
    ∀ (path : UpdatePath) {base1 base2 rep1 rep2 res1 : SourceValue F},
      ValEq hOpt hOrig b base1 base2 →
      ValEq hOpt hOrig b rep1 rep2 →
      Update.replace types path base1 rep1 = some res1 →
      ∃ res2, Update.replace types path base2 rep2 = some res2 ∧ ValEq hOpt hOrig b res1 res2
  | [], _, _, rep1, rep2, res1, _, hrep, h => by
    simp only [Update.replace, Option.some.injEq] at h; subst h
    exact ⟨rep2, rfl, hrep⟩
  | step :: path, base1, base2, rep1, rep2, res1, hbase, hrep, h => by
    unfold Update.replace at h ⊢
    cases hu1 : Update.unpack types step base1 with
    | none => simp [hu1] at h
    | some vs1 =>
      simp only [hu1, bind, Option.bind_some] at h
      have hunpack : ∃ vs2, Update.unpack types step base2 = some vs2 ∧ ValEqList hOpt hOrig b vs1 vs2 := by
        unfold Update.unpack at hu1 ⊢
        cases ho : step.owner with
        | none =>
          rw [ho] at hu1
          cases base1 with
          | tuple xs =>
            cases base2 with
            | tuple ys =>
              rw [ValEq] at hbase
              dsimp only at hu1 ⊢
              split at hu1
              · simp only [Option.some.injEq] at hu1; subst hu1
                rw [← hbase.length_eq]; simp only [‹xs.length = step.width›, ↓reduceIte]
                exact ⟨ys, rfl, hbase⟩
              · cases hu1
            | _ => simp [ValEq] at hbase
          | _ => cases hu1
        | some ty =>
          rw [ho] at hu1
          cases base1 with
          | construct en1 c1 xs =>
            cases base2 with
            | construct en2 c2 ys =>
              rw [ValEq] at hbase
              obtain ⟨rfl, rfl, hxs⟩ := hbase
              dsimp only at hu1 ⊢
              split at hu1
              · next hcond =>
                simp only [Option.some.injEq] at hu1; subst hu1
                rw [← hxs.length_eq]; simp only [hcond, ↓reduceIte]
                exact ⟨ys, rfl, hxs⟩
              · cases hu1
            | _ => simp [ValEq] at hbase
          | _ => cases hu1
      obtain ⟨vs2, hu2, hvs⟩ := hunpack
      rw [hu2]; simp only [bind, Option.bind_some]
      cases hm1 : (vs1.zipIdx.mapM fun (value, index) =>
          if index == step.position then Update.replace types path value rep1 else some value) with
      | none => rw [hm1] at h; cases h
      | some ws1 =>
        simp only [hm1, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        have hmap : ∀ (k : Nat) (xs ys : List (SourceValue F)) (zs1 : List (SourceValue F)),
            ValEqList hOpt hOrig b xs ys →
            ((xs.zipIdx k).mapM fun (value, index) =>
              if index == step.position then Update.replace types path value rep1 else some value) = some zs1 →
            ∃ zs2, ((ys.zipIdx k).mapM fun (value, index) =>
              if index == step.position then Update.replace types path value rep2 else some value) = some zs2 ∧
              ValEqList hOpt hOrig b zs1 zs2 := by
          intro k xs
          induction xs generalizing k with
          | nil =>
            intro ys zs1 hxy hm
            cases ys with
            | nil =>
              simp only [List.zipIdx_nil, List.mapM_nil, pure, Option.some.injEq] at hm ⊢
              subst hm; exact ⟨[], rfl, by simp [ValEqList]⟩
            | cons _ _ => simp [ValEqList] at hxy
          | cons x xs ihxs =>
            intro ys zs1 hxy hm
            cases ys with
            | nil => simp [ValEqList] at hxy
            | cons y ys =>
              rw [ValEqList] at hxy
              simp only [List.zipIdx_cons, List.mapM_cons, bind] at hm ⊢
              cases he1 : (if k == step.position then Update.replace types path x rep1 else some x) with
              | none => rw [he1] at hm; cases hm
              | some u1 =>
                simp only [he1, Option.bind_some] at hm
                cases ht1 : ((xs.zipIdx (k + 1)).mapM fun (value, index) =>
                    if index == step.position then Update.replace types path value rep1 else some value) with
                | none => rw [ht1] at hm; cases hm
                | some us1 =>
                  simp only [ht1, Option.bind_some, pure, Option.some.injEq] at hm
                  subst hm
                  have ⟨u2, he2, hu⟩ :
                      ∃ u2, (if k == step.position then Update.replace types path y rep2 else some y) = some u2 ∧
                        ValEq hOpt hOrig b u1 u2 := by
                    by_cases hk : (k == step.position) = true
                    · simp only [hk, ↓reduceIte] at he1 ⊢
                      exact update_replace_valEq types path hxy.1 hrep he1
                    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he1 ⊢
                      subst he1; exact ⟨y, rfl, hxy.1⟩
                  obtain ⟨us2, ht2, hus⟩ := ihxs (k + 1) ys us1 hxy.2 ht1
                  rw [he2, ht2]
                  exact ⟨u2 :: us2, rfl, by rw [ValEqList]; exact ⟨hu, hus⟩⟩
        obtain ⟨ws2, hm2, hws⟩ := hmap 0 vs1 vs2 ws1 hvs hm1
        rw [hm2]
        refine ⟨Update.pack types step ws2, rfl, ?_⟩
        unfold Update.pack
        cases step.owner with
        | none => rw [ValEq]; exact hws
        | some _ => rw [ValEq]; exact ⟨rfl, rfl, hws⟩

omit [Field F] [DecidableEq F] in
theorem update_value_valEq {hOpt hOrig : Heap F} {b : Nat} {types : Types} {paths : List UpdatePath}
    {vs1 vs2 : List (SourceValue F)} {r1 : SourceValue F}
    (hvs : ValEqList hOpt hOrig b vs1 vs2) (hu : Update.value types paths vs1 = .ok r1) :
    ∃ r2, Update.value types paths vs2 = .ok r2 ∧ ValEq hOpt hOrig b r1 r2 := by
  cases vs1 with
  | nil => simp [Update.value] at hu
  | cons b1 rs1 =>
    cases vs2 with
    | nil => simp [ValEqList] at hvs
    | cons b2 rs2 =>
      rw [ValEqList] at hvs
      unfold Update.value at hu ⊢
      cases ha1 : Update.apply types paths b1 rs1 with
      | none => simp [ha1] at hu
      | some r =>
        simp only [ha1, Except.ok.injEq] at hu; subst hu
        have happ : ∀ (ps : List UpdatePath) (x1 x2 : SourceValue F)
            (ls1 ls2 : List (SourceValue F)) (res1 : SourceValue F),
            ValEq hOpt hOrig b x1 x2 →
            ValEqList hOpt hOrig b ls1 ls2 →
            Update.apply types ps x1 ls1 = some res1 →
            ∃ res2, Update.apply types ps x2 ls2 = some res2 ∧ ValEq hOpt hOrig b res1 res2 := by
          intro ps
          induction ps with
          | nil =>
            intro x1 x2 ls1 ls2 res1 hx hls ha
            cases ls1 with
            | nil =>
              cases ls2 with
              | nil =>
                simp only [Update.apply, Option.some.injEq] at ha ⊢
                subst ha; exact ⟨x2, rfl, hx⟩
              | cons _ _ => simp [ValEqList] at hls
            | cons _ _ => simp [Update.apply] at ha
          | cons p ps ih =>
            intro x1 x2 ls1 ls2 res1 hx hls ha
            cases ls1 with
            | nil => simp [Update.apply] at ha
            | cons l1 ls1 =>
              cases ls2 with
              | nil => simp [ValEqList] at hls
              | cons l2 ls2 =>
                rw [ValEqList] at hls
                unfold Update.apply at ha ⊢
                cases hr1 : Update.replace types p x1 l1 with
                | none => simp [hr1] at ha
                | some x1' =>
                  simp only [hr1, bind, Option.bind_some] at ha
                  obtain ⟨x2', hr2, hx'⟩ := update_replace_valEq types p hx hls.1 hr1
                  rw [hr2]; simp only [bind, Option.bind_some]
                  exact ih x1' x2' ls1 ls2 res1 hx' hls.2 ha
        obtain ⟨r2, ha2, hr⟩ := happ paths b1 b2 rs1 rs2 r hvs.1 hvs.2 ha1
        exact ⟨r2, by simp [ha2], hr⟩

omit [Field F] [DecidableEq F] in
theorem reorderBindings_valEq {hOpt hOrig : Heap F} {b : Nat}
    (names : List String) (positions : List Nat)
    {b1 b2 out1 : Environment F Nat}
    (hb : EnvValEq hOpt hOrig b b1 b2)
    (hr : reorderBindings names positions b1 = some out1) :
    ∃ out2, reorderBindings names positions b2 = some out2 ∧ EnvValEq hOpt hOrig b out1 out2 := by
  induction names generalizing positions out1 with
  | nil =>
    cases positions with
    | nil =>
      simp only [reorderBindings, Option.some.injEq] at hr ⊢
      subst hr; exact ⟨[], rfl, EnvValEq.nil hOpt hOrig b⟩
    | cons _ _ => cases hr
  | cons nm nms ih =>
    cases positions with
    | nil => cases hr
    | cons idx idxs =>
      unfold reorderBindings at hr ⊢
      cases hg1 : b1[idx]? with
      | none => simp [hg1] at hr
      | some kv1 =>
        rcases kv1 with ⟨k1, v1⟩
        simp only [hg1, bind, Option.bind_some] at hr
        have hv1 : (b1.map Prod.snd)[idx]? = some v1 := by simp [hg1]
        obtain ⟨v2, hv2, hveq⟩ := hb.2.getElem?_some hv1
        have hlen : b1.length = b2.length := by
          have := congrArg List.length hb.1; simp at this; exact this
        have hidx : idx < b2.length := by
          have : idx < b1.length := (List.getElem?_eq_some_iff.mp hg1).1
          omega
        have hg2 : b2[idx]? = some (b2[idx].1, v2) := by
          have h2 : b2[idx]? = some b2[idx] := List.getElem?_eq_getElem hidx
          simp only [List.getElem?_map, h2, Option.map_some, Option.some.injEq] at hv2
          rw [h2, ← hv2]
        rw [hg2]; simp only [bind, Option.bind_some]
        cases hrest1 : reorderBindings nms idxs b1 with
        | none => simp [hrest1, Option.bind_none] at hr
        | some rest1 =>
          simp only [hrest1, Option.bind_some, pure, Option.some.injEq] at hr
          subst hr
          obtain ⟨rest2, hrest2, hreq⟩ := ih idxs hrest1
          rw [hrest2]
          refine ⟨(nm, v2) :: rest2, rfl, ?_⟩
          exact ⟨by simp [hreq.1], by simp only [List.map_cons]; rw [ValEqList]; exact ⟨hveq, hreq.2⟩⟩

omit [Field F] [DecidableEq F] in
theorem matchListWith_valEq {A : Type} {hOpt hOrig : Heap F} {b : Nat}
    {mOpt mOrig : A → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hm : ∀ a v1 v2 r1, ValEq hOpt hOrig b v1 v2 → mOpt a v1 = .ok r1 →
      match r1 with
      | none => mOrig a v2 = .ok none
      | some b1 => ∃ b2, mOrig a v2 = .ok (some b2) ∧ EnvValEq hOpt hOrig b b1 b2) :
    ∀ (ps : List A) (vs1 vs2 : List (SourceValue F)) (r1 : Option (Environment F Nat)),
      ValEqList hOpt hOrig b vs1 vs2 →
      matchListWith mOpt ps vs1 = .ok r1 →
      match r1 with
      | none => matchListWith mOrig ps vs2 = .ok none
      | some b1 => ∃ b2, matchListWith mOrig ps vs2 = .ok (some b2) ∧ EnvValEq hOpt hOrig b b1 b2
  | [], [], [], r1, _, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; exact ⟨[], rfl, EnvValEq.nil hOpt hOrig b⟩
  | p :: ps, v1 :: vs1, v2 :: vs2, r1, hvs, h => by
    rw [ValEqList] at hvs
    unfold matchListWith at h ⊢
    cases h1 : mOpt p v1 with
    | error e => simp [h1, bind, Except.bind] at h
    | ok opt1 =>
      simp only [h1, bind, Except.bind] at h
      cases opt1 with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have h1' := hm p v1 v2 none hvs.1 h1
        rw [h1']; rfl
      | some b1 =>
        obtain ⟨b2, h1', hb⟩ := hm p v1 v2 (some b1) hvs.1 h1
        rw [h1']; simp only [bind, Except.bind]
        cases h2 : matchListWith mOpt ps vs1 with
        | error e => simp [h2] at h
        | ok opt2 =>
          simp only [h2] at h
          cases opt2 with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            have h2' := matchListWith_valEq hm ps vs1 vs2 none hvs.2 h2
            rw [h2']; rfl
          | some r1' =>
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            obtain ⟨r2', h2', hr⟩ := matchListWith_valEq hm ps vs1 vs2 (some r1') hvs.2 h2
            rw [h2']
            exact ⟨b2 ++ r2', rfl, hb.append hr⟩
  | [], [], _ :: _, _, hvs, _ | [], _ :: _, [], _, hvs, _
  | _ :: _, [], _ :: _, _, hvs, _ | _ :: _, _ :: _, [], _, hvs, _ => by
    simp [ValEqList] at hvs
  | [], _ :: _, _ :: _, r1, _, h | _ :: _, [], [], r1, _, h => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl

omit [Field F] in
theorem matchPatternWith_valEq {hOpt hOrig : Heap F} {b : Nat}
    (constant : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)) :
    ∀ (depth : Nat) (types : Types) (pat : Aiur.Generic.Pattern F)
      (v1 v2 : SourceValue F) (r1 : Option (Environment F Nat)),
      ValEq hOpt hOrig b v1 v2 →
      matchPatternWith constant depth types hOpt pat v1 = .ok r1 →
      match r1 with
      | none => matchPatternWith constant depth types hOrig pat v2 = .ok none
      | some b1 =>
          ∃ b2, matchPatternWith constant depth types hOrig pat v2 = .ok (some b2) ∧
            EnvValEq hOpt hOrig b b1 b2
  | depth, types, .literal x, v1, v2, r1, hv, h => by
    cases v1 with
    | field y1 =>
      cases v2 with
      | field y2 =>
        rw [ValEq] at hv; subst hv
        cases r1 with
        | none =>
          simp only [matchPatternWith] at h ⊢; exact h
        | some b1 =>
          simp only [matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at h
          split at h
          · next heq =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨[], by simp [matchPatternWith, Aiur.Pattern.bindings, heq], EnvValEq.nil hOpt hOrig b⟩
          · cases h
      | _ => simp [ValEq] at hv
    | tuple _ =>
      cases v2 with
      | tuple _ =>
        simp only [matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [matchPatternWith, Aiur.Pattern.bindings]
      | _ => simp [ValEq] at hv
    | construct _ _ _ =>
      cases v2 with
      | construct _ _ _ =>
        simp only [matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [matchPatternWith, Aiur.Pattern.bindings]
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [matchPatternWith, Aiur.Pattern.bindings]
      | _ => simp [ValEq] at hv
  | _, _, .wildcard, _, _, r1, _, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨[], by simp [matchPatternWith], EnvValEq.nil hOpt hOrig b⟩
  | _, _, .bind nm, v1, v2, r1, hv, h => by
    simp only [matchPatternWith, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[(nm, v2)], by simp [matchPatternWith],
      ⟨rfl, by simp only [List.map_cons, List.map_nil]; rw [ValEqList]; exact ⟨hv, by simp [ValEqList]⟩⟩⟩
  | depth, types, .global nm ann, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases ann with
    | none => cases h
    | some ty =>
      dsimp only at h
      cases depth with
      | zero => cases h
      | succ d =>
        dsimp only at h
        cases hc : constant nm (ty.subst types) with
        | error e => simp [hc, bind, Except.bind] at h
        | ok body =>
          simp only [hc, bind, Except.bind] at h
          have ih := matchPatternWith_valEq constant d [] body v1 v2 r1 hv h
          cases r1 with
          | none => unfold matchPatternWith; simp [hc, bind, Except.bind, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hc, bind, Except.bind, hm2], hb⟩
  | depth, types, .orElse left right layout, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases hl : matchPatternWith constant depth types hOpt left v1 with
    | error e => simp [hl, bind, Except.bind] at h
    | ok optL =>
      simp only [hl, bind, Except.bind] at h
      cases optL with
      | some bL1 =>
        obtain ⟨bL2, hl', hbL⟩ := matchPatternWith_valEq constant depth types left v1 v2 (some bL1) hv hl
        simp only [pure, Except.pure] at h
        cases hr1 : reorderBindings layout.names (List.range layout.names.length) bL1 with
        | none => simp [hr1] at h
        | some ord1 =>
          simp only [hr1, Except.ok.injEq] at h; subst h
          obtain ⟨ord2, hr2, hord⟩ := reorderBindings_valEq _ _ hbL hr1
          refine ⟨ord2, ?_, hord⟩
          unfold matchPatternWith; simp [hl', hr2, pure, Except.pure, bind, Except.bind]
      | none =>
        have hl' := matchPatternWith_valEq constant depth types left v1 v2 none hv hl
        cases hr : matchPatternWith constant depth types hOpt right v1 with
        | error e => simp [hr, Except.map] at h
        | ok optR =>
          simp only [hr, Except.map] at h
          cases optR with
          | none =>
            have hr' := matchPatternWith_valEq constant depth types right v1 v2 none hv hr
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            unfold matchPatternWith; simp [hl', hr', Except.map, bind, Except.bind]
          | some bR1 =>
            obtain ⟨bR2, hr', hbR⟩ := matchPatternWith_valEq constant depth types right v1 v2 (some bR1) hv hr
            cases hord1 : reorderBindings layout.names layout.rightOrder bR1 with
            | none => simp [hord1] at h
            | some ord1 =>
              simp only [hord1, pure, Except.pure, Except.ok.injEq] at h; subst h
              obtain ⟨ord2, hord2, hord⟩ := reorderBindings_valEq _ _ hbR hord1
              refine ⟨ord2, ?_, hord⟩
              unfold matchPatternWith; simp [hl', hr', hord2, Except.map, bind, Except.bind]
  | depth, types, .load pat, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases hl1 : loadValue hOpt v1 with
    | error e => simp [hl1, bind, Except.bind] at h
    | ok w1 =>
      simp only [hl1, bind, Except.bind] at h
      obtain ⟨w2, hl2, hw⟩ := loadValue_valEq hv hl1
      have ih := matchPatternWith_valEq constant depth types pat w1 w2 r1 hw h
      cases r1 with
      | none => unfold matchPatternWith; simp [hl2, bind, Except.bind, ih]
      | some b1 =>
        obtain ⟨b2, hm2, hb⟩ := ih
        exact ⟨b2, by unfold matchPatternWith; simp [hl2, bind, Except.bind, hm2], hb⟩
  | depth, types, .tuple ps, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | tuple xs =>
      cases v2 with
      | tuple ys =>
        rw [ValEq] at hv
        dsimp only at h
        split at h
        · next hne =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hne' : (ps.length != ys.length) = true := by rw [← hv.length_eq]; exact hne
          unfold matchPatternWith; simp [hne']
        · next hne =>
          have hne' : ¬ (ps.length != ys.length) = true := by rw [← hv.length_eq]; exact hne
          simp only [bind, Except.bind, pure, Except.pure] at h
          have ih := matchListWith_valEq
            (fun pat a1 a2 res1 ha hm => by
              have _ : sizeOf pat.val < sizeOf (Aiur.Generic.Pattern.tuple ps) := by
                have := List.sizeOf_lt_of_mem pat.property; simp [Aiur.Generic.Pattern.tuple.sizeOf_spec]; omega
              exact matchPatternWith_valEq constant depth types pat.val a1 a2 res1 ha hm)
            ps.attach xs ys r1 hv h
          cases r1 with
          | none => unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, hm2], hb⟩
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | construct _ _ _ =>
      cases v2 with
      | construct _ _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
  | depth, types, .array ps, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | tuple xs =>
      cases v2 with
      | tuple ys =>
        rw [ValEq] at hv
        dsimp only at h
        split at h
        · next hne =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hne' : (ps.length != ys.length) = true := by rw [← hv.length_eq]; exact hne
          unfold matchPatternWith; simp [hne']
        · next hne =>
          have hne' : ¬ (ps.length != ys.length) = true := by rw [← hv.length_eq]; exact hne
          simp only [bind, Except.bind, pure, Except.pure] at h
          have ih := matchListWith_valEq
            (fun pat a1 a2 res1 ha hm => by
              have _ : sizeOf pat.val < sizeOf (Aiur.Generic.Pattern.array ps) := by
                have := List.sizeOf_lt_of_mem pat.property; simp [Aiur.Generic.Pattern.array.sizeOf_spec]; omega
              exact matchPatternWith_valEq constant depth types pat.val a1 a2 res1 ha hm)
            ps.attach xs ys r1 hv h
          cases r1 with
          | none => unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, hm2], hb⟩
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | construct _ _ _ =>
      cases v2 with
      | construct _ _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
  | depth, types, .repeat pat n, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | tuple xs =>
      cases v2 with
      | tuple ys =>
        rw [ValEq] at hv
        dsimp only at h
        split at h
        · next hne =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hne' : (ys.length != n) = true := by rw [← hv.length_eq]; exact hne
          unfold matchPatternWith; simp [hne']
        · next hne =>
          have hne' : ¬ (ys.length != n) = true := by rw [← hv.length_eq]; exact hne
          simp only [bind, Except.bind, pure, Except.pure] at h
          have ih := matchListWith_valEq
            (fun _ a1 a2 res1 ha hm => matchPatternWith_valEq constant depth types pat a1 a2 res1 ha hm)
            (List.replicate n ()) xs ys r1 hv h
          cases r1 with
          | none => unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hne', bind, Except.bind, pure, Except.pure, hm2], hb⟩
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | construct _ _ _ =>
      cases v2 with
      | construct _ _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
  | depth, types, .record head ps, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | construct en1 c1 xs =>
      cases v2 with
      | construct en2 c2 ys =>
        rw [ValEq] at hv
        obtain ⟨rfl, rfl, hxs⟩ := hv
        dsimp only at h
        split at h
        · next hcond =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          unfold matchPatternWith; simp [hcond]
        · next hcond =>
          simp only [bind, Except.bind, pure, Except.pure] at h
          split at h
          · next hlen =>
            simp only [Except.ok.injEq] at h; subst h
            have hlen' : ((head.order (ps.attach.map some) none).length != ys.length) = true := by
              rw [← hxs.length_eq]; exact hlen
            unfold matchPatternWith
            simp only [hcond, hlen', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          · next hlen =>
            have hlen' : ¬ ((head.order (ps.attach.map some) none).length != ys.length) = true := by
              rw [← hxs.length_eq]; exact hlen
            have ih := matchListWith_valEq
              (mOrig := fun child value => match child with
                | some pat => matchPatternWith constant depth types hOrig pat.val value
                | none => pure (some []))
              (fun child a1 a2 res1 ha hm => by
                cases child with
                | none =>
                  simp only [Except.ok.injEq] at hm
                  subst hm; exact ⟨[], rfl, EnvValEq.nil hOpt hOrig b⟩
                | some pat =>
                  exact matchPatternWith_valEq constant depth types pat.val a1 a2 res1 ha hm)
              (head.order (ps.attach.map some) none) xs ys r1 hxs h
            cases r1 with
            | none =>
              unfold matchPatternWith
              simp only [hcond, hlen', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
              exact ih
            | some b1 =>
              obtain ⟨b2, hm2, hb⟩ := ih
              refine ⟨b2, ?_, hb⟩
              unfold matchPatternWith
              simp only [hcond, hlen', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
              exact hm2
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | tuple _ =>
      cases v2 with
      | tuple _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
  | depth, types, .construct ty c ps, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | construct en1 c1 xs =>
      cases v2 with
      | construct en2 c2 ys =>
        rw [ValEq] at hv
        obtain ⟨rfl, rfl, hxs⟩ := hv
        dsimp only at h
        split at h
        · next hcond =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hcond' : (en1 != constructorName types ty || c1 != c || ps.length != ys.length) = true := by
            rw [← hxs.length_eq]; exact hcond
          unfold matchPatternWith; simp [hcond']
        · next hcond =>
          have hcond' : ¬ (en1 != constructorName types ty || c1 != c || ps.length != ys.length) = true := by
            rw [← hxs.length_eq]; exact hcond
          simp only [bind, Except.bind, pure, Except.pure] at h
          have ih := matchListWith_valEq
            (fun pat a1 a2 res1 ha hm => by
              have _ : sizeOf pat.val < sizeOf (Aiur.Generic.Pattern.construct ty c ps) := by
                have := List.sizeOf_lt_of_mem pat.property
                simp [Aiur.Generic.Pattern.construct.sizeOf_spec]; omega
              exact matchPatternWith_valEq constant depth types pat.val a1 a2 res1 ha hm)
            ps.attach xs ys r1 hxs h
          cases r1 with
          | none => unfold matchPatternWith; simp [hcond', bind, Except.bind, pure, Except.pure, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hcond', bind, Except.bind, pure, Except.pure, hm2], hb⟩
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | tuple _ =>
      cases v2 with
      | tuple _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
  | depth, types, .constructAs _ ty c ps, v1, v2, r1, hv, h => by
    unfold matchPatternWith at h
    cases v1 with
    | construct en1 c1 xs =>
      cases v2 with
      | construct en2 c2 ys =>
        rw [ValEq] at hv
        obtain ⟨rfl, rfl, hxs⟩ := hv
        dsimp only at h
        split at h
        · next hcond =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hcond' : (en1 != constructorName types ty || c1 != c || ps.length != ys.length) = true := by
            rw [← hxs.length_eq]; exact hcond
          unfold matchPatternWith; simp [hcond']
        · next hcond =>
          have hcond' : ¬ (en1 != constructorName types ty || c1 != c || ps.length != ys.length) = true := by
            rw [← hxs.length_eq]; exact hcond
          simp only [bind, Except.bind, pure, Except.pure] at h
          have ih := matchListWith_valEq
            (fun pat a1 a2 res1 ha hm => by
              have _ : sizeOf pat.val < sizeOf (Aiur.Generic.Pattern.constructAs ‹_› ty c ps) := by
                have := List.sizeOf_lt_of_mem pat.property
                simp [Aiur.Generic.Pattern.constructAs.sizeOf_spec]; omega
              exact matchPatternWith_valEq constant depth types pat.val a1 a2 res1 ha hm)
            ps.attach xs ys r1 hxs h
          cases r1 with
          | none => unfold matchPatternWith; simp [hcond', bind, Except.bind, pure, Except.pure, ih]
          | some b1 =>
            obtain ⟨b2, hm2, hb⟩ := ih
            exact ⟨b2, by unfold matchPatternWith; simp [hcond', bind, Except.bind, pure, Except.pure, hm2], hb⟩
      | _ => simp [ValEq] at hv
    | field _ =>
      cases v2 with
      | field _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | tuple _ =>
      cases v2 with
      | tuple _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases v2 with
      | ptr _ _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold matchPatternWith; rfl
      | _ => simp [ValEq] at hv
termination_by depth _ pat _ _ _ _ _ => (depth, sizeOf pat)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  all_goals try have := List.sizeOf_lt_of_mem pat.property
  all_goals try simp_all only [Aiur.Generic.Pattern.tuple.sizeOf_spec,
    Aiur.Generic.Pattern.array.sizeOf_spec, Aiur.Generic.Pattern.construct.sizeOf_spec,
    Aiur.Generic.Pattern.constructAs.sizeOf_spec]
  all_goals omega

omit [Field F] in
theorem matchPattern_valEq {wOpt wOrig : World F} (haux : SameAuxWorld wOpt wOrig)
    {hOpt hOrig : Heap F} {b : Nat} {types : Types} {pat : Aiur.Generic.Pattern F}
    {v1 v2 : SourceValue F} {b1 : Environment F Nat}
    (hv : ValEq hOpt hOrig b v1 v2)
    (hm : wOpt.matchPattern types hOpt pat v1 = .ok (some b1)) :
    ∃ b2, wOrig.matchPattern types hOrig pat v2 = .ok (some b2) ∧
      EnvValEq hOpt hOrig b b1 b2 := by
  unfold World.matchPattern at hm ⊢
  rw [← haux.constant_eq, ← haux.constDepth_eq]
  exact matchPatternWith_valEq wOpt.constant wOpt.constDepth types pat v1 v2 (some b1) hv hm

omit [Field F] in
theorem selectArm_valEq {wOpt wOrig : World F} (haux : SameAuxWorld wOpt wOrig)
    {hOpt hOrig : Heap F} {b : Nat} {types : Types} {v1 v2 : SourceValue F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {b1 : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hv : ValEq hOpt hOrig b v1 v2)
    (hs : SourceSemantics.selectArm wOpt types hOpt v1 arms = .ok (some (b1, body))) :
    ∃ b2, SourceSemantics.selectArm wOrig types hOrig v2 arms = .ok (some (b2, body)) ∧
      EnvValEq hOpt hOrig b b1 b2 := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at hs
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    unfold SourceSemantics.selectArm at hs ⊢
    cases hm : wOpt.matchPattern types hOpt p v1 with
    | error err => simp [hm, bind, Except.bind] at hs
    | ok opt =>
      simp only [hm, bind, Except.bind] at hs
      cases opt with
      | some bs =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        unfold World.matchPattern at hm ⊢
        rw [← haux.constant_eq, ← haux.constDepth_eq]
        obtain ⟨bs2, hm2, hbs⟩ := matchPatternWith_valEq wOpt.constant wOpt.constDepth types p v1 v2 (some bs) hv hm
        rw [hm2]; exact ⟨bs2, rfl, hbs⟩
      | none =>
        unfold World.matchPattern at hm ⊢
        rw [← haux.constant_eq, ← haux.constDepth_eq]
        have hm2 := matchPatternWith_valEq wOpt.constant wOpt.constDepth types p v1 v2 none hv hm
        rw [hm2]; simp only [bind, Except.bind]
        exact ih hs

/-! ### General `EvalExprN` / `EvalExitN` Transfer Under `ValEq` (for Unchanged & Library Functions) -/

mutual

theorem evalExprN_valEq_transfer {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExprN wOpt d types locOpt e hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExpr wOrig types locOrig e hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, .literal =>
    ⟨_, _, .literal, by rw [ValEq]⟩
  | _, _, _, _, _, _, _, _, henv, .var hl =>
    let ⟨vOrig, hlOrig, hv⟩ := henv.find?_some hl
    ⟨vOrig, _, .var hlOrig, hv⟩
  | _, _, _, _, _, _, _, _, _, .global hl hi v =>
    let ⟨rOrig, hOrig2, ev', hr⟩ :=
      evalExprN_valEq_transfer haux hcall (EnvValEq.nil _ _ _) v
    ⟨rOrig, hOrig2, .global (by rw [← haux.constant_eq]; exact hl) hi ev', hr⟩
  | _, _, _, _, _, _, _, _, henv, .tuple xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .tuple ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .array xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .array ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .repeat x => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer haux hcall henv x
    refine ⟨.tuple (List.replicate _ vOrig), hOrig2, .repeat ev', ?_⟩
    rw [ValEq, valEqList_iff_forall₂]
    exact forall₂_replicate hv _
  | _, _, _, _, _, _, _, _, henv, .index x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .index ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .slice x hs => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer haux hcall henv x
    obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hv hs
    exact ⟨rOrig, hOrig2, .slice ev' hs', hr⟩
  | _, _, _, _, _, _, _, _, henv, .builtin xs ha => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hvs ha
    exact ⟨rOrig, hOrig2, .builtin ev' ha', hr⟩
  | _, _, _, _, _, _, _, _, henv, .update xs hu => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hvs hu
    exact ⟨rOrig, hOrig2, .update ev' hu', hr⟩
  | _, _, _, _, _, _, _, _, henv, .record xs => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    refine ⟨_, hOrig2, .record ev', ?_⟩
    rw [ValEq]
    exact ⟨rfl, rfl, recordHead_order_valEq _ hvs (by simp [ValEq, ValEqList])⟩
  | _, _, _, _, _, _, _, _, henv, .member x hm => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer haux hcall henv x
    obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hv hm
    exact ⟨rOrig, hOrig2, .member ev' hm', hr⟩
  | _, _, _, _, _, _, _, _, henv, .construct xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    ⟨_, hOrig2, .construct ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .constructAs xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    ⟨_, hOrig2, .constructAs ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .project x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .project ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .letValue v hm body => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer haux hcall (hb.append henvM) body
    exact ⟨rOrig, hOrig2, .letValue evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .store v => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    refine ⟨.ptr inOrig.type hOrigM.length, hOrigM ++ [inOrig], .store evV, ?_⟩
    rw [ValEq]
    refine ⟨hin.type_eq, by simp, _, inOrig, by simp, by simp, rfl, rfl, ?_⟩
    exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hin
  | _, _, _, _, _, _, _, _, henv, .load v hl => by
    obtain ⟨pOrig, hOrig2, evV, hp⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨rOrig, hlOrig, hr⟩ := loadValue_valEq hp hl
    exact ⟨rOrig, hOrig2, .load evV hlOrig, hr⟩
  | _, _, _, _, _, _, _, _, henv, .hint k ht => by
    obtain ⟨_, hOrig2, evK, _⟩ := evalExprN_valEq_transfer haux hcall henv k
    exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
      ValEq.refl_of_pointerFree (Constant.toValue_pointerFree _)⟩
  | _, _, _, _, _, _, _, _, henv, .neg v hop => by
    obtain ⟨inOrig, hOrig2, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨hop', hr⟩ := evalNeg_valEq hin hop
    exact ⟨_, hOrig2, .neg evV hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .binary l r hop => by
    obtain ⟨xOrig, hOrigM, evL, hx⟩ := evalExprN_valEq_transfer haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨yOrig, hOrig2, evR, hy⟩ := evalExprN_valEq_transfer haux hcall henvM r
    have hx2 := hx.mono_heaps r.heap_extends evR.heap_extends
    obtain ⟨hop', hr⟩ := evalBinOp_valEq hx2 hy hop
    exact ⟨_, hOrig2, .binary evL evR hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .call hlt xs cal => by
    obtain ⟨vsOrig, hOrigM, evArgs, hvs⟩ := evalArgsN_valEq_transfer haux hcall henv xs
    obtain ⟨rOrig, hOrig2, evCal, hr⟩ := hcall hlt hvs cal
    exact ⟨rOrig, hOrig2, .call evArgs evCal, hr⟩
  | _, _, _, _, _, _, _, _, henv, .matchValue v hs br => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer haux hcall (hb.append henvM) br
    exact ⟨rOrig, hOrig2, .matchValue evV hsOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .block b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer haux hcall henv b
    ⟨rOrig, hOrig2, .block evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .blockExit b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer haux hcall henv b
    ⟨rOrig, hOrig2, .blockExit evB, hr⟩

theorem evalArgsN_valEq_transfer {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {vsOpt : List (SourceValue F)},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsN wOpt d types locOpt es hOpt1 vsOpt hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgs wOrig types locOrig es hOrig1 vsOrig hOrig2 ∧
        ValEqList hOpt2 hOrig2 hOpt2.length vsOpt vsOrig
  | _, _, _, _, _, _, _, _, _, .nil =>
    ⟨[], _, .nil, by simp [ValEqList]⟩
  | _, _, _, _, _, _, _, _, henv, .cons hd tl => by
    obtain ⟨vOrig, hOrigM, evHd, hv⟩ := evalExprN_valEq_transfer haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨vsOrig, hOrig2, evTl, hvs⟩ := evalArgsN_valEq_transfer haux hcall henvM tl
    have hv2 := hv.mono_heaps tl.heap_extends evTl.heap_extends
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evHd evTl, by rw [ValEqList]; exact ⟨hv2, hvs⟩⟩

theorem evalExitN_valEq_transfer {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExitN wOpt d types locOpt e hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExit wOrig types locOrig e hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .exit v =>
    let ⟨r, h, ev, hr⟩ := evalExprN_valEq_transfer haux hcall henv v; ⟨r, h, .exit ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .exitPayload v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .exitPayload ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBlock hd b =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv b; ⟨r, h, .fromBlock hd ev, hr⟩
  | _, _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall (EnvValEq.nil _ _ _) v
    ⟨r, h, .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromTuple xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromTuple ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromArray xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromArray ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRepeat v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromRepeat ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromIndex v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromIndex ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromSlice v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromSlice ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBuiltin xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromBuiltin ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromUpdate xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromUpdate ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRecord xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromRecord ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMember v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromMember ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstruct xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromConstruct ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstructAs xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromConstructAs ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromProject v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromProject ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLetValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromLetValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .letBody v hm b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .letBody evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromStore v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromStore ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLoad v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromLoad ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromHint v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromHint ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromNeg v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromNeg ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryLeft v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .binaryLeft ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryRight l r => by
    obtain ⟨_, hOrigM, evL, _⟩ := evalExprN_valEq_transfer haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evR, hr⟩ := evalExitN_valEq_transfer haux hcall henvM r
    exact ⟨rOrig, hOrig2, .binaryRight evL evR, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromCall xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henv xs; ⟨r, h, .fromCall ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMatchValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .fromMatchValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .matchBody v hs b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .matchBody evV hsOrig evB, hr⟩

theorem evalArgsExitN_valEq_transfer {wOpt wOrig : World F} {d : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFn wOrig nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsExitN wOpt d types locOpt es hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalArgsExit wOrig types locOrig es hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .head v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer haux hcall henv v; ⟨r, h, .head ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .tail hd tl => by
    obtain ⟨_, hOrigM, evHd, _⟩ := evalExprN_valEq_transfer haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evTl, hr⟩ := evalArgsExitN_valEq_transfer haux hcall henvM tl
    exact ⟨rOrig, hOrig2, .tail evHd evTl, hr⟩

end

end ValEqOps


end IxCC.AiurBackend.PartialEvalProof
