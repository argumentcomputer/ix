import IxCC.Own.Heap
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Forall2

/-! # The immortal heap: extension, denotation, the invariant

What the Fir → Own refinement (`Own.Proof.Immortal`) keeps of the heap:

* `Ext H H'`: `H'` extends `H` (allocation only appends; nothing is freed
  under the immortal policy);
* `Den H v w`: Own value `v` denotes Fir value `w` in `H`
  (`H.value? v = some w`), stable under extension (`Den.ext`);
* `Heap.immortalOk`: every cell live, static, saturated, its fields
  immediates or older cells; an immortal allocation of denoting fields keeps
  it (`immortalOk_alloc`). -/

set_option autoImplicit false

namespace IxCC.Own.Proof

open IxCC.Src (NatMap)
open IxCC.Sem (Forall2)

/-! ## Maps -/

theorem get?_map {α β : Type} (f : α → β) : ∀ (m : NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [NatMap.map, NatMap.get?]
    split
    · rfl
    · split
      · exact get?_map f z (k / 2)
      · exact get?_map f o (k / 2)

/-! ## Extension -/

/-- `H'` extends `H`: the old cells are unchanged. -/
def Ext {nc : Bool} (H H' : Heap nc) : Prop := H.size ≤ H'.size ∧ ∀ ℓ, ℓ < H.size → H'.cell? ℓ = H.cell? ℓ

theorem Ext.refl {nc : Bool} (H : Heap nc) : Ext H H := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {nc : Bool} {H₁ H₂ H₃ : Heap nc} (h₁ : Ext H₁ H₂) (h₂ : Ext H₂ H₃) : Ext H₁ H₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun ℓ hℓ => (h₂.2 ℓ (Nat.lt_of_lt_of_le hℓ h₁.1)).trans (h₁.2 ℓ hℓ)⟩

theorem cell?_some {nc : Bool} {H : Heap nc} {ℓ : Nat} {c : Cell} (h : H.cell? ℓ = some c) : ℓ < H.size := by
  simp only [Heap.cell?] at h
  rcases Nat.lt_or_ge ℓ H.size with hn | hn
  · exact hn
  rw [Array.getElem?_eq_none (by simpa [Heap.size] using hn)] at h
  cases h

/-- An allocation extends the heap. -/
theorem Ext.alloc {nc : Bool} (pol : AllocPol) (H : Heap nc) (b : Body) : Ext H (H.alloc pol b).2 := by
  refine ⟨by simp [Heap.alloc, Heap.size], fun ℓ hℓ => ?_⟩
  simp only [Heap.alloc, Heap.cell?]
  rw [Array.getElem?_push]
  have : ℓ ≠ H.cells.size := by simp only [Heap.size] at hℓ; omega
  simp [this]

theorem alloc_cell {nc : Bool} (pol : AllocPol) (H : Heap nc) (b : Body) :
    (H.alloc pol b).2.cell? H.size = some (.live 1 pol.mode b) := by
  simp [Heap.alloc, Heap.cell?, Heap.size]

theorem alloc_size {nc : Bool} (pol : AllocPol) (H : Heap nc) (b : Body) : (H.alloc pol b).2.size = H.size + 1 := by
  simp [Heap.alloc, Heap.size]

theorem alloc_fst {nc : Bool} (pol : AllocPol) (H : Heap nc) (b : Body) : (H.alloc pol b).1 = .loc H.size := rfl

/-! ## Denotation -/

mutual

theorem toFir_ext {nc : Bool} {H H' : Heap nc} (hx : Ext H H') :
    ∀ {fuel fuel' : Nat} {v : RVal} {w : Fir.Val}, fuel ≤ fuel' → toFir H fuel v = some w →
      toFir H' fuel' v = some w
  | _, _, .lit _, _, _, h => by simpa [toFir] using h
  | _, _, .ctor0 _, _, _, h => by simpa [toFir] using h
  | _, _, .erased, _, _, h => by simpa [toFir] using h
  | 0, _, .loc _, _, _, h => by simp [toFir] at h
  | fuel + 1, fuel', .loc ℓ, w, hle, h => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rw [toFir_succ_loc] at h ⊢
    cases hc : H.cell? ℓ with
    | none => simp only [hc] at h; cases h
    | some c =>
      rw [hx.2 ℓ (cell?_some hc), hc]
      simp only [hc] at h
      cases c with
      | dead => cases h
      | live r m b =>
        simp only at h ⊢
        cases hn : natCellAt nc m b with
        | some n => simpa only [hn] using h
        | none =>
          simp only [hn] at h ⊢
          cases hl : toFirList H fuel b.fields with
          | none => rw [hl] at h; cases h
          | some ws =>
            rw [hl] at h
            simp only [toFirList_ext hx (fuel := fuel) (fuel' := f) (by omega) hl]
            exact h

theorem toFirList_ext {nc : Bool} {H H' : Heap nc} (hx : Ext H H') :
    ∀ {fuel fuel' : Nat} {vs : List RVal} {ws : List Fir.Val}, fuel ≤ fuel' →
      toFirList H fuel vs = some ws → toFirList H' fuel' vs = some ws
  | _, _, [], _, _, h => by simpa [toFirList] using h
  | fuel, fuel', v :: vs, ws, hle, h => by
    simp only [toFirList] at h ⊢
    cases hv : toFir H fuel v with
    | none => rw [hv] at h; cases h
    | some w =>
      cases hvs : toFirList H fuel vs with
      | none => rw [hv, hvs] at h; cases h
      | some ws' =>
        rw [hv, hvs] at h
        rw [toFir_ext hx hle hv, toFirList_ext hx hle hvs]
        exact h

end

/-- Own value `v` denotes Fir value `w` in heap `H`. -/
def Den {nc : Bool} (H : Heap nc) (v : RVal) (w : Fir.Val) : Prop := H.value? v = some w

theorem Den.ext {nc : Bool} {H H' : Heap nc} (hx : Ext H H') {v : RVal} {w : Fir.Val} (h : Den H v w) : Den H' v w :=
  toFir_ext hx (by have := hx.1; omega) h

theorem den_lit {nc : Bool} (H : Heap nc) (l : Lam.Lit) : Den H (.lit l) (.lit l) := by simp [Den, Heap.value?, toFir]

theorem den_erased {nc : Bool} (H : Heap nc) : Den H .erased .erased := by simp [Den, Heap.value?, toFir]

theorem den_ctor0 {nc : Bool} (H : Heap nc) (c : Fir.CtorInfo) : Den H (.ctor0 c) (.ctor c []) := by
  simp [Den, Heap.value?, toFir]

/-- The denotation of a cell: its constructor over its fields' denotations. -/
theorem den_loc {H : Heap} {ℓ : Nat} {w : Fir.Val} (h : Den H (.loc ℓ) w) :
    ∃ r m b ws, H.cell? ℓ = some (.live r m b) ∧ w = .ctor b.ctor ws ∧
      toFirList H H.size b.fields = some ws := by
  simp only [Den, Heap.value?, toFir] at h
  split at h
  · next r m b hc =>
    cases hl : toFirList H H.size b.fields with
    | none => rw [hl] at h; cases h
    | some ws => rw [hl] at h; cases h; exact ⟨r, m, b, ws, hc, rfl, hl⟩
  · cases h

/-- A list of denotations at the heap's fuel. -/
theorem toFirList_of_dens {nc : Bool} {H : Heap nc} :
    ∀ {vs : List RVal} {ws : List Fir.Val}, Forall2 (Den H) vs ws → toFirList H (H.size + 1) vs = some ws
  | _, _, .nil => by simp [toFirList]
  | _, _, .cons hv hvs => by
    simp only [toFirList]
    rw [show toFir H (H.size + 1) _ = some _ from hv, toFirList_of_dens hvs]

/-- A fresh cell of denoting fields denotes its constructor over them. -/
theorem den_alloc (pol : AllocPol) (H : Heap) (c : Fir.CtorInfo) {vs : List RVal} {ws : List Fir.Val}
    (hds : Forall2 (Den H) vs ws) :
    Den (H.alloc pol { ctor := c, fields := vs }).2 (H.alloc pol { ctor := c, fields := vs }).1
      (.ctor c ws) := by
  have hx := Ext.alloc pol H { ctor := c, fields := vs }
  have hl := toFirList_ext hx (fuel' := H.size + 1) (Nat.le_refl _) (toFirList_of_dens hds)
  have hc := alloc_cell pol H { ctor := c, fields := vs }
  have hs := alloc_size pol H { ctor := c, fields := vs }
  rw [alloc_fst]
  generalize (H.alloc pol { ctor := c, fields := vs }).2 = H' at hx hl hc hs ⊢
  unfold Den Heap.value?
  simp only [toFir]
  rw [hc]
  simp only [hs, hl]
  rfl


/-! ## Denotation in either mode

The default mode's lemmas above that read a cell (`den_loc`, `den_alloc`) keep their statements;
these are their versions for a heap of either mode (`Heap nc`), where a natural's leaf cell
(`natCellAt`) denotes its literal. -/

/-- **The denotation of a cell, in either mode**: a natural's leaf cell denotes its literal, any
other live cell its constructor over its fields' denotations. -/
theorem den_locN {nc : Bool} {H : Heap nc} {ℓ : Nat} {w : Fir.Val} (h : Den H (.loc ℓ) w) :
    ∃ r m b, H.cell? ℓ = some (.live r m b) ∧
      ((∃ n, natCellAt nc m b = some n ∧ w = .lit (.nat n)) ∨
        (natCellAt nc m b = none ∧ ∃ ws, w = .ctor b.ctor ws ∧
          toFirList H H.size b.fields = some ws)) := by
  unfold Den Heap.value? at h
  rw [toFir_succ_loc] at h
  cases hc : H.cell? ℓ with
  | none => simp only [hc] at h; cases h
  | some c =>
    simp only [hc] at h
    cases c with
    | dead => cases h
    | live r m b =>
      simp only at h
      cases hn : natCellAt nc m b with
      | some n =>
        simp only [hn, Option.some.injEq] at h
        exact ⟨r, m, b, rfl, .inl ⟨n, hn, h.symm⟩⟩
      | none =>
        simp only [hn] at h
        cases hl : toFirList H H.size b.fields with
        | none => rw [hl] at h; cases h
        | some ws => rw [hl] at h; cases h; exact ⟨r, m, b, rfl, .inr ⟨hn, ws, rfl, hl⟩⟩

/-- `asCtor` of a natural's leaf cell, in either mode: its literal's. -/
theorem asCtor_natCellN (K : Lam.Known) {nc : Bool} {H : Heap nc} {ℓ r : Nat} {m : OMode} {b : Body}
    {n : Nat} (hc : H.cell? ℓ = some (.live r m b)) (hn : natCellAt nc m b = some n) :
    RVal.asCtor K H (.loc ℓ) = RVal.asCtor K H (.lit (.nat n)) := by
  rw [RVal.asCtor_loc, hc]
  simp only [hn]
  cases n <;> simp [RVal.asCtor, natPeel]

/-- `asCtor` of any other live cell, in either mode: its body. -/
theorem asCtor_cellN (K : Lam.Known) {nc : Bool} {H : Heap nc} {ℓ r : Nat} {m : OMode} {b : Body}
    (hc : H.cell? ℓ = some (.live r m b)) (hn : natCellAt nc m b = none) :
    RVal.asCtor K H (.loc ℓ) = some (b.ctor.key, b.fields) := by
  rw [RVal.asCtor_loc, hc]
  simp only [hn]

/-- **`asCtor` of a cell, inverted, in either mode**: a live cell the mode reads as a natural peels
as that natural's literal; any other live cell gives its body. -/
theorem asCtor_loc_inv {K : Lam.Known} {nc : Bool} {H : Heap nc} {ℓ : Nat} {key : Key.CtorKey}
    {fields : List RVal} (h : RVal.asCtor K H (.loc ℓ) = some (key, fields)) :
    ∃ r m b, H.cell? ℓ = some (.live r m b) ∧
      ((∃ n, natCellAt nc m b = some n ∧ RVal.asCtor K H (.lit (.nat n)) = some (key, fields)) ∨
        (natCellAt nc m b = none ∧ b.ctor.key = key ∧ b.fields = fields)) := by
  cases hc : H.cell? ℓ with
  | none => rw [RVal.asCtor_loc, hc] at h; cases h
  | some c =>
    cases c with
    | dead => rw [RVal.asCtor_loc, hc] at h; cases h
    | live r m b =>
      refine ⟨r, m, b, rfl, ?_⟩
      cases hn : natCellAt nc m b with
      | some n => exact .inl ⟨n, rfl, by rw [← asCtor_natCellN K hc hn]; exact h⟩
      | none =>
        rw [asCtor_cellN K hc hn, Option.some.injEq, Prod.mk.injEq] at h
        exact .inr ⟨rfl, h⟩

/-- The fields a literal peels to are natural literals. -/
theorem asCtor_lit_fields {K : Lam.Known} {nc : Bool} {H : Heap nc} {l : Lam.Lit}
    {key : Key.CtorKey} {fields : List RVal} (h : RVal.asCtor K H (.lit l) = some (key, fields)) :
    ∀ v ∈ fields, ∃ n, v = .lit (.nat n) := by
  rcases l with (_ | n) | s
  · cases hk : K.natZero <;> simp [RVal.asCtor, hk] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · cases hk : K.natSucc <;> simp [RVal.asCtor, hk] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [RVal.asCtor] at h

/-- `asCtor` of an immediate does not read the heap, in either mode. -/
theorem asCtor_imm (K : Lam.Known) {nc nc' : Bool} (H : Heap nc) (H' : Heap nc') {v : RVal}
    (hv : ∀ l, v ≠ .loc l) : RVal.asCtor K H v = RVal.asCtor K H' v := by
  cases v with
  | loc l => exact absurd rfl (hv l)
  | lit l => rcases l with (_ | n) | s <;> simp [RVal.asCtor]
  | ctor0 c => simp [RVal.asCtor]
  | erased => simp [RVal.asCtor]

/-- A natural literal peels to the pinned `Nat` keys only. -/
theorem asCtor_natLit_key {K : Lam.Known} {nc : Bool} {H : Heap nc} {n : Nat} {key : Key.CtorKey}
    {fs : List RVal} (h : RVal.asCtor K H (.lit (.nat n)) = some (key, fs)) :
    K.natZero = some key ∨ K.natSucc = some key := by
  cases n with
  | zero =>
    cases hk : K.natZero with
    | none => simp [RVal.asCtor, hk] at h
    | some k0 =>
      simp only [RVal.asCtor, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl (by rw [h.1])
  | succ n =>
    cases hk : K.natSucc with
    | none => simp [RVal.asCtor, hk] at h
    | some k1 =>
      simp only [RVal.asCtor, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact .inr (by rw [h.1])

/-- A natural's leaf cell denotes its literal. -/
theorem den_natCellN {nc : Bool} {H : Heap nc} {ℓ r : Nat} {m : OMode} {b : Body} {n : Nat}
    (hc : H.cell? ℓ = some (.live r m b)) (hn : natCellAt nc m b = some n) :
    Den H (.loc ℓ) (.lit (.nat n)) := by
  unfold Den Heap.value?
  rw [toFir_succ_loc, hc]
  simp only [hn]

/-- A value's natural (`RVal.natIn`) is its denotation's (`Fir.Val.asNat`), in either mode. -/
theorem natIn_den {nc : Bool} {H : Heap nc} {v : RVal} {w : Fir.Val} (h : Den H v w) :
    v.natIn H = w.asNat := by
  cases v with
  | lit l =>
    have : w = .lit l := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this
    rcases l with n | s <;> simp [RVal.natIn, Fir.Val.asNat]
  | ctor0 c =>
    have : w = .ctor c [] := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this; simp [RVal.natIn, Fir.Val.asNat]
  | erased =>
    have : w = .erased := by simp only [Den, Heap.value?, toFir, Option.some.injEq] at h; exact h.symm
    subst this; simp [RVal.natIn, Fir.Val.asNat]
  | loc ℓ =>
    obtain ⟨r, m, b, hc, ⟨n, hn, rfl⟩ | ⟨hn, ws, rfl, _⟩⟩ := den_locN h
    · rw [RVal.natIn_loc, hc]; simp [hn, Fir.Val.asNat]
    · rw [RVal.natIn_loc, hc]; simp [hn, Fir.Val.asNat]

/-- A fresh cell of denoting fields denotes its constructor over them, in either mode, unless the
mode reads it as a natural's leaf cell (`natInfo`, which no constructor allocation of a checked
program makes). -/
theorem den_allocN {nc : Bool} (pol : AllocPol) (H : Heap nc) (c : Fir.CtorInfo) {vs : List RVal}
    {ws : List Fir.Val} (hds : Forall2 (Den H) vs ws)
    (hn : natCellAt nc pol.mode { ctor := c, fields := vs } = none) :
    Den (H.alloc pol { ctor := c, fields := vs }).2 (H.alloc pol { ctor := c, fields := vs }).1
      (.ctor c ws) := by
  have hx := Ext.alloc pol H { ctor := c, fields := vs }
  have hl := toFirList_ext hx (fuel' := H.size + 1) (Nat.le_refl _) (toFirList_of_dens hds)
  have hc := alloc_cell pol H { ctor := c, fields := vs }
  have hs := alloc_size pol H { ctor := c, fields := vs }
  rw [alloc_fst]
  generalize (H.alloc pol { ctor := c, fields := vs }).2 = H' at hx hl hc hs ⊢
  unfold Den Heap.value?
  rw [toFir_succ_loc, hc]
  simp only [hn, hs, hl, Option.map_some]

end IxCC.Own.Proof
