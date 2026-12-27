import IxCC.Cfg.Rc.Proof.Array.ActivationCore

/-! # Certified RC Array Activation, Heap & Result Relations (`IxCC.Cfg.Rc.Proof.Array.ActivationState`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 5: Heap Live-Back, Shape State, Cursor, Frame, Activation, and Result Relations -/

/-- Monotone live-cell pullback across a heap transition `H₀ → H₁`: the heap only grows, and any
location `< H₀.size` still live in `H₁` was already live with the exact same mode and body in `H₀`. -/
def LiveBack (H₀ H₁ : Own.Heap nc) : Prop :=
  H₀.size ≤ H₁.size ∧
  ∀ l r m b, l < H₀.size → H₁.cell? l = some (.live r m b) → ∃ r0, H₀.cell? l = some (.live r0 m b)

theorem LiveBack.refl (H : Own.Heap nc) : LiveBack H H :=
  ⟨Nat.le_refl _, fun _ r _ _ _ h => ⟨r, h⟩⟩

theorem LiveBack.trans {H₀ H₁ H₂ : Own.Heap nc} (h01 : LiveBack H₀ H₁) (h12 : LiveBack H₁ H₂) :
    LiveBack H₀ H₂ :=
  ⟨Nat.le_trans h01.1 h12.1, fun l r m b hl hc2 => by
    obtain ⟨r1, hc1⟩ := h12.2 l r m b (Nat.lt_of_lt_of_le hl h01.1) hc2
    exact h01.2 l r1 m b hl hc1⟩

theorem LiveBack.of_inc {H H' : Own.Heap nc} {v : Own.RVal} {n : Nat}
    (h : Own.Rc.inc H v n = some H') : LiveBack H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at h; subst h; exact .refl H
  | loc l =>
    unfold Own.Rc.inc Own.Rc.changeCount at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live r m b =>
        simp only [hc] at h
        cases m with
        | static =>
          simp only [Option.some.injEq] at h; subst h; exact .refl H
        | dyn =>
          simp only [bind, Option.bind] at h
          split at h
          · cases h
          · split at h
            · cases h
            · simp only [Option.some.injEq] at h
              subst h
              have hl : l < H.size := Own.Proof.cell?_some hc
              refine ⟨by simp [Own.Rc.setCell_size], fun l' r' m' b' hl' hc' => ?_⟩
              rw [Own.Rc.setCell_cell H l _ hl l'] at hc'
              by_cases heq : l = l'
              · subst heq; simp only [↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc'
                obtain ⟨_, rfl, rfl⟩ := hc'; exact ⟨r, hc⟩
              · simp only [heq, ↓reduceIte] at hc'; exact ⟨r', hc'⟩

theorem LiveBack.of_alloc (H : Own.Heap nc) (pol : Own.AllocPol) (b : Own.Body) :
    LiveBack H (H.alloc pol b).2 := by
  refine ⟨by rw [Own.Proof.alloc_size]; omega, fun l r m b' hl hc => ?_⟩
  have hne : l ≠ H.size := Nat.ne_of_lt hl
  have hcell : (H.alloc pol b).2.cell? l = H.cell? l := by
    simp only [Own.Heap.alloc, Own.Heap.cell?, Array.getElem?_push, Own.Heap.size] at *
    exact ite_eq_right hne
  rw [hcell] at hc
  exact ⟨r, hc⟩

theorem LiveBack.of_setCell_dead (H : Own.Heap nc) (k : Nat) (hk : k < H.size) :
    LiveBack H (Own.Rc.setCell H k .dead) := by
  refine ⟨by simp [Own.Rc.setCell_size], fun l r m b hl hc => ?_⟩
  rw [Own.Rc.setCell_cell H k _ hk l] at hc
  by_cases heq : k = l
  · subst heq; simp at hc
  · simp only [heq, ↓reduceIte] at hc; exact ⟨r, hc⟩

theorem LiveBack.of_dec_cell {H : Own.Heap nc} {k r : Nat} {b : Own.Body}
    (hc0 : H.cell? k = some (.live r .dyn b)) (r' : Nat) :
    LiveBack H (Own.Rc.setCell H k (.live r' .dyn b)) := by
  have hk : k < H.size := Own.Proof.cell?_some hc0
  refine ⟨by simp [Own.Rc.setCell_size], fun l r1 m1 b1 hl hc => ?_⟩
  rw [Own.Rc.setCell_cell H k _ hk l] at hc
  by_cases heq : k = l
  · subst heq; simp only [↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc
    obtain ⟨_, rfl, rfl⟩ := hc; exact ⟨r, hc0⟩
  · simp only [heq, ↓reduceIte] at hc; exact ⟨r1, hc⟩

theorem LiveBack.of_releaseOne {H H' : Own.Heap nc} {v : Own.RVal} {ps ps' : List Own.RVal}
    (h : Own.Rc.releaseOne H v ps = some (H', ps')) : LiveBack H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact .refl H
  | loc l =>
    unfold Own.Rc.releaseOne at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live r m b =>
        simp only [hc] at h
        cases m with
        | static =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact .refl H
        | dyn =>
          cases r with
          | zero => simp at h
          | succ r' =>
            cases r' with
            | zero =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact .of_setCell_dead H l (Own.Proof.cell?_some hc)
            | succ r'' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact .of_dec_cell hc (r'' + 1)

theorem LiveBack.of_dropAll (H : Own.Heap nc) (pending : List Own.RVal) {H' : Own.Heap nc}
    (h : Own.Rc.dropAll H pending = some H') : LiveBack H H' := by
  match pending with
  | [] =>
    rw [Own.Rc.dropAll] at h; simp only [Option.some.injEq] at h
    rw [← h]; exact .refl H
  | v :: ps =>
    rw [Own.Rc.dropAll] at h
    cases hr : Own.Rc.releaseOne H v ps with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      exact (LiveBack.of_releaseOne hr).trans (of_dropAll p.1 p.2 h)
termination_by (Own.Rc.mass H, pending.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

theorem LiveBack.of_incList : ∀ {H H' : Own.Heap nc} {vs : List Own.RVal},
    Own.Plain.incList H vs = some H' → LiveBack H H'
  | H, H', [], h => by simp only [Own.Plain.incList, Option.some.injEq] at h; rw [← h]; exact .refl H
  | H, H', v :: vs, h => by
    simp only [Own.Plain.incList] at h
    cases hi : Own.Rc.inc H v 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact (LiveBack.of_inc hi).trans (LiveBack.of_incList h)

theorem LiveBack.of_reuseCell {H H' : Own.Heap nc} {l : Nat} {r : Own.RVal} {b : Own.Body}
    (h : Own.Rc.reuseCell H l b = some (r, H')) : LiveBack H H' := by
  unfold Own.Rc.reuseCell at h
  cases hc : H.cell? l with
  | none => simp [hc] at h
  | some cell =>
    cases cell with
    | dead => simp [hc] at h
    | live rc m body =>
      cases m with
      | static => simp [hc] at h
      | dyn =>
        cases rc with
        | zero => simp [hc] at h
        | succ rc' =>
          cases rc' with
          | zero =>
            simp only [hc, Option.some.injEq] at h
            have h2 : (Own.Heap.alloc .rc (Own.Rc.setCell H l .dead) b).2 = H' := congrArg Prod.snd h
            rw [← h2]
            exact (LiveBack.of_setCell_dead H l (Own.Proof.cell?_some hc)).trans
              (LiveBack.of_alloc _ .rc b)
          | succ _ => simp [hc] at h

theorem LiveBack.of_allocListStep {consC : Fir.CtorInfo} :
    ∀ {H H' : Own.Heap nc} {xs : List Own.RVal} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') → LiveBack H H'
  | H, H', [], _, _, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact .refl H
  | H, H', x :: xs, acc, _, h => by
    simp only [Own.Plain.allocListStep] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact ((LiveBack.of_inc hi).trans (LiveBack.of_alloc H₁ .rc _)).trans
        (LiveBack.of_allocListStep h)

theorem LiveBack.of_allocList {nilC consC : Fir.CtorInfo} {H H' : Own.Heap nc}
    {vs : List Own.RVal} {res : Own.RVal}
    (h : Own.Plain.allocList nilC consC H vs = some (res, H')) : LiveBack H H' :=
  LiveBack.of_allocListStep h

theorem LiveBack.of_placeVal (op : Src.ArrOp) (u : Own.RVal) (H : Own.Heap nc) :
    LiveBack H (Own.Plain.placeVal op u H).2 := by
  unfold Own.Plain.placeVal
  split
  · cases nc
    · exact .refl H
    · simp only [↓reduceIte, Own.Plain.placeNat]
      split
      · exact .refl H
      · exact LiveBack.of_alloc H .rc _
  · exact .refl H

theorem LiveBack.of_evalArr {H H' : Own.Heap nc} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {res : Own.RVal}
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H')) : LiveBack H H' := by
  unfold Own.Plain.evalArr at he
  cases hop : op.eval (Own.pmodel H lc) (vs.map .val) with
  | trap | stuck | timeout | resource _ => simp [hop] at he
  | ok pv =>
    simp only [hop] at he
    cases pv with
    | val u =>
      dsimp only at he
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
        rw [← show (Own.Plain.placeVal op u H₁).2 = H' by rw [he]]
        exact (LiveBack.of_dropAll _ _ hd).trans (LiveBack.of_placeVal op u H₁)
    | list ps =>
      cases hlc : lc with
      | none => simp [hlc] at he
      | some nc =>
        simp only [hlc] at he
        cases hpv : Own.Plain.pvals ps with
        | none => simp [hpv] at he
        | some us =>
          simp only [hpv] at he
          cases hal : Own.Plain.allocList nc.1 nc.2 H us with
          | none => simp [hal] at he
          | some q =>
            simp only [hal] at he
            cases hd : Own.Rc.dropAll q.2 (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
            | none => simp [hd, Sem.Result.ofOption] at he
            | some H₂ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
              rcases he with ⟨_, rfl⟩
              exact (LiveBack.of_allocList hal).trans (LiveBack.of_dropAll _ _ hd)
    | arr ps =>
      cases hpv : Own.Plain.pvals ps with
      | none => simp [hpv] at he
      | some us =>
        simp only [hpv, Own.Plain.placeArr] at he
        cases us with
        | nil =>
          cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
          | none => simp [hd, Sem.Result.ofOption] at he
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
            rcases he with ⟨_, rfl⟩
            exact LiveBack.of_dropAll _ _ hd
        | cons u us' =>
          cases hin : Own.Plain.inPlace H op vs with
          | some p =>
            simp only [hin, Own.Plain.placeInPlace] at he
            cases hre : Own.Rc.reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
            | none => simp [hre] at he
            | some q =>
              simp only [hre] at he
              cases hd : Own.Rc.dropAll q.2 p.2 with
              | none => simp [hd, Sem.Result.ofOption] at he
              | some H₂ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                rcases he with ⟨_, rfl⟩
                exact (LiveBack.of_reuseCell hre).trans (LiveBack.of_dropAll _ _ hd)
          | none =>
            simp only [hin, Own.Plain.placeCopy] at he
            cases hi : Own.Plain.incList H (u :: us') with
            | none => simp [hi] at he
            | some H₁ =>
              simp only [hi] at he
              cases hd : Own.Rc.dropAll (H₁.alloc .rc (Own.Plain.arrBody (u :: us'))).2
                  (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
              | none => simp [hd, Sem.Result.ofOption] at he
              | some H₂ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                rcases he with ⟨_, rfl⟩
                exact ((LiveBack.of_incList hi).trans (LiveBack.of_alloc H₁ .rc _)).trans
                  (LiveBack.of_dropAll _ _ hd)

theorem arrKindsPreserved_refl (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory) :
    ArrKindsPreserved H H addresses addresses mem mem :=
  fun _ _ _ _ _ _ _ hk => hk

theorem arrKindsPreserved_trans {H₀ H₁ H₂ : Own.Heap nc} {a₀ a₁ a₂ : AddressMap}
    {m₀ m₁ m₂ : X86.Memory}
    (h01 : ArrKindsPreserved H₀ H₁ a₀ a₁ m₀ m₁)
    (h12 : ArrKindsPreserved H₁ H₂ a₁ a₂ m₁ m₂)
    (hlb01 : LiveBack H₀ H₁) (hlb12 : LiveBack H₁ H₂) :
    ArrKindsPreserved H₀ H₂ a₀ a₂ m₀ m₂ := by
  intro l r m b k hl hc2 hk0
  have hl1 : l < H₁.size := Nat.lt_of_lt_of_le hl hlb01.1
  obtain ⟨r1, hc1⟩ := hlb12.2 l r m b hl1 hc2
  exact h12 l r m b k hl1 hc2 (h01 l r1 m b k hl hc1 hk0)

theorem arrRepModel_imm_eq {H₁ H₂ : Own.Heap nc} {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory}
    {v : Own.RVal} (himm : Own.Plain.ImmVal v) :
    (arrRepModel H₁ a₁ m₁).asArr v = (arrRepModel H₂ a₂ m₂).asArr v ∧
    (arrRepModel H₁ a₁ m₁).asCtor v = (arrRepModel H₂ a₂ m₂).asCtor v := by
  cases v with
  | lit _ | ctor0 _ | erased => exact ⟨rfl, rfl⟩
  | loc l => exact absurd rfl (himm l)

theorem AllBoxed_imm_irrel {H₁ H₂ : Own.Heap nc} {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory}
    {v : Own.RVal} (himm : Own.Plain.ImmVal v)
    (h : RawW.AllBoxed (arrRepModel H₁ a₁ m₁) v) :
    RawW.AllBoxed (arrRepModel H₂ a₂ m₂) v := by
  obtain ⟨hA, hC⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
    (m₁ := m₁) (m₂ := m₂) himm
  cases h with
  | @arr _ k xs hArr hk hxs =>
    have hxsNil : xs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hArr
      | loc l => exact absurd rfl (himm l)
      | ctor0 c => simp only [arrRepModel] at hArr; split at hArr <;> simp_all
    subst hxsNil
    exact .arr (hA.symm.trans hArr) hk (fun _ hm => nomatch hm)
  | @ctor _ c fs hNoArr hCtor hfs =>
    have hfsNil : fs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hCtor
      | loc l => exact absurd rfl (himm l)
      | ctor0 ci => simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
    subst hfsNil
    exact .ctor (hA.symm.trans hNoArr) (hC.symm.trans hCtor) (fun _ hm => nomatch hm)
  | atom hNoArr hNoCtor =>
    exact .atom (hA.symm.trans hNoArr) (hC.symm.trans hNoCtor)

theorem ValRepOk_imm_irrel {cert : Fir.Shape.ShapeCert} {H₁ H₂ : Own.Heap nc}
    {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory} {σ : Shape.Shape} {v : Own.RVal}
    (himm : Own.Plain.ImmVal v)
    (h : RawW.ValRepOk cert (arrRepModel H₁ a₁ m₁) σ v) :
    RawW.ValRepOk cert (arrRepModel H₂ a₂ m₂) σ v :=
  match h with
  | .any hb => .any (AllBoxed_imm_irrel himm hb)
  | .irr hb => .irr (AllBoxed_imm_irrel himm hb)
  | .nat hb => .nat (AllBoxed_imm_irrel himm hb)
  | .natLt hb => .natLt (AllBoxed_imm_irrel himm hb)
  | .word hb => .word (AllBoxed_imm_irrel himm hb)
  | .enum hb => .enum (AllBoxed_imm_irrel himm hb)
  | .fn hb => .fn (AllBoxed_imm_irrel himm hb)
  | .inter ha hb => .inter (ValRepOk_imm_irrel himm ha) (ValRepOk_imm_irrel himm hb)
  | @RawW.ValRepOk.arr _ _ _ _ _ k _ xs hArr hk _ => by
    obtain ⟨hA, _⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
      (m₁ := m₁) (m₂ := m₂) himm
    have hxsNil : xs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hArr
      | loc l => exact absurd rfl (himm l)
      | ctor0 c => simp only [arrRepModel] at hArr; split at hArr <;> simp_all
    subst hxsNil
    exact .arr (hA.symm.trans hArr) hk (fun _ hm => nomatch hm)
  | @RawW.ValRepOk.data _ _ _ _ _ _ _ _ fs hD hc hNoArr hCtor hfs => by
    obtain ⟨hA, hC⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
      (m₁ := m₁) (m₂ := m₂) himm
    have hfsNil : fs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hCtor
      | loc l => exact absurd rfl (himm l)
      | ctor0 ci => simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
    subst hfsNil
    cases hfs
    exact .data hD hc (hA.symm.trans hNoArr) (hC.symm.trans hCtor) .nil

private theorem natMap_contains_insert {α : Type} (s : Src.NatMap α) (k : Nat) (v : α) (x : Nat) :
    (s.insert k v).contains x = (x == k || s.contains x) := by
  simp only [Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : x = k
  · subst h; simp
  · simp [h, beq_false_of_ne h]

mutual
theorem nonNatSwitchVars_mono (K : Lam.Known) (c : Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchVars K c s).contains x = true := by
  cases c with
  | bind _ _ k =>
    exact nonNatSwitchVars_mono K k s x hx
  | jp _ _ _ b k =>
    exact nonNatSwitchVars_mono K k _ x (nonNatSwitchVars_mono K b s x hx)
  | case y alts d =>
    apply nonNatSwitchOpt_mono K d _ x
    apply nonNatSwitchAlts_mono K alts _ x
    split
    · exact hx
    · simp [Src.NatSet.insert, natMap_contains_insert, hx]
  | jmp _ _ | ret _ | tcall _ _ | trap => exact hx

theorem nonNatSwitchAlts_mono (K : Lam.Known) (alts : List Fir.Alt) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchAlts K alts s).contains x = true := by
  cases alts with
  | nil => exact hx
  | cons a rest =>
    cases a with
    | mk _ b => exact nonNatSwitchAlts_mono K rest _ x (nonNatSwitchVars_mono K b s x hx)

theorem nonNatSwitchOpt_mono (K : Lam.Known) (o : Option Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchOpt K o s).contains x = true := by
  cases o with
  | none => exact hx
  | some c => exact nonNatSwitchVars_mono K c s x hx
end

mutual
theorem nonNatSwitchVars_sub (K : Lam.Known) (c : Fir.Code) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchVars K c s₁).contains x = true) :
    (Raw.nonNatSwitchVars K c s₂).contains x = true := by
  cases c with
  | bind _ _ k =>
    exact nonNatSwitchVars_sub K k s₁ s₂ hsub x hx
  | jp _ _ _ b k =>
    exact nonNatSwitchVars_sub K k _ _ (nonNatSwitchVars_sub K b s₁ s₂ hsub) x hx
  | case z alts d =>
    apply nonNatSwitchOpt_sub K d _ _ _ x hx
    apply nonNatSwitchAlts_sub K alts _ _
    intro y hy
    split at hy <;> rename_i hnat
    · rw [ite_eq_left hnat]; exact hsub y hy
    · rw [ite_eq_right hnat]
      simp only [Src.NatSet.insert, natMap_contains_insert, Bool.or_eq_true] at hy ⊢
      rcases hy with h1 | h2
      · exact .inl h1
      · exact .inr (hsub y h2)
  | jmp _ _ | ret _ | tcall _ _ | trap => exact hsub x hx

theorem nonNatSwitchAlts_sub (K : Lam.Known) (alts : List Fir.Alt) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchAlts K alts s₁).contains x = true) :
    (Raw.nonNatSwitchAlts K alts s₂).contains x = true := by
  cases alts with
  | nil => exact hsub x hx
  | cons a rest =>
    cases a with
    | mk _ b =>
      exact nonNatSwitchAlts_sub K rest _ _ (nonNatSwitchVars_sub K b s₁ s₂ hsub) x hx

theorem nonNatSwitchOpt_sub (K : Lam.Known) (o : Option Fir.Code) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchOpt K o s₁).contains x = true) :
    (Raw.nonNatSwitchOpt K o s₂).contains x = true := by
  cases o with
  | none => exact hsub x hx
  | some c => exact nonNatSwitchVars_sub K c s₁ s₂ hsub x hx
end

theorem nonNatSwitchVars_of_leaf (K : Lam.Known) (c : Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : (Raw.nonNatSwitchVars K c .leaf).contains x = true) :
    (Raw.nonNatSwitchVars K c s).contains x = true :=
  nonNatSwitchVars_sub K c .leaf s (fun _ h => by simp [Src.NatMap.contains, Src.NatMap.get?] at h) x hx

theorem nonNatSwitchAlts_mem (K : Lam.Known) {alts : List Fir.Alt} {s : Src.NatSet}
    {a : Fir.Alt} (ha : a ∈ alts) {x : Nat}
    (hx : (Raw.nonNatSwitchVars K a.body .leaf).contains x = true) :
    (Raw.nonNatSwitchAlts K alts s).contains x = true := by
  induction alts generalizing s with
  | nil => cases ha
  | cons hd tl ih =>
    cases hd with
    | mk _ b =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact nonNatSwitchAlts_mono K tl _ x (nonNatSwitchVars_of_leaf K b s x hx)
      · exact ih hmem

/-- Consumed cursor for `ArrayNative.consume` over `arrRawTablesOf` (`LowerRaw`). -/
def ArrConsumedCursor (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop :=
  ∃ rest, source.rest.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) = .ok rest ∧
    CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs) lp { source with rest } target

theorem ArrConsumedCursor.withEnvs {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    ArrConsumedCursor F P pairs lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } uniqSets := by
  obtain ⟨rest, lowering, position⟩ := cursor
  exact ⟨rest, lowering, position.withEnvs sourceEnv targetEnv destinations⟩

theorem ArrConsumedCursor.next {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail) :
    ∃ actual rest,
      ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets = .ok actual ∧
      tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) = .ok rest ∧
      CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs) lp
        { source with rest := actual :: rest } target := by
  obtain ⟨rest, lowering, position⟩ := cursor
  rw [head, List.mapM_cons] at lowering
  cases hc : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets with
  | error _ => simp [hc, bind, Except.bind] at lowering
  | ok actual =>
    cases ht : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) with
    | error _ => simp [hc, ht, bind, Except.bind] at lowering
    | ok remaining =>
      simp only [hc, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowering
      subst rest
      exact ⟨actual, remaining, rfl, rfl, position⟩

theorem ArrConsumedCursor.head {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f i : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[i]? = some block) (sourceEnv : Own.Env) (targetEnv : Lir.Env)
    (ll : ListLayout := {}) :
    ∃ offset, ArrConsumedCursor F P pairs
      (arrSourceStage P (arrRawSource config F P pairs) main ll)
      { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } uniqSets := by
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, layout, hung⟩ :=
    arrSource_raw_layout consuming lowered main range ll
  rw [lookup] at originalLookup; cases originalLookup
  obtain ⟨body, consumedBody, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨offset, _, _, _, ⟨eoff, start, _, rfl | ⟨rfl, _, _, hlg⟩⟩, _⟩ := layout.chunk targetBlock
  · exact ⟨offset, body, consumedBody,
      CursorRaw.head consumedLookup targetLookup layout targetBlock start
        (fun hi => by subst hi; exact hung.2 consumedFd _ targetBlock) sourceEnv targetEnv⟩
  · exact False.elim (hung.2 consumedFd _ targetBlock hlg)

/-- Concrete frame invariant on the certified RC array route (with width-indexed raw scalars). -/
structure ArrFrameState (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (addresses : AddressMap) (heapSize bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : ArrConsumedCursor F P pairs lp source target uniqSets
  words : FusedWords addresses
    (RawW.OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
    bound source.env target.env
  raws : RawW.RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env
  bounded : Own.Plain.EnvBounded heapSize source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
    source.env

theorem ArrFrameState.placeFresh {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {addresses : AddressMap} {oldSize newSize bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (before : ArrFrameState F P pairs lp addresses oldSize bound function source target uniqSets)
    (growth : oldSize ≤ newSize) (address : Lir.Word) :
    ArrFrameState F P pairs lp (placeAddr addresses oldSize address) newSize bound function source target uniqSets :=
  ⟨before.lookup, before.cursor,
    before.words.placeFresh before.bounded address,
    before.raws,
    before.bounded.mono growth, before.compatible⟩

/-- Unified heap invariant shared across activations and callers on the certified RC array route. -/
structure ArrHeapState (P : Program) (pairs : List (Nat × Cfg.Fun))
    (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  ready : UnifiedAllocatorReady H addresses mem (Own.Rc.holdRoots external roots)
    context base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  compatible : ArrHeapCtorOk (arrTablesOf P pairs) H
  extent : limit.toNat - base.toNat ≤ regionBytes

/-- `fs` is a branch-narrowing refinement of `fs0` (via zero or more `FunShapes.refineVar` steps):
same `ret` and `joins`, and every variable either has its original shape or a tighter `.natLt k`. -/
structure FsRefines (fs fs0 : Fir.Shape.FunShapes) : Prop where
  retEq : fs.ret = fs0.ret
  joinsEq : fs.joins = fs0.joins
  varEqOrNatLt : ∀ z, fs.var z = fs0.var z ∨
    ∃ k, fs.var z = .natLt k ∧ (Shape.Shape.natLt k).le (fs0.var z) = true

theorem FsRefines.refl (fs : Fir.Shape.FunShapes) : FsRefines fs fs :=
  ⟨rfl, rfl, fun _ => .inl rfl⟩

theorem FsRefines.var_le {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (z : Fir.Var) :
    (fs.var z).le (fs0.var z) = true := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle⟩
  · rw [heq]; exact Shape.Shape.le_refl _
  · rw [hk]; exact hle

theorem FsRefines.join_eq {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (j : Fir.JoinId) :
    fs.join j = fs0.join j := by
  simp only [Fir.Shape.FunShapes.join, h.joinsEq]

theorem FsRefines.refineVar {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (x : Fir.Var) (bound : Nat) : FsRefines (fs.refineVar x bound) fs0 where
  retEq := (Fir.Proof.Shape.refineVar_ret fs x bound).trans h.retEq
  joinsEq := (Fir.Proof.Shape.refineVar_joins fs x bound).trans h.joinsEq
  varEqOrNatLt := fun z => by
    by_cases hzx : z = x
    · subst hzx
      unfold Fir.Shape.FunShapes.refineVar
      dsimp only
      split
      · rename_i hcond
        rw [Bool.and_eq_true] at hcond
        right
        refine ⟨bound, by simp [Fir.Shape.FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert], ?_⟩
        rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle0⟩
        · rw [← heq]; exact hcond.1
        · rw [hk] at hcond
          cases hσ : fs0.var z <;> rw [hσ] at hle0 <;> simp [Shape.Shape.le] at hle0 hcond ⊢ <;> omega
      · exact h.varEqOrNatLt z
    · rw [Fir.Proof.Shape.refineVar_var_ne fs bound hzx]
      exact h.varEqOrNatLt z

theorem FsRefines.var_eq_of_not_natLt {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (z : Fir.Var) (hnot : ∀ k, fs.var z ≠ .natLt k) : fs.var z = fs0.var z := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, _⟩
  · exact heq
  · exact absurd hk (hnot k)

theorem FsRefines.argShape_eq_or_natLt {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (a : Fir.Arg) :
    Fir.Shape.argShape fs a = Fir.Shape.argShape fs0 a ∨
      ∃ k, Fir.Shape.argShape fs a = .natLt k ∧
        (Shape.Shape.natLt k).le (Fir.Shape.argShape fs0 a) = true := by
  cases a with
  | var z => exact h.varEqOrNatLt z
  | lit l => cases l <;> exact .inl rfl
  | erased => exact .inl rfl

theorem FsRefines.valRepOk_iff {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel α}
    {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (z : Fir.Var) (v : α) :
    RawW.ValRepOk cert rep (fs.var z) v ↔ RawW.ValRepOk cert rep (fs0.var z) v := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle⟩
  · rw [heq]
  · rw [hk]
    cases hσ : fs0.var z with
    | any => exact ⟨fun hv => by cases hv with | natLt hb => exact .any hb,
        fun hv => by cases hv with | any hb => exact .natLt hb⟩
    | nat => exact ⟨fun hv => by cases hv with | natLt hb => exact .nat hb,
        fun hv => by cases hv with | nat hb => exact .natLt hb⟩
    | natLt _ => exact ⟨fun hv => by cases hv with | natLt hb => exact .natLt hb,
        fun hv => by cases hv with | natLt hb => exact .natLt hb⟩
    | word _ => exact ⟨fun hv => by cases hv with | natLt hb => exact .word hb,
        fun hv => by cases hv with | word hb => exact .natLt hb⟩
    | _ => rw [hσ] at hle; simp [Shape.Shape.le] at hle

/-- Active `CodeOk` invariant for an activation: either ordinary `CodeOk` under `fs`, or the
post-comparison intermediate state of `CodeOk.caseNatBound` right before `.case b alts d`
(preserved across any `.inc`/`.dec` instructions inserted between the comparison and the case). -/
def ArrCodeOk (F : Fir.Program) (fs : Fir.Shape.FunShapes) (sourceEnv : Fir.Env)
    (code : Fir.Code) : Prop :=
  Fir.Shape.CodeOk F (arrLayoutOf F).cert fs code ∨
    ∃ (b : Fir.Var) (fact : Fir.Shape.NatBoundFact) (alts : List Fir.Alt)
      (d : Option Fir.Code) (rv : Fir.Val),
      code = .case b alts d ∧
      sourceEnv.get? b = some rv ∧
      (∀ key flds, rv.asCtor F.known = some (key, flds) →
        fact.matchesKey F.known key = true →
        ∃ n, sourceEnv.get? fact.var = some (.lit (.nat n)) ∧ n < fact.bound) ∧
      Fir.Shape.AltsOkBound F (arrLayoutOf F).cert fs fact alts ∧
      Fir.Shape.OptOk F (arrLayoutOf F).cert fs d

theorem ArrCodeOk.of_nonCase {F : Fir.Program} {fs : Fir.Shape.FunShapes} {sourceEnv : Fir.Env}
    {c : Fir.Code} (h : ArrCodeOk F fs sourceEnv c) (hne : ∀ b alts d, c ≠ .case b alts d) :
    Fir.Shape.CodeOk F (arrLayoutOf F).cert fs c := by
  rcases h with hco | ⟨b, _, alts, d, _, heq, _⟩
  · exact hco
  · exact absurd heq (hne b alts d)

theorem ArrCodeOk.step_prim {F : Fir.Program} {fs : Fir.Shape.FunShapes} {sourceEnv : Fir.Env}
    {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg} {k : Fir.Code} {rv : Fir.Val}
    (h : ArrCodeOk F fs sourceEnv (.bind x (.prim op args) k))
    (heval : Fir.evalRhs F sourceEnv (.prim op args) = .ok rv) :
    Fir.Shape.RhsOk F (arrLayoutOf F).cert fs (.prim op args) (fs.var x) ∧
      ArrCodeOk F fs (sourceEnv.insert x rv) k := by
  have hco := h.of_nonCase (fun _ _ _ heq => by cases heq)
  cases hco with
  | bind hrhsOk hkOk => exact ⟨hrhsOk, .inl hkOk⟩
  | caseNatBound hfact hne hboolNe hrhsOk haltsB hd =>
    rename_i fact alts d
    refine ⟨hrhsOk, .inr ⟨x, fact, alts, d, rv, rfl,
      by rw [Src.NatMap.get?_insert_self], ?_, haltsB, hd⟩⟩
    intro key flds hasc hmatch
    obtain ⟨n, hget, hltN⟩ := Fir.Proof.Shape.natBound_sound hfact hboolNe heval hasc hmatch
    exact ⟨n, by rw [Src.NatMap.get?_insert, ite_eq_right hne]; exact hget, hltN⟩

/-- Certified shape & static array-representation invariant for an activation on the array route. -/
structure ArrShapeState (F : Fir.Program) (H : Own.Heap nc) (addresses : AddressMap)
    (memory : X86.Memory) (f : Nat) (Γ : Ctx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (sourceJoins : List Fir.JEntry) (ownedJoins : List Own.Plain.JEntry)
    (code : Own.Plain.Code) : Prop where
  codeOk : ∃ fs : Fir.Shape.FunShapes,
    FsRefines fs ((arrLayoutOf F).cert.fn f) ∧
    ArrCodeOk F fs sourceEnv (Own.Plain.eraseCode code) ∧
    Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs sourceEnv
  codeFlows : Fir.ShapeInfer.codeFlowsData F (arrLayoutOf F).cert
    (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert) ((arrLayoutOf F).cert.fn f)
    (Own.Plain.eraseCode code) = true
  arrCode : Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f)
    (Own.Plain.eraseCode code) = true
  noSwitchRaw : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode code) .leaf).contains x = true →
    (arrLayoutOf F).varWidth f x = none
  envOk : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc
    ((arrLayoutOf F).cert.fn f) sourceEnv
  envRepOk : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v
  immEnvRepOk : ∀ x v, ownedEnv.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v
  joinsOk : ∀ je ∈ sourceJoins,
    ∃ fsJ : Fir.Shape.FunShapes,
      FsRefines fsJ ((arrLayoutOf F).cert.fn f) ∧
      Fir.Shape.ParamsOk fsJ je.params (fsJ.join je.id) ∧
      Fir.Shape.CodeOk F (arrLayoutOf F).cert fsJ je.body ∧
      Fir.ShapeInfer.codeFlowsData F (arrLayoutOf F).cert
        (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert) ((arrLayoutOf F).cert.fn f) je.body = true ∧
      Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f) je.body = true ∧
      (∀ x, (Raw.nonNatSwitchVars F.known je.body .leaf).contains x = true →
        (arrLayoutOf F).varWidth f x = none) ∧
      Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fsJ je.env
  joinsImmRepOk : ∀ je ∈ ownedJoins, ∀ x v, je.env.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v

theorem ArrShapeState.preserve {F : Fir.Program} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code}
    (before : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H')
    (hbnd : Own.Plain.EnvBounded H.size ownedEnv)
    (havailSub : ∀ x, Γ'.avail x = true → Γ.avail x = true)
    (hden' : ∀ x v, Γ'.avail x = true → ownedEnv.get? x = some v → ∃ w, Own.Proof.Den H' v w) :
    ArrShapeState F H' addresses' mem' f Γ' sourceEnv ownedEnv sourceJoins ownedJoins code where
  codeOk := before.codeOk
  codeFlows := before.codeFlows
  arrCode := before.arrCode
  noSwitchRaw := before.noSwitchRaw
  envOk := before.envOk
  envRepOk := fun x v ha hx =>
    ValRepOk_preserve hready hHok hak hlb.2
      (before.envRepOk x v (havailSub x ha) hx) (hden' x v ha hx) (hbnd x v hx)
  immEnvRepOk := fun x v hx himm => ValRepOk_imm_irrel himm (before.immEnvRepOk x v hx himm)
  joinsOk := before.joinsOk
  joinsImmRepOk := fun je hje x v hx himm =>
    ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje x v hx himm)

/-- Helper lemmas for the `hasToList = false` static invariant across `Fir` and `Own.Plain`. -/
theorem program_hasToList_fun {F : Fir.Program} (hno : F.hasToList = false)
    {f : Nat} {fd : Fir.Fun} (hr : f < F.size) (hf : F.fun? f = some fd) :
    fd.body.hasToList = false := by
  unfold Fir.Program.hasToList at hno
  cases h : fd.body.hasToList with
  | false => rfl
  | true =>
    exfalso
    have hany : (List.range F.size).any (fun f => match F.fun? f with
        | some fd => fd.body.hasToList | none => false) = true :=
      List.any_eq_true.mpr ⟨f, List.mem_range.mpr hr, by simp [hf, h]⟩
    exact Bool.noConfusion (hany.symm.trans hno)

theorem code_hasToList_bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code}
    (h : (Fir.Code.bind x rhs k).hasToList = false) :
    rhs.isToListPrim = false ∧ k.hasToList = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem rhs_isToListPrim_ne {op : Src.ArrOp} {args : List Fir.Arg}
    (h : (Fir.Rhs.prim (.arr op) args).isToListPrim = false) : op ≠ .toList := by
  intro heq; subst heq; simp [Fir.Rhs.isToListPrim] at h

theorem code_hasToList_jp {j : Fir.JoinId} {ps : List Fir.Var} {rec : Bool} {b k : Fir.Code}
    (h : (Fir.Code.jp j ps rec b k).hasToList = false) :
    b.hasToList = false ∧ k.hasToList = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem code_hasToList_case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code}
    (h : (Fir.Code.case x alts d).hasToList = false) :
    Fir.altsHaveToList alts = false ∧ Fir.optHasToList d = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem lookupJ_hasToList {j : Fir.JoinId} {js : List Fir.JEntry} {entry : Fir.JEntry}
    {rest : List Fir.JEntry}
    (hjs : ∀ je ∈ js, je.body.hasToList = false)
    (hfind : Fir.lookupJ j js = some (entry, rest)) :
    entry.body.hasToList = false ∧ ∀ je ∈ entry.after rest, je.body.hasToList = false := by
  induction js with
  | nil => simp [Fir.lookupJ] at hfind
  | cons hd tl ih =>
    simp only [Fir.lookupJ] at hfind
    split at hfind
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨h1, h2⟩ := hfind
      subst h1; subst h2
      have hhd : hd.body.hasToList = false := hjs hd List.mem_cons_self
      have htl : ∀ je ∈ tl, je.body.hasToList = false :=
        fun je hje => hjs je (List.mem_cons_of_mem _ hje)
      refine ⟨hhd, fun je hje => ?_⟩
      unfold Fir.JEntry.after at hje
      split at hje
      · rcases List.mem_cons.mp hje with rfl | hmem
        · exact hhd
        · exact htl je hmem
      · exact htl je hje
    · exact ih (fun je hje => hjs je (List.mem_cons_of_mem _ hje)) hfind

/-- Every live cell stored in an active reset slot is a constructor cell (never an array cell). -/
def SlotsNonArr {nc : Bool} (H : Own.Heap nc) (Γ : Ctx) (rslots : Src.NatMap Own.RVal) : Prop :=
  ∀ s l r m b, Γ.rset.contains s = true → rslots.get? s = some (.loc l) →
    H.cell? l = some (.live r m b) → b.ctor.key ≠ .arr

theorem SlotsNonArr.empty {nc : Bool} {H : Own.Heap nc} {Γ : Ctx} :
    SlotsNonArr H Γ .leaf := fun _ _ _ _ _ _ hr => by simp [Src.NatMap.get?] at hr

theorem SlotsNonArr.of_rset_sub {nc : Bool} {H : Own.Heap nc} {Γ Γ' : Ctx}
    {rslots : Src.NatMap Own.RVal} (h : SlotsNonArr H Γ rslots)
    (hr : ∀ s, Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H Γ' rslots := fun s l r m b hs => h s l r m b (hr s hs)

theorem SlotsNonArr.of_liveBack_owned {nc : Bool} {functions : Own.Plain.Signatures}
    {H H' : Own.Heap nc} {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal} {lex : Own.Plain.Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (h : SlotsNonArr H Γ rslots)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hlb : LiveBack H H')
    (hr : ∀ s, Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H' Γ' rslots := by
  intro s l r m b hs hrs hcl
  have hs0 := hr s hs
  cases hg : Γ.rset.get? s with
  | none => simp [Src.NatMap.contains, hg] at hs0
  | some p =>
    obtain ⟨sv, hsv, hcase⟩ := st.rsetOk s p.1 p.2 hg
    rw [hrs] at hsv; cases hsv
    rcases hcase with ⟨hEq, _⟩ | ⟨l', b', hEq, hcl0, _⟩
    · cases hEq
    · cases hEq
      have hlt : l < H.size := Own.Proof.cell?_some hcl0
      obtain ⟨r0, hcl1⟩ := hlb.2 l r m b hlt hcl
      exact h s l r0 m b hs0 hrs hcl1

theorem SlotsNonArr.of_erase {nc : Bool} {functions : Own.Plain.Signatures}
    {H H' : Own.Heap nc} {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal} {lex : Own.Plain.Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun} {s0 : Nat}
    (h : SlotsNonArr H Γ rslots)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hlb : LiveBack H H')
    (hr : ∀ s, s ≠ s0 → Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H' Γ' (rslots.erase s0) := by
  intro s l r m b hs hrs hcl
  by_cases hss : s = s0
  · subst hss; simp [Src.NatMap.get?_erase] at hrs
  · rw [Src.NatMap.get?_erase, ite_eq_right hss] at hrs
    have hs0 := hr s hss hs
    cases hg : Γ.rset.get? s with
    | none => simp [Src.NatMap.contains, hg] at hs0
    | some p =>
      obtain ⟨sv, hsv, hcase⟩ := st.rsetOk s p.1 p.2 hg
      rw [hrs] at hsv; cases hsv
      rcases hcase with ⟨hEq, _⟩ | ⟨l', b', hEq, hcl0, _⟩
      · cases hEq
      · cases hEq
        obtain ⟨r0, hcl1⟩ := hlb.2 l r m b (Own.Proof.cell?_some hcl0) hcl
        exact h s l r0 m b hs0 hrs hcl1

private theorem rset_takeConsumed {Γ Γ' : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg}
    (ht : Own.Plain.takeConsumed Γ modes args = .ok Γ') : Γ'.rset = Γ.rset := by
  induction modes generalizing Γ args with
  | nil =>
    cases args <;> (simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl)
  | cons m ms ih =>
    cases args with
    | nil =>
      simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl
    | cons a as =>
      cases m with
      | consume =>
        cases a with
        | var x =>
          simp only [Own.Plain.takeConsumed, bind, Except.bind] at ht
          cases h1 : Γ.take x with
          | error _ => simp [h1] at ht
          | ok Γ₁ =>
            rw [h1] at ht
            exact (ih ht).trans (Own.Plain.Ctx.take_weaker h1).rset
        | lit _ | erased => exact ih ht
      | read | imm => exact ih ht

private theorem rset_markImm {Γ : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg} :
    (Own.Plain.markImm Γ modes args).rset = Γ.rset := by
  induction modes generalizing Γ args with
  | nil => cases args <;> rfl
  | cons m ms ih =>
    cases args with
    | nil => cases m <;> rfl
    | cons a as =>
      cases m with
      | imm =>
        cases a with
        | var y => exact ih
        | lit _ | erased => exact ih
      | consume | read => exact ih

theorem rset_primStep {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var} {args : List Fir.Arg}
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.primStep at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  cases hn : Γ.needArgs args with
  | error _ => simp [hn] at hp
  | ok _ =>
    simp only [hn] at hp
    cases ht : Own.Plain.takeConsumed Γ sig.args args with
    | error _ => simp [ht] at hp
    | ok Γ₁ =>
      simp only [ht] at hp
      cases hc : Own.Plain.checkRead Γ₁ sig.args args with
      | error _ => simp [hc] at hp
      | ok _ =>
        simp only [hc] at hp
        have hr1 : Γ₁.rset = Γ.rset := rset_takeConsumed ht
        have hr2 : (Own.Plain.markImm Γ₁ sig.args args).rset = Γ₁.rset := rset_markImm
        have hr3 : (if sig.release then (Own.Plain.markImm Γ₁ sig.args args).release
            else Own.Plain.markImm Γ₁ sig.args args).rset = Γ.rset := by
          split <;> simp [Ctx.release, hr2, hr1]
        cases hres : sig.result with
        | imm => rw [hres] at hp; cases hp; exact hr3
        | fresh u => cases u <;> (rw [hres] at hp; cases hp; exact hr3)
        | borrowed _ => rw [hres] at hp; cases hp; exact hr3

private theorem rset_clearBorrowedUniq {Γ : Ctx} {bs : List Bool} {args : List Fir.Arg} :
    (Γ.clearBorrowedUniq bs args).rset = Γ.rset := by
  induction bs generalizing Γ args with
  | nil => cases args <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
  | cons b bs ih =>
    cases args with
    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
    | cons a as =>
      cases b with
      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih
      | true =>
        cases a with
        | var y =>
          simp only [Own.Plain.Ctx.clearBorrowedUniq]
          split
          · exact ih
          · exact ih
        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih

theorem rset_bindStep {Γ Γ' : Ctx} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {nc : Bool} (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    Γ'.rset = Γ.rset := by
  cases r with
  | prim op args => exact rset_primStep hb
  | arg a =>
    cases a with
    | lit _ | erased => simp only [Own.Plain.bindStep, Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb; rfl
    | var y =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
      split at hb
      · simp only [Except.ok.injEq] at hb; subst hb; split <;> rfl
      · split at hb
        · simp only [Except.ok.injEq] at hb; subst hb; rfl
        · simp only [bind, Except.bind, pure, Except.pure] at hb
          cases ht : Γ.take y with
          | error _ => simp [ht] at hb
          | ok Γ₁ =>
            simp only [ht, Except.ok.injEq] at hb; subst hb
            have hw := Own.Plain.Ctx.take_weaker ht
            split <;> exact hw.rset
  | ctor c args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
    split at hb
    · simp only [Except.ok.injEq] at hb; subst hb; split <;> rfl
    · simp only [bind, Except.bind, pure, Except.pure] at hb
      cases ht : Γ.takeArgs args with
      | error _ => simp [ht] at hb
      | ok Γ₁ =>
        simp only [ht, Except.ok.injEq] at hb; subst hb
        exact (Own.Plain.Ctx.takeArgs_weaker ht).rset
  | proj y key idx =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases hn : Γ.need y "projected" with
    | error _ => simp [hn] at hb
    | ok _ =>
      simp only [hn, Except.ok.injEq] at hb; subst hb
      split
      · rfl
      · split <;> rfl
  | call f args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases ht : Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args with
    | error _ => simp [ht] at hb
    | ok Γ₁ =>
      simp only [ht] at hb
      cases hc : Γ₁.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hc] at hb
      | ok _ =>
        simp only [hc, Except.ok.injEq] at hb; subst hb
        have hw := Own.Plain.Ctx.takeOwnedUniqueArgs_weaker ht
        have hr := rset_clearBorrowedUniq (Γ := Γ₁) (bs := borrows.getD f []) (args := args)
        split <;> exact hr.trans hw.rset

theorem rset_inc {Γ Γ' : Ctx} {x n : Nat} (hinc : Γ.inc x n = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.inc at hinc
  split at hinc
  · cases hinc
  · split at hinc
    · cases hinc; rfl
    · split at hinc
      · cases hinc; rfl
      · split at hinc
        · cases hinc; rfl
        · split at hinc
          · cases hinc; rfl
          · split at hinc <;> cases hinc

theorem rset_dec {Γ Γ' : Ctx} {x : Fir.Var} (hdec : Γ.dec x = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.dec at hdec
  cases ht : Γ.take x with
  | error _ => simp [ht] at hdec
  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hdec; subst hdec; exact (Own.Plain.Ctx.take_weaker ht).rset

theorem rset_ensureUnique {Γ Γ' : Ctx} {dst src : Fir.Var} (heu : Γ.ensureUnique dst src = .ok Γ') :
    Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.ensureUnique at heu
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at heu
  split at heu
  · cases heu
  · split at heu
    · simp only [Except.ok.injEq] at heu; subst heu; split <;> rfl
    · cases ht : Γ.take src with
      | error _ => simp [ht] at heu
      | ok Γ₁ => simp only [ht, Except.ok.injEq] at heu; subst heu; exact (Own.Plain.Ctx.take_weaker ht).rset

private theorem projOf_takeConsumed {Γ Γ' : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg}
    (ht : Own.Plain.takeConsumed Γ modes args = .ok Γ') : Γ'.projOf = Γ.projOf := by
  induction modes generalizing Γ args with
  | nil =>
    cases args <;> (simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl)
  | cons m ms ih =>
    cases args with
    | nil =>
      simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl
    | cons a as =>
      cases m with
      | consume =>
        cases a with
        | var x =>
          simp only [Own.Plain.takeConsumed, bind, Except.bind] at ht
          cases h1 : Γ.take x with
          | error _ => simp [h1] at ht
          | ok Γ₁ =>
            rw [h1] at ht
            exact (ih ht).trans (Own.Plain.Ctx.take_weaker h1).projOf
        | lit _ | erased => exact ih ht
      | read | imm => exact ih ht

private theorem projOf_markImm {Γ : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg} :
    (Own.Plain.markImm Γ modes args).projOf = Γ.projOf := by
  induction modes generalizing Γ args with
  | nil => cases args <;> rfl
  | cons m ms ih =>
    cases args with
    | nil => cases m <;> rfl
    | cons a as =>
      cases m with
      | imm =>
        cases a with
        | var y => exact ih
        | lit _ | erased => exact ih
      | consume | read => exact ih

theorem projOf_primStep {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var} {args : List Fir.Arg}
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.primStep at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  cases hn : Γ.needArgs args with
  | error _ => simp [hn] at hp
  | ok _ =>
    simp only [hn] at hp
    cases ht : Own.Plain.takeConsumed Γ sig.args args with
    | error _ => simp [ht] at hp
    | ok Γ₁ =>
      simp only [ht] at hp
      cases hc : Own.Plain.checkRead Γ₁ sig.args args with
      | error _ => simp [hc] at hp
      | ok _ =>
        simp only [hc] at hp
        have hr1 : Γ₁.projOf = Γ.projOf := projOf_takeConsumed ht
        have hr2 : (Own.Plain.markImm Γ₁ sig.args args).projOf = Γ₁.projOf := projOf_markImm
        have hr3 : (if sig.release then (Own.Plain.markImm Γ₁ sig.args args).release
            else Own.Plain.markImm Γ₁ sig.args args).projOf = Γ.projOf := by
          split <;> simp [Ctx.release, hr2, hr1]
        cases hres : sig.result with
        | imm => rw [hres] at hp; cases hp; exact hr3
        | fresh u => cases u <;> (rw [hres] at hp; cases hp; exact hr3)
        | borrowed _ => rw [hres] at hp; cases hp; exact hr3

theorem projOf_clearBorrowedUniq {Γ : Ctx} {bs : List Bool} {args : List Fir.Arg} :
    (Γ.clearBorrowedUniq bs args).projOf = Γ.projOf := by
  induction bs generalizing Γ args with
  | nil => cases args <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
  | cons b bs ih =>
    cases args with
    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
    | cons a as =>
      cases b with
      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih
      | true =>
        cases a with
        | var y =>
          simp only [Own.Plain.Ctx.clearBorrowedUniq]
          split
          · exact ih
          · exact ih
        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih

/-- A binding leaves `projOf` unchanged, except that a projection binding records its destination. -/
theorem projOf_bindStep {Γ Γ' : Ctx} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {nc : Bool} (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    Γ'.projOf = Γ.projOf ∨
      ∃ y key idx, r = .proj y key idx ∧ Γ'.projOf = Γ.projOf.insert x (y, key, idx) := by
  cases r with
  | prim op args => exact .inl (projOf_primStep hb)
  | arg a =>
    cases a with
    | lit _ | erased =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb; exact .inl rfl
    | var y =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
      split at hb
      · simp only [Except.ok.injEq] at hb; subst hb; exact .inl (by split <;> rfl)
      · split at hb
        · simp only [Except.ok.injEq] at hb; subst hb; exact .inl rfl
        · simp only [bind, Except.bind, pure, Except.pure] at hb
          cases ht : Γ.take y with
          | error _ => simp [ht] at hb
          | ok Γ₁ =>
            simp only [ht, Except.ok.injEq] at hb; subst hb
            have hw := Own.Plain.Ctx.take_weaker ht
            exact .inl (by split <;> exact hw.projOf)
  | ctor c args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
    split at hb
    · simp only [Except.ok.injEq] at hb; subst hb; exact .inl (by split <;> rfl)
    · simp only [bind, Except.bind, pure, Except.pure] at hb
      cases ht : Γ.takeArgs args with
      | error _ => simp [ht] at hb
      | ok Γ₁ =>
        simp only [ht, Except.ok.injEq] at hb; subst hb
        exact .inl (Own.Plain.Ctx.takeArgs_weaker ht).projOf
  | proj y key idx =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases hn : Γ.need y "projected" with
    | error _ => simp [hn] at hb
    | ok _ =>
      simp only [hn, Except.ok.injEq] at hb; subst hb
      refine .inr ⟨y, key, idx, rfl, ?_⟩
      split
      · rfl
      · split <;> rfl
  | call f args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases ht : Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args with
    | error _ => simp [ht] at hb
    | ok Γ₁ =>
      simp only [ht] at hb
      cases hc : Γ₁.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hc] at hb
      | ok _ =>
        simp only [hc, Except.ok.injEq] at hb; subst hb
        have hw := Own.Plain.Ctx.takeOwnedUniqueArgs_weaker ht
        have hr := projOf_clearBorrowedUniq (Γ := Γ₁) (bs := borrows.getD f []) (args := args)
        exact .inl (by split <;> exact hr.trans hw.projOf)

theorem projOf_inc {Γ Γ' : Ctx} {x n : Nat} (hinc : Γ.inc x n = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.inc at hinc
  split at hinc
  · cases hinc
  · split at hinc
    · cases hinc; rfl
    · split at hinc
      · cases hinc; rfl
      · split at hinc
        · cases hinc; rfl
        · split at hinc
          · cases hinc; rfl
          · split at hinc <;> cases hinc

theorem projOf_dec {Γ Γ' : Ctx} {x : Fir.Var} (hdec : Γ.dec x = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.dec at hdec
  cases ht : Γ.take x with
  | error _ => simp [ht] at hdec
  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hdec; subst hdec; exact (Own.Plain.Ctx.take_weaker ht).projOf

theorem projOf_ensureUnique {Γ Γ' : Ctx} {dst src : Fir.Var} (heu : Γ.ensureUnique dst src = .ok Γ') :
    Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.ensureUnique at heu
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at heu
  split at heu
  · cases heu
  · split at heu
    · simp only [Except.ok.injEq] at heu; subst heu; split <;> rfl
    · cases ht : Γ.take src with
      | error _ => simp [ht] at heu
      | ok Γ₁ => simp only [ht, Except.ok.injEq] at heu; subst heu; exact (Own.Plain.Ctx.take_weaker ht).projOf

/-- No variable recorded as a constructor field projection is in the replayed `@unique` set `U`.
`ArrayUniq` inserts only binding destinations, which are fresh, and erases the destination of a
projection. Used to keep `ArrayUniq.UOk` across `Ctx.promoteResetFields`, which drops the
uniqueness of a projected field that it does not promote. -/
def ProjNotIn (Γ : Ctx) (U : Src.NatSet) : Prop :=
  ∀ z, Γ.projOf.get? z ≠ none → U.contains z = false

theorem ProjNotIn.of_sub {Γ Γ' : Ctx} {U U' : Src.NatSet} (h : ProjNotIn Γ U)
    (hproj : Γ'.projOf = Γ.projOf) (hU : ∀ z, U'.contains z = true → U.contains z = true) :
    ProjNotIn Γ' U' := by
  intro z hp
  rw [hproj] at hp
  cases hc : U'.contains z with
  | false => rfl
  | true => have h1 := hU z hc; rw [h z hp] at h1; cases h1

/-- The set may also gain one variable that is not a projection. -/
theorem ProjNotIn.of_insert {Γ Γ' : Ctx} {U U' : Src.NatSet} {x : Fir.Var} (h : ProjNotIn Γ U)
    (hproj : Γ'.projOf = Γ.projOf) (hx : Γ.projOf.get? x = none)
    (hU : ∀ z, U'.contains z = true → U.contains z = true ∨ z = x) :
    ProjNotIn Γ' U' := by
  intro z hp
  rw [hproj] at hp
  cases hc : U'.contains z with
  | false => rfl
  | true =>
    rcases hU z hc with h1 | rfl
    · rw [h z hp] at h1; cases h1
    · exact absurd hx hp

theorem ProjNotIn.erase_sub {U : Src.NatSet} {y z : Fir.Var} (h : (U.erase y).contains z = true) :
    U.contains z = true :=
  ((Own.Plain.Ctx.contains_erase_iff _ _ _).1 h).2

theorem ProjNotIn.eraseArgs_sub {U : Src.NatSet} {args : List Fir.Arg} {z : Fir.Var}
    (h : (ArrayUniq.eraseArgs U args).contains z = true) : U.contains z = true := by
  induction args generalizing U with
  | nil => exact h
  | cons a as ih =>
    cases a with
    | var y => exact ProjNotIn.erase_sub (ih h)
    | lit _ | erased => exact ih h

theorem ProjNotIn.eraseConsumed_sub {U : Src.NatSet} {us : List Own.Plain.ArgUse}
    {args : List Fir.Arg} {z : Fir.Var}
    (h : (ArrayUniq.eraseConsumed U us args).contains z = true) : U.contains z = true := by
  induction us generalizing U args with
  | nil => cases args <;> exact h
  | cons u us ih =>
    cases args with
    | nil => simp only [ArrayUniq.eraseConsumed] at h; exact h
    | cons a as =>
      cases u with
      | consume =>
        cases a with
        | var y => exact ProjNotIn.erase_sub (ih h)
        | lit _ | erased => exact ih h
      | read | imm => exact ih h

theorem ProjNotIn.insert_sub {U : Src.NatSet} {x z : Fir.Var}
    (h : (Src.NatSet.insert U x).contains z = true) : U.contains z = true ∨ z = x :=
  ((Own.Plain.Ctx.contains_insert_iff _ _ _).1 h).symm

theorem ProjNotIn.stepUniqBind_sub {U : Src.NatSet} {x : Fir.Var} {r : Fir.Rhs}
    {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo} {z : Fir.Var}
    (h : (ArrayUniq.stepUniqBind U x r uniqs ctors).contains z = true) : U.contains z = true ∨ z = x := by
  cases r with
  | arg a =>
    cases a with
    | var y =>
      simp only [ArrayUniq.stepUniqBind] at h
      split at h
      · rcases ProjNotIn.insert_sub h with h1 | h1
        · exact .inl (ProjNotIn.erase_sub h1)
        · exact .inr h1
      · exact .inl (ProjNotIn.erase_sub h)
    | lit _ | erased => simp only [ArrayUniq.stepUniqBind] at h; exact ProjNotIn.insert_sub h
  | ctor c args =>
    simp only [ArrayUniq.stepUniqBind] at h
    rcases ProjNotIn.insert_sub h with h1 | h1
    · exact .inl (ProjNotIn.eraseArgs_sub h1)
    · exact .inr h1
  | call f args =>
    simp only [ArrayUniq.stepUniqBind] at h
    split at h
    · rcases ProjNotIn.insert_sub h with h1 | h1
      · exact .inl (ProjNotIn.eraseArgs_sub h1)
      · exact .inr h1
    · exact .inl (ProjNotIn.eraseArgs_sub (ProjNotIn.erase_sub h))
  | proj y key idx => simp only [ArrayUniq.stepUniqBind] at h; exact .inl (ProjNotIn.erase_sub h)
  | prim op args =>
    simp only [ArrayUniq.stepUniqBind] at h
    split at h <;>
      first
      | exact .inl (ProjNotIn.eraseConsumed_sub (ProjNotIn.erase_sub h))
      | exact (ProjNotIn.insert_sub h).imp_left ProjNotIn.eraseConsumed_sub

theorem ProjNotIn.of_bindStep {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors ctors' : List Lam.CtorInfo}
    {nc : Bool} (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? x = none)
    (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    ProjNotIn Γ' (ArrayUniq.stepUniqBind U x r uniqs ctors') := by
  rcases projOf_bindStep hb with hp | ⟨y, key, idx, rfl, hp⟩
  · exact h.of_insert hp hfresh (fun z hz => ProjNotIn.stepUniqBind_sub hz)
  · intro z hz
    simp only [ArrayUniq.stepUniqBind]
    by_cases hzx : z = x
    · subst hzx
      cases hc : (U.erase z).contains z with
      | false => rfl
      | true => exact absurd ((Own.Plain.Ctx.contains_erase_iff _ _ _).1 hc).1 (fun h => h rfl)
    · rw [hp, Src.NatMap.get?_insert_ne _ _ hzx] at hz
      cases hc : (U.erase x).contains z with
      | false => rfl
      | true => have h1 := ProjNotIn.erase_sub hc; rw [h z hz] at h1; cases h1

theorem ProjNotIn.of_primStep {Γ Γ' : Ctx} {U : Src.NatSet} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {op : Lam.Prim} {args : List Fir.Arg} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? x = none)
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ProjNotIn Γ' (ArrayUniq.stepUniqBind U x (.prim op args) uniqs ctors) :=
  h.of_insert (projOf_primStep hp) hfresh (fun _ hz => ProjNotIn.stepUniqBind_sub hz)

theorem ProjNotIn.of_inc {Γ Γ' : Ctx} {U : Src.NatSet} {x n : Nat} (h : ProjNotIn Γ U)
    (hinc : Γ.inc x n = .ok Γ') : ProjNotIn Γ' (U.erase x) :=
  h.of_sub (projOf_inc hinc) (fun _ hz => ProjNotIn.erase_sub hz)

theorem ProjNotIn.of_dec {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} (h : ProjNotIn Γ U)
    (hdec : Γ.dec x = .ok Γ') : ProjNotIn Γ' (U.erase x) :=
  h.of_sub (projOf_dec hdec) (fun _ hz => ProjNotIn.erase_sub hz)

theorem ProjNotIn.of_ensureUnique {Γ Γ' : Ctx} {U : Src.NatSet} {dst src : Fir.Var}
    (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? dst = none)
    (heu : Γ.ensureUnique dst src = .ok Γ') :
    ProjNotIn Γ' (Src.NatSet.insert (U.erase src) dst) :=
  h.of_insert (projOf_ensureUnique heu) hfresh (fun _ hz =>
    (ProjNotIn.insert_sub hz).imp_left ProjNotIn.erase_sub)

theorem ProjNotIn.entryWith (params : List Fir.Var) (bs us ds : List Bool) (U : Src.NatSet) :
    ProjNotIn (Ctx.entryWith params bs us ds) U := by
  intro z h; simp [Ctx.entryWith, Src.NatMap.get?] at h

theorem ProjNotIn.enterWith (Γ : Ctx) (captured params : List Fir.Var) (ju ds : List Bool)
    (U : Src.NatSet) : ProjNotIn (Γ.enterWith captured params ju ds) U := by
  intro z h; simp [Ctx.enterWith, Src.NatMap.get?] at h

theorem projOf_none_of_fresh {nc : Bool} {functions : Own.Plain.Signatures} {H : Own.Heap nc}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List Own.RVal} {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry}
    {Jo : List Own.Plain.JEntry} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Fir.Var} (hfresh : x ∉ live) :
    Γ.projOf.get? x = none ∧ Γ.isUniq x = false := by
  constructor
  · cases h : Γ.projOf.get? x with
    | none => rfl
    | some p => exact absurd (st.projOfKnown x p.1 p.2.1 p.2.2 h).1 hfresh
  · cases h : Γ.isUniq x with
    | false => rfl
    | true =>
      exfalso
      apply hfresh
      apply st.known x
      have h1 := (st.uniqOk x h).1
      cases him : Γ.isImm x with
      | true =>
        simp only [Ctx.isImm] at him
        simp [Ctx.known, him]
      | false =>
        have ht := (h1 him).1
        have ho : Γ.own.contains x = true := by
          simp only [Ctx.tokens, Src.NatMap.getD] at ht
          cases hg : Γ.own.get? x with
          | none => simp [hg] at ht
          | some _ => simp [Src.NatMap.contains, hg]
        simp [Ctx.known, ho]

/-- Combined source/native activation invariant for the certified RC array route. -/
structure ArrActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (H : Own.Heap nc) (addresses : AddressMap) (memory : X86.Memory)
    (external : Nat → Nat)
    (live : List Fir.Var) (Γ : Ctx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := [])
    (jUniqs : Own.Plain.JUniq := .leaf)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf)
    (uniqVars : Src.NatSet := .leaf)
    (strictCtor0 : Bool := true)
    (duns : Own.Plain.DunSigs := .leaf) (retDun : Bool := false)
    (jDuns : Own.Plain.JDun := .leaf) : Prop where
  owned : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv roots
    lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
    jUniqs strictCtor0 duns retDun jDuns
  typed : checkCode Δ Γ code borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 nc
    duns retDun jDuns = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : ArrFrameState F P pairs lp addresses H.size bound function source target uniqSets
  shape : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv sourceJoins ownedJoins code
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (arrTablesOf P pairs) function block source
  noToList : F.hasToList = false → (Own.Plain.eraseCode code).hasToList = false
  joinsNoToList : F.hasToList = false → ∀ je ∈ sourceJoins, je.body.hasToList = false
  uok : ArrayUniq.UOk Γ uniqVars
  uniqSetsOk : ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf) uniqVars code
  joinsUniqOk : ∀ je ∈ ownedJoins,
    ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  /-- Lane D: the release classification holds along the code (as `uniqSetsOk` for `set`). -/
  uniqDecsOk : DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
    uniqVars code
  /-- Lane D: and from the entry set of every saved join body. -/
  joinsDecsOk : ∀ je ∈ ownedJoins,
    DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  projNotIn : ProjNotIn Γ uniqVars
  slotsNonArr : SlotsNonArr H Γ rslots

theorem ArrActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap nc} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : ArrActivation F P pairs lp H addresses memory external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs retUniq priv
      rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses
      (RawW.OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound ownedEnv target.env ∧
    RawW.RawWordsW ((arrLayoutOf F).varWidth source.fn) ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function) ownedEnv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.words.restrict sub,
    ⟨fun hy hW => before.frame.raws.word (sub _ _ hy) hW⟩,
    fun x v hx => before.frame.bounded x v (sub x v hx),
    before.frame.compatible.restrict sub⟩

theorem ArrActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap nc} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : ArrActivation F P pairs lp H addresses memory external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns) :
    ArrActivation F P pairs lp H addresses memory external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals
      jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp_with before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | jp hpsOk hbodyOk hcontOk =>
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnswB : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode body) .leaf).contains x = true →
      (arrLayoutOf F).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_mono F.known (Own.Plain.eraseCode cont) _ x hx)
  have hnswC : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode cont) .leaf).contains x = true →
      (arrLayoutOf F).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode cont) _ x hx)
  have hshape' : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont := {
    codeOk := ⟨fs, href, .inl hcontOk, henvFs⟩
    codeFlows := hflows.2
    arrCode := harrC.2
    noSwitchRaw := hnswC
    envOk := before.shape.envOk
    envRepOk := before.shape.envRepOk
    immEnvRepOk := before.shape.immEnvRepOk
    joinsOk := fun je hje => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact ⟨fs, href, hpsOk, hbodyOk, hflows.1, harrC.1, hnswB, henvFs⟩
      · exact before.shape.joinsOk je hmem
    joinsImmRepOk := fun je hje x v hx himm => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact before.shape.immEnvRepOk x v hx himm
      · exact before.shape.joinsImmRepOk je hmem x v hx himm }
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, hshape', ?_, before.running, before.fused,
    fun hno => (code_hasToList_jp (before.noToList hno)).2, ?_,
    before.uok, before.uniqSetsOk.2, ?_, before.uniqDecsOk.jpCont, ?_, before.projNotIn,
    before.slotsNonArr⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro hno je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact (code_hasToList_jp (before.noToList hno)).1
    · exact before.joinsNoToList hno je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqSetsOk.1
    · exact before.joinsUniqOk je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqDecsOk.jpBody
    · exact before.joinsDecsOk je hmem

/-- Returned physical state for the certified RC array route.
Defaulted trailing parameters `retW := none`, `originMem := none`, `retShape := none` preserve
exact definitional compatibility with `UnifiedSound.lean`'s `arrReturned_observe` / `arrReturned_view`. -/
structure ArrReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap nc) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (retW : Option Src.Width := none)
    (originMem : Option X86.Memory := none)
    (retShape : Option (Fir.Shape.ShapeCert × Shape.Shape) := none)
    (strictCtor0 : Bool := true) (retDun : Bool := false) where
  heap : Own.Heap nc
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : ArrHeapState P pairs heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  represented : RawW.SlotValW addresses retW value word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrTablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  privPreserved : Own.Plain.PrivPreserved origin heap priv
  retNoPriv : ∀ k, priv k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value strictCtor0
  dunRet : retDun = true → Own.Plain.DeepUniqVal ctors heap external [value] value strictCtor0
  liveBack : LiveBack origin heap
  arrKinds : match originMem with
    | none => True
    | some mem₀ => ArrKindsPreserved origin heap originAddresses addresses mem₀ memory
  retValOk : match retShape with
    | none => True
    | some (cert, σ) => Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical
  retRepOk : match retShape with
    | none => True
    | some (cert, σ) => RawW.ValRepOk cert (arrRepModel heap addresses memory) σ value

def ArrReturned.preheap {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (after : ArrReturned P pairs lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  privPreserved := hpriv.trans after.privPreserved
  retNoPriv := after.retNoPriv
  uniqRet := after.uniqRet
  dunRet := after.dunRet
  liveBack := hlb.trans after.liveBack
  arrKinds := by
    cases originMem₀ with
    | none => trivial
    | some m₀ =>
      obtain ⟨m₁, hm₁, hak01⟩ := hak
      subst hm₁
      exact arrKindsPreserved_trans hak01 after.arrKinds hlb after.liveBack
  retValOk := after.retValOk
  retRepOk := after.retRepOk }

def ArrReturned.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    {retW : Option Src.Width} {originMem originMem' : Option X86.Memory}
    {retShape retShape' : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 strictCtor0' : Bool} {retDun retDun' : Bool}
    (after : ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv retW originMem retShape strictCtor0 retDun)
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hpriv : ∀ l, priv' l → priv l)
    (hom : originMem' = none ∨ originMem' = originMem)
    (hrs : retShape' = none ∨ retShape' = retShape) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' priv' retW originMem' retShape' strictCtor0' retDun' := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible, preserved := after.preserved, reachable := after.reachable
  history := after.history
  privPreserved := after.privPreserved.mono hpriv
  retNoPriv := fun k hk => after.retNoPriv k (hpriv k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hret hr; subst hc; subst hs; exact after.uniqRet hr1
  dunRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretD hr; subst hc; subst hs; exact after.dunRet hr1
  liveBack := after.liveBack
  arrKinds := by
    rcases hom with rfl | rfl
    · trivial
    · exact after.arrKinds
  retValOk := by
    rcases hrs with rfl | rfl
    · trivial
    · exact after.retValOk
  retRepOk := by
    rcases hrs with rfl | rfl
    · trivial
    · exact after.retRepOk }

/-- Result relation for the physical whole-code induction on the certified RC array route. -/
def ArrResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap nc) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (retW : Option Src.Width := none)
    (originMem : Option X86.Memory := none)
    (retShape : Option (Fir.Shape.ShapeCert × Shape.Shape) := none)
    (strictCtor0 : Bool := true) (retDun : Bool := false) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : ArrReturned P pairs lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq priv retW originMem retShape strictCtor0 retDun,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          { mem := after.memory, ctx := context, stack := after.frame :: callers }) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .timeout => Sem.Forward.TimeoutOrFail (Lir.semStep lp) initial clock
  | .resource _ => Sem.Fails (Lir.semStep lp) initial
  | .stuck => True

theorem ArrResultAt.of_fails {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (failed : Sem.Fails (Lir.semStep lp) initial) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq priv retW originMem retShape strictCtor0 retDun := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem ArrResultAt.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    {retW : Option Src.Width} {originMem originMem' : Option X86.Memory}
    {retShape retShape' : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 strictCtor0' : Bool} {retDun retDun' : Bool}
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hpriv : ∀ l, priv' l → priv l)
    (execution : ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors retUniq priv retW originMem retShape strictCtor0 retDun)
    (hom : originMem' = none ∨ originMem' = originMem)
    (hrs : retShape' = none ∨ retShape' = retShape) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' priv' retW originMem' retShape' strictCtor0' retDun' := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hret hretD hpriv hom hrs, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem ArrResultAt.prefix {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock₀ clock₁ cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hpriv history hlb hak, cost + more, trace.trans rest⟩
    · exact .inr (fails_prefix trace failed)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (fails_prefix trace failed)
  | timeout =>
    exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
  | resource _ => exact fails_prefix trace execution
  | stuck => trivial

theorem ArrResultAt.charge {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame}
    {body : Nat → Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁)
    (next : ∀ smaller, clock = smaller + 1 →
      ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (match clock with | 0 => .timeout | smaller + 1 => body smaller)
      ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := by
  cases clock with
  | zero => exact Sem.Forward.TimeoutOrFail.star trace fun h => by omega
  | succ smaller =>
    exact ArrResultAt.prefix trace reachable hpriv history hlb hak (by omega) (next smaller rfl)

/-- The source functions of the consumed program `pairs` lowered to `functions` in mode `natCells`,
as `ArrayInline.lowerNative` lowers them: `Rt.LowerRaw.functions` over `arrRawTablesOf` at
`false`; `NatCells.lowerFunctions` with the slow entries `slow` at `true`. -/
def ArrLowersTo (natCells : Bool) (slow : Rt.NatCells.NatSlow) (F : Fir.Program) (P : Program)
    (config : Rt.Config) (pairs : List (Nat × Cfg.Fun)) (functions : List Lir.Func) : Prop :=
  match natCells with
  | false => Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok functions
  | true => Cfg.Rc.NatCells.lowerFunctions F (layoutOf P) (arrLayoutOf F)
      (Cfg.Rc.WordDefs.checkedWordDefs P.base (layoutOf P) (arrLayoutOf F)) (consumed P pairs) slow
      P.base.size = .ok functions

/-- Static admission contract for the certified RC array route (all 12/12 `Src.ArrOp`s,
static `ElemKind` specialization, and width-indexed raw scalars) in mode `natCells` (slow
entries `slow`). At the default, `false`, the gate, the consumption and the lowering are those
of `ArrayPublic.lower` (`ArrCodeAdmission.of_public`). -/
structure ArrCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {}) (natCells : Bool := false)
    (slow : Rt.NatCells.NatSlow := {}) : Prop where
  scopedProgram : checkScopedProgramN natCells F bodies P borrows uniqs = true
  noArrCtor : !P.base.ctors.any (·.key == .arr) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  listLayoutOk : ll.ok = true
  listMatch : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
    ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true
  arrLayoutOk : Raw.arrLayoutOk F (arrLayoutOf F) = true
  consuming : ArrayNative.consumeAll P
    (if natCells then
      Cfg.Rc.NatCells.cellsLayout
        (Cfg.Rc.WordDefs.checkedWordDefs P.base (layoutOf P) (arrLayoutOf F)) (arrLayoutOf F)
    else arrLayoutOf F)
    (arrUniqSetsOf F bodies borrows uniqs natCells) true natCells = .ok pairs
  lowering : ArrLowersTo natCells slow F P config pairs functions
  switches : Rt.checkSwitches P.base = .ok ()

theorem ArrCodeAdmission.arrLayoutParts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (adm : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) :
    ArrLayoutOkParts F (arrLayoutOf F) :=
  arrLayoutOk_parts adm.arrLayoutOk

theorem ArrCodeAdmission.of_public {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ main pairs functions,
      ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, hsc, hna, hnz, hns, hll, hlm, hsw, hmain, _, hal, hca, hfn, _⟩ :=
    arrayInline_lowerNative_parts native
  exact ⟨main, pairs, functions, ⟨hsc, hna, hnz, hns, hll, hlm, hal, hca, hfn, hsw⟩, hmain⟩

/-- Inductive simulation hypothesis at a source clock on the certified RC array route. -/
def ArrPhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {})
    (natCells : Bool := false) (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap natCells) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses memory external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
      (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-- Single-code slice of `ArrPhysicalAtClock`. -/
def ArrPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {})
    (natCells : Bool := false) (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (H : Own.Heap natCells) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses memory external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
      (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

end IxCC.Cfg.Rc.Proof.Array
