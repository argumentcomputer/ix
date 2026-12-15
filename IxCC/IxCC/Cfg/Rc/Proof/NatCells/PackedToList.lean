import IxCC.Cfg.Rc.Proof.NatCtorFree
import IxCC.Cfg.Rc.Proof.ProgramSound
import IxCC.Cfg.Rc.Proof.Maps
import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Cfg.Rc.NatCells

/-! # The packed-`toList` check as a proposition

`ArrayNative.packedToListRefusal` read positively. On the source, every `toList` binding of every
function passes `ArrayNative.toListOk` (`packedToListRefusal_sound`). On the gated Cfg program,
every `toList` instruction whose operand is a `.packed .w64` array has a certified element shape
below `2^63` (`packedToList_cfg`), so the packed procedure's tagging `2w + 1` of each element is
exact. The cells layout keeps the certificate, so the consumed program reads the same kinds
(`argArrKind_cellsLayout`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.PackedToList

open IxCC.Own.Plain

/-! ## On the source -/

/-- Every `toList` binding of a body of `f` passes `toListOk` on its operand, in every join point,
arm and default. -/
inductive PackedToListsOk (L : Raw.ArrLayout) (f : Fir.FunId) : Fir.Code → Prop
  | bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code} :
      (∀ a as, rhs = .prim (.arr .toList) (a :: as) → ArrayNative.toListOk L f a = true) →
      PackedToListsOk L f k → PackedToListsOk L f (.bind x rhs k)
  | jp {j : Fir.JoinId} {ps : List Fir.Var} {r : Bool} {b k : Fir.Code} :
      PackedToListsOk L f b → PackedToListsOk L f k → PackedToListsOk L f (.jp j ps r b k)
  | case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code} :
      (∀ a ∈ alts, PackedToListsOk L f a.body) → (∀ c, d = some c → PackedToListsOk L f c) →
      PackedToListsOk L f (.case x alts d)
  | jmp {j : Fir.JoinId} {as : List Fir.Arg} : PackedToListsOk L f (.jmp j as)
  | ret {a : Fir.Arg} : PackedToListsOk L f (.ret a)
  | tcall {g : Fir.FunId} {as : List Fir.Arg} : PackedToListsOk L f (.tcall g as)
  | trap : PackedToListsOk L f .trap

section
variable {L : Raw.ArrLayout} {f : Fir.FunId}

private theorem orElse_none {α : Type} {a : Option α} {b : Unit → Option α}
    (h : a.orElse b = none) : a = none ∧ b () = none := by
  cases a <;> simp_all [Option.orElse]

mutual
/-- **The per-body check is sound**: no refused binding means `PackedToListsOk`. -/
theorem packedToListRefusedCode_sound :
    ∀ c : Fir.Code, ArrayNative.packedToListRefusedCode L f c = none → PackedToListsOk L f c
  | .bind x rhs k, h => by
    simp only [ArrayNative.packedToListRefusedCode] at h
    split at h
    · next hok =>
      refine .bind (fun a as e => ?_) (packedToListRefusedCode_sound k h)
      subst e
      simpa only [ArrayNative.toListRhsOk] using hok
    · cases h
  | .jp j ps r b k, h => by
    simp only [ArrayNative.packedToListRefusedCode] at h
    obtain ⟨hb, hk⟩ := orElse_none h
    exact .jp (packedToListRefusedCode_sound b hb) (packedToListRefusedCode_sound k hk)
  | .case x alts d, h => by
    simp only [ArrayNative.packedToListRefusedCode] at h
    obtain ⟨ha, hd⟩ := orElse_none h
    exact .case (packedToListRefusedAlts_sound alts ha) (packedToListRefusedOpt_sound d hd)
  | .jmp .., _ => .jmp
  | .ret _, _ => .ret
  | .tcall .., _ => .tcall
  | .trap, _ => .trap
theorem packedToListRefusedAlts_sound :
    ∀ alts : List Fir.Alt, ArrayNative.packedToListRefusedAlts L f alts = none →
      ∀ a ∈ alts, PackedToListsOk L f a.body
  | [], _ => by simp
  | .mk key b :: rest, h => by
    simp only [ArrayNative.packedToListRefusedAlts] at h
    obtain ⟨hb, hr⟩ := orElse_none h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact packedToListRefusedCode_sound b hb
    · exact packedToListRefusedAlts_sound rest hr a ha
theorem packedToListRefusedOpt_sound :
    ∀ d : Option Fir.Code, ArrayNative.packedToListRefusedOpt L f d = none →
      ∀ c, d = some c → PackedToListsOk L f c
  | none, _ => by simp
  | some c, h => by
    simp only [ArrayNative.packedToListRefusedOpt] at h
    intro c' e
    cases e
    exact packedToListRefusedCode_sound c h
end

end

/-- **The packed-`toList` check is sound**: every function of `F` has `PackedToListsOk` bodies. -/
theorem packedToListRefusal_sound {F : Fir.Program} {L : Raw.ArrLayout}
    (h : ArrayNative.packedToListRefusal F L = none) :
    ∀ f fd, F.fun? f = some fd → PackedToListsOk L f fd.body := by
  intro f fd hf
  have hmem : (f, fd) ∈ F.funs.toList := Src.NatMap.mem_toList hf
  simp only [ArrayNative.packedToListRefusal, List.findSome?_eq_none_iff] at h
  have := h (f, fd) hmem
  simp only [Option.map_eq_none_iff] at this
  exact packedToListRefusedCode_sound fd.body this

/-- `toListOk` read positively: a `.packed .w64` operand has a certified element shape below
`2^63`. -/
theorem toListOk_packed {L : Raw.ArrLayout} {f : Fir.FunId} {a : Fir.Arg}
    (h : ArrayNative.toListOk L f a = true) (hk : L.argArrKind f a = .packed .w64) :
    ∃ e n, Fir.Shape.argShape (L.cert.fn f) a = .arr e n ∧ e.le (.natLt (2 ^ 63)) = true := by
  simp only [ArrayNative.toListOk, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · exact absurd hk h
  · split at h
    · next e n he => exact ⟨e, n, he, h⟩
    · cases h

/-- The cells layout keeps the certificate, so it gives every operand the kind `L` gives it. -/
theorem argArrKind_cellsLayout (W : WordDefs.WordDefs) (L : Raw.ArrLayout) (f : Fir.FunId)
    (a : Fir.Arg) : (cellsLayout W L).argArrKind f a = L.argArrKind f a := rfl

/-! ## On the gated Cfg program -/

/-- A `toList` instruction of `f` whose operand `L` makes a `.packed .w64` array has a certified
element shape below `2^63`. -/
def ToListInstr (L : Raw.ArrLayout) (f : Fir.FunId) (i : Instr) : Prop :=
  ∀ x a as, i = .bind x (.fir (.prim (.arr .toList) (a :: as))) →
    L.argArrKind f a = .packed .w64 →
      ∃ e n, Fir.Shape.argShape (L.cert.fn f) a = .arr e n ∧ e.le (.natLt (2 ^ 63)) = true

section skeleton
variable {L : Raw.ArrLayout} {f : Fir.FunId} {limit : Nat} {ctors : List Lam.CtorInfo}

theorem markerInstr_toList {x : Nat} (a : Own.Plain.Action) :
    ToListInstr L f (.bind x (markerRhs limit a)) := by
  intro _ _ _ e
  cases a <;> simp [markerRhs] at e

theorem callInstr_toList {x g : Nat} {args : List Fir.Arg} :
    ToListInstr L f (.bind x (.fir (.call g args))) := by
  intro _ _ _ e
  simp at e

theorem immInstr_toList {x : Nat} {r : Fir.Rhs}
    (h : ∀ a as, r = .prim (.arr .toList) (a :: as) → ArrayNative.toListOk L f a = true) :
    ToListInstr L f (.bind x (Own.immRhs r)) := by
  intro x' a as e
  simp only [Instr.bind.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hr : r = .prim (.arr .toList) (a :: as) := by
    cases r <;> first
      | (simp [Own.immRhs] at e; done)
      | (simp only [Own.immRhs, Own.Rhs.fir.injEq] at e; exact e)
  exact toListOk_packed (h a as hr)

mutual
theorem skeleton_toList : ∀ (first : Nat) (c : Own.Plain.Code) (sb : Nat),
    PackedToListsOk L f (Own.Plain.eraseCode c) →
    BindsOk (ToListInstr L f) (skeleton limit first c ctors sb)
  | first, .act a k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_toList a, skeleton_toList _ k sb h⟩
  | first, .bind x r k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind hs hk =>
      simp only [skeleton, BindsOk]
      exact ⟨immInstr_toList hs, skeleton_toList _ k sb hk⟩
  | first, .reset s x ctor fields uniq k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨callInstr_toList, skeleton_toList _ k sb h⟩
  | first, .reuse x s ctor args uniq k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind _ hk =>
      simp only [skeleton, BindsOk]
      exact ⟨callInstr_toList, skeleton_toList _ k sb hk⟩
  | first, .dropSlot s k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_toList _, skeleton_toList _ k sb h⟩
  | first, .ensureUnique dst src k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind _ hk =>
      simp only [skeleton, BindsOk]
      exact ⟨callInstr_toList, skeleton_toList _ k sb hk⟩
  | first, .jp j ps captured rec b k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | jp hb hk =>
      simp only [skeleton, BindsOk]
      exact ⟨skeleton_toList _ b sb hb, skeleton_toList _ k sb hk⟩
  | first, .case x alts d, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | case ha hd =>
      simp only [skeleton, BindsOk]
      exact ⟨skeletonAlts_toList _ alts sb ha, skeletonOpt_toList _ d sb hd⟩
  | _, .jmp _ _, _, _ => by simp only [skeleton, BindsOk]
  | _, .ret _, _, _ => by simp only [skeleton, BindsOk]
  | _, .tcall _ _, _, _ => by simp only [skeleton, BindsOk]
  | _, .trap, _, _ => by simp only [skeleton, BindsOk]

theorem skeletonAlts_toList : ∀ (first : Nat) (alts : List Own.Plain.Alt) (sb : Nat),
    (∀ a ∈ Own.Plain.eraseAlts alts, PackedToListsOk L f a.body) →
    AltsOk (ToListInstr L f) (skeletonAlts limit first alts ctors sb)
  | _, [], _, _ => by simp only [skeletonAlts, AltsOk]
  | first, .mk key b :: rest, sb, h => by
    simp only [Own.Plain.eraseAlts] at h
    simp only [skeletonAlts, AltsOk]
    exact ⟨skeleton_toList _ b sb (h _ List.mem_cons_self),
      skeletonAlts_toList _ rest sb fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem skeletonOpt_toList : ∀ (first : Nat) (d : Option Own.Plain.Code) (sb : Nat),
    (∀ c, Own.Plain.eraseOpt d = some c → PackedToListsOk L f c) →
    OptOk (ToListInstr L f) (skeletonOpt limit first d ctors sb)
  | _, none, _, _ => by simp only [skeletonOpt, OptOk]
  | first, some c, sb, h => by
    simp only [skeletonOpt, OptOk]
    exact skeleton_toList _ c sb (h _ rfl)
end

end skeleton

/-- **The packed-`toList` check reaches the gated Cfg program**: under the big-`Nat` scoped gate,
no `ArrayNative.packedToListRefusal` on the source means every `toList` instruction of every
function of `P` whose operand is a `.packed .w64` array under `L` has a certified element shape
below `2^63`. The gate's ownership check erases each Own body to its source body (`eraseCode`),
and `generate` lowers that Own body's skeleton, whose `toList` bindings are the source's. -/
theorem packedToList_cfg {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {L : Raw.ArrLayout}
    (h : checkScopedProgramN true F bodies P borrows uniqs = true)
    (hs : ArrayNative.packedToListRefusal F L = none) :
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body, ToListInstr L f i := by
  have hgen := checkScopedProgramN_generate h
  have hbodies :=
    (checkOwnedJ_parts (checkProgramN_parts (checkScopedProgramN_parts h).1).1).2.2.1
  intro f cfd hf b hb i hi
  have hlt : f < F.size := by
    rcases Nat.lt_or_ge f F.size with hlt | hge
    · exact hlt
    · rw [(generate_reserved_absent hgen hge).1] at hf; cases hf
  obtain ⟨fd', _, hf', _, source, body, hsrc, hbody, rfl, _, _⟩ := generate_entry hgen hlt
  rw [hf] at hf'
  cases hf'
  obtain ⟨body', hb', herase, _⟩ := hbodies f source hlt hsrc
  rw [hbody] at hb'
  cases hb'
  have hps := packedToListRefusal_sound hs f source hsrc
  rw [← herase] at hps
  exact function_ok f _ (skeleton_toList _ body _ hps) b hb i hi

end IxCC.Cfg.Rc.NatCells.PackedToList
