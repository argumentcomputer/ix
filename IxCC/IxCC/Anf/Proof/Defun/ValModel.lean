import IxCC.Anf.Proof.Defun.Rel
import IxCC.Sem.ValModel

/-! # The closure-conversion relation respects Anf's value model

`Defun.Proof.DV` relates a source closure to the target's closure constructor, which is not the
`Rel.Base` shape (a closure relates to a constructor value), so it gets its own proof that it is
a `Sem.ModelRel` of `Anf.model` with itself: literals relate to themselves, and a constructor value
(an array among them, decision D1) relates only to a constructor value with the same key and
related fields. So closure conversion gets every array primitive from `Src.ArrOp.parametric`, and
an array of closures is related to the array of their closure constructors element by element. -/

set_option autoImplicit false

namespace IxCC.Anf.Defun.Proof

open IxCC.Sem (Forall2 ModelRel)

variable {X : Setting}

theorem DVs.toForall2 : ∀ {vs ws : List Val}, DVs X vs ws → Forall2 (DV X) vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (DVs.toForall2 hs)

theorem DVs.ofForall2 : ∀ {vs ws : List Val}, Forall2 (DV X) vs ws → DVs X vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (DVs.ofForall2 hs)

private theorem dv_ofList (nilK consK : Key.CtorKey) :
    ∀ {xs ys : List Val}, Forall2 (DV X) xs ys →
      DV X (Val.ofList nilK consK xs) (Val.ofList nilK consK ys)
  | [], [], .nil => .con .nil
  | _ :: _, _ :: _, .cons h hs => .con (.cons h (.cons (dv_ofList nilK consK hs) .nil))

private theorem dv_asList (nilK consK : Key.CtorKey) :
    ∀ {v w : Val} {xs : List Val}, DV X v w →
      Val.asList nilK consK v = some xs →
      ∃ ys, Val.asList nilK consK w = some ys ∧ Forall2 (DV X) xs ys
  | .con k [], w, xs, h, hv => by
    cases h with
    | con hvs =>
      cases hvs
      simp only [Val.asList] at hv
      split at hv
      · next heq => cases hv; exact ⟨[], by simp [Val.asList, heq], .nil⟩
      · cases hv
  | .con k [hd, tl], w, xs, h, hv => by
    cases h with
    | con hvs =>
      cases hvs with
      | cons hhd htl =>
        cases htl with
        | cons htl' hnil =>
          cases hnil
          simp only [Val.asList] at hv
          split at hv
          · next heq =>
            obtain ⟨xs', hxs', rfl⟩ := Option.map_eq_some_iff.mp hv
            obtain ⟨ys', hys', hrel'⟩ := dv_asList nilK consK htl' hxs'
            exact ⟨_ :: ys', by simp [Val.asList, heq, hys'], .cons hhd hrel'⟩
          · cases hv
  | .con _ [_], _, _, _, hv => by simp [Val.asList] at hv
  | .con _ (_ :: _ :: _ :: _), _, _, _, hv => by simp [Val.asList] at hv
  | .lit _, _, _, _, hv => by simp [Val.asList] at hv
  | .box, _, _, _, hv => by simp [Val.asList] at hv
  | .clos .., _, _, _, hv => by simp [Val.asList] at hv

/-- **Closure conversion's value relation respects Anf's value model.** -/
theorem dv_modelRel (K : Lam.Known) : ModelRel (modelOf K) (modelOf K) (DV X) where
  nat _ := .lit
  asNat {v w n} h hv := by
    cases h with
    | lit => exact hv
    | box => simp [modelOf, Val.asNat] at hv
    | con _ => simp [modelOf, Val.asNat] at hv
    | lam => simp [modelOf, Val.asNat] at hv
    | glob => simp [modelOf, Val.asNat] at hv
  arr h := .con (DVs.ofForall2 h)
  asArr {v w xs} h hv := by
    cases h with
    | @con c vs ws hvs =>
      cases c with
      | arr =>
        simp only [modelOf, Val.asArr, Option.some.injEq] at hv
        subst hv
        exact ⟨ws, rfl, DVs.toForall2 hvs⟩
      | src _ => simp [modelOf, Val.asArr] at hv
      | clo _ _ => simp [modelOf, Val.asArr] at hv
    | lit => simp [modelOf, Val.asArr] at hv
    | box => simp [modelOf, Val.asArr] at hv
    | lam => simp [modelOf, Val.asArr] at hv
    | glob => simp [modelOf, Val.asArr] at hv
  list h := by
    simp only [modelOf]
    cases K.listNil <;> cases K.listCons
    · exact .box
    · exact .box
    · exact .box
    · exact dv_ofList _ _ h
  asList {v w xs} h hv := by
    simp only [modelOf] at hv ⊢
    cases hn : K.listNil <;> cases hc : K.listCons
    · simp [hn] at hv
    · simp [hn] at hv
    · simp [hn, hc] at hv
    · simp only [hn, hc] at hv ⊢
      exact dv_asList _ _ h hv

end IxCC.Anf.Defun.Proof
