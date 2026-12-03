import IxCC.Anf.Proof.Convert.Rel
import IxCC.Sem.ValModel

/-! # Lam-to-Anf conversion's value relation relates the two value models

`Convert.Proof.VR` relates Lam's plain values to Anf's: literals and □ to themselves, constructor
values pointwise under the same key, and a Lam closure to the Anf closure built for it. It is a
`Sem.ModelRel` from `Lam.model` to `Anf.model` (decision D1: an array is a constructor value under
the reserved key `Key.CtorKey.arr` at both levels), so the conversion gets every array primitive
from `Src.ArrOp.parametric`. -/

set_option autoImplicit false

namespace IxCC.Anf.Convert.Proof

open IxCC.Sem (Forall2 ModelRel)

variable {A : Arities} {G : Src.NatMap Lam.ModesOk.GInfo}

theorem VRs.toForall2 : ∀ {vs : List Lam.Val} {ws : List Val}, VRs A G vs ws → Forall2 (VR A G) vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (VRs.toForall2 hs)

theorem VRs.ofForall2 : ∀ {vs : List Lam.Val} {ws : List Val}, Forall2 (VR A G) vs ws → VRs A G vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (VRs.ofForall2 hs)

/-- A Lam value related to an Anf closure conversion is a Lam closure. -/
theorem CloR.lam_clos {tk : List Lam.Kind} {j : Nat} {v : Lam.Val} {w : Val}
    (h : CloR A G tk j v w) : ∃ ρ b, v = .clos ρ b := by
  cases h with
  | mk _ _ _ _ _ _ _ _ hv _ => exact ⟨_, _, hv⟩

private theorem vr_ofList (nilK consK : Key.CtorKey) :
    ∀ {xs : List Lam.Val} {ys : List Val}, Forall2 (VR A G) xs ys →
      VR A G (Lam.Val.ofList nilK consK xs) (Val.ofList nilK consK ys)
  | [], [], .nil => .con .nil
  | _ :: _, _ :: _, .cons h hs => .con (.cons h (.cons (vr_ofList nilK consK hs) .nil))

private theorem vr_asList (nilK consK : Key.CtorKey) :
    ∀ {v : Lam.Val} {w : Val} {xs : List Lam.Val}, VR A G v w →
      Lam.Val.asList nilK consK v = some xs →
      ∃ ys, Val.asList nilK consK w = some ys ∧ Forall2 (VR A G) xs ys
  | .con k [], w, xs, h, hv => by
    cases h with
    | con hfs =>
      cases hfs
      simp only [Lam.Val.asList] at hv
      split at hv
      · next heq => cases hv; exact ⟨[], by simp [Val.asList, heq], .nil⟩
      · cases hv
    | clo hc _ =>
      obtain ⟨_, _, hq⟩ := CloR.lam_clos hc
      cases hq
  | .con k [hd, tl], w, xs, h, hv => by
    cases h with
    | con hfs =>
      cases hfs with
      | cons hhd htl =>
        cases htl with
        | cons htl' hnil =>
          cases hnil
          simp only [Lam.Val.asList] at hv
          split at hv
          · next heq =>
            obtain ⟨xs', hxs', rfl⟩ := Option.map_eq_some_iff.mp hv
            obtain ⟨ys', hys', hrel'⟩ := vr_asList nilK consK htl' hxs'
            exact ⟨_ :: ys', by simp [Val.asList, heq, hys'], .cons hhd hrel'⟩
          · cases hv
    | clo hc _ =>
      obtain ⟨_, _, hq⟩ := CloR.lam_clos hc
      cases hq
  | .con _ [_], _, _, _, hv => by simp [Lam.Val.asList] at hv
  | .con _ (_ :: _ :: _ :: _), _, _, _, hv => by simp [Lam.Val.asList] at hv
  | .lit _, _, _, _, hv => by simp [Lam.Val.asList] at hv
  | .box, _, _, _, hv => by simp [Lam.Val.asList] at hv
  | .clos _ _, _, _, _, hv => by simp [Lam.Val.asList] at hv

/-- **Lam-to-Anf conversion's value relation relates Lam's value model to Anf's.** -/
theorem vr_modelRel (K : Lam.Known) : ModelRel (Lam.modelOf K) (modelOf K) (VR A G) where
  nat _ := .lit
  asNat {v w n} h hv := by
    cases h with
    | @lit l => cases l <;> simp_all [Lam.modelOf, modelOf, Lam.Val.asNat, Val.asNat]
    | box => simp [Lam.modelOf, Lam.Val.asNat] at hv
    | con _ => simp [Lam.modelOf, Lam.Val.asNat] at hv
    | clo hc _ =>
      obtain ⟨ρ, b, rfl⟩ := CloR.lam_clos hc
      simp [Lam.modelOf, Lam.Val.asNat] at hv
  arr h := .con (VRs.ofForall2 h)
  asArr {v w xs} h hv := by
    cases h with
    | @con c fs ws hfs =>
      cases c with
      | arr =>
        simp only [Lam.modelOf, Lam.Val.asArr, Option.some.injEq] at hv
        subst hv
        exact ⟨ws, rfl, VRs.toForall2 hfs⟩
      | src _ => simp [Lam.modelOf, Lam.Val.asArr] at hv
      | clo _ _ => simp [Lam.modelOf, Lam.Val.asArr] at hv
    | lit => simp [Lam.modelOf, Lam.Val.asArr] at hv
    | box => simp [Lam.modelOf, Lam.Val.asArr] at hv
    | clo hc _ =>
      obtain ⟨ρ, b, rfl⟩ := CloR.lam_clos hc
      simp [Lam.modelOf, Lam.Val.asArr] at hv
  list h := by
    simp only [Lam.modelOf, modelOf]
    cases K.listNil <;> cases K.listCons
    · exact .box
    · exact .box
    · exact .box
    · exact vr_ofList _ _ h
  asList {v w xs} h hv := by
    simp only [Lam.modelOf, modelOf] at hv ⊢
    cases hn : K.listNil <;> cases hc : K.listCons
    · simp [hn] at hv
    · simp [hn] at hv
    · simp [hn, hc] at hv
    · simp only [hn, hc] at hv ⊢
      exact vr_asList _ _ h hv

end IxCC.Anf.Convert.Proof
