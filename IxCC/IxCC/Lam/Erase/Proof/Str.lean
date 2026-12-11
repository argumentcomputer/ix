import IxCC.Lam.Erase.Proof.Word
import IxCC.Lam.Erase.Proof.Array

/-! # Erasure's string literals (E9)

Where E9 reads a string literal as its constructor form `String.ofByteArray (ByteArray.mk
(Array.mk [b₀, …]))` (`Src.Program.strExpand?`), the literal erases to the native array of its
UTF-8 bytes (`Input.strImage`, `VR.strE9`). `vr_strExpand`: the constructor form is related to
that array, so a projection or a recursor's major, which read the literal through its
constructor form (`Src.Program.ctorForm`), read a related constructor value (`vr_ctorForm`). -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId Levels)

section

variable {I : Input} {G : Key.GKey → GlobalId → Prop}

/-- The `UInt8` towers of bytes are related to their numbers. -/
theorem vr_byteTowers {p : Src.Program} (hk : p.known = I.known) (hu : WordUnboxAt I .w8) :
    ∀ {bs : List UInt8} {xs : List Src.Value},
      bs.mapM (fun b => p.mkWord? .w8 b.toNat) = some xs →
      Forall2 (VR I G) xs (bs.map fun b => .lit (.nat b.toNat))
  | [], xs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | b :: bs, xs, h => by
    rw [List.mapM_cons] at h
    cases hb : p.mkWord? .w8 b.toNat with
    | none => simp [hb] at h
    | some x =>
      cases hbs : bs.mapM (fun b => p.mkWord? .w8 b.toNat) with
      | none => simp [hb, hbs] at h
      | some xs' =>
        simp only [hb, hbs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact .cons (vr_mkWord hk hu hb) (vr_byteTowers hk hu hbs)

/-- **A string literal's constructor form is related to the native array of its bytes**, where
erasure's check `Input.strArrB` holds. -/
theorem vr_strExpand {p : Src.Program} (hk : p.known = I.known) {s : String} {e : Src.Value}
    (h : p.strExpand? s = some e) (hs : I.strArrB = true) :
    VR I G e (.con .arr (s.toUTF8.toList.map fun b => .lit (.nat b.toNat))) := by
  simp only [Input.strArrB, Bool.and_eq_true, Option.any_eq_true] at hs
  obtain ⟨⟨⟨⟨ha, hpB⟩, hwB⟩, ⟨cs, hcs, husB⟩⟩, ⟨cb, hcb, hubB⟩⟩ := hs
  have hp := arrayPinsOk_of_B hpB
  have hw := wordUnboxAt_of_B hwB
  have hus := unboxesAt0_of_B husB
  have hub := unboxesAt0_of_B hubB
  unfold Src.Program.strExpand? at h
  split at h
  · next cs' b hcs' hb =>
    cases h
    rw [hk, hcs] at hcs'
    cases hcs'
    refine VR.unbox0 hus rfl (by simp [Src.Value.isIrr]) ?_
    unfold Src.Program.strBytes? at hb
    split at hb
    · next cb' u8 bytes hcb' _ hbytes =>
      rw [hk, hcb] at hcb'
      cases hcb'
      cases harr : p.mkArray? (.val (.irr (some (.const u8 [])) [] [])) bytes with
      | none => rw [harr] at hb; cases hb
      | some arr =>
        rw [harr] at hb
        cases hb
        exact VR.unbox0 hub rfl (by simp) (vr_mkArray hk ha hp (vr_byteTowers hk hw hbytes) harr)
    · cases hb
  · cases h

end

namespace Setting

variable (S : Setting)

theorem strExpand_input (t : String) : S.I.pinProg.strExpand? t = S.p.strExpand? t :=
  congrFun (Src.Program.strExpand?_congr (p := S.I.pinProg) (q := S.p) rfl) t

/-- A related value's constructor form, as projections and recursors read it, is related to the
same Lam value. -/
theorem vr_ctorForm {v : Src.Value} {v' : Val} (hv : VR S.I S.G v v') :
    VR S.I S.G (S.p.ctorForm v) v' := by
  cases v with
  | str t =>
    cases hv with
    | str h =>
      simp only [Src.Program.ctorForm]
      rw [← S.strExpand_input, h, Option.getD_none]
      exact .str h
    | strE9 h hs =>
      simp only [Src.Program.ctorForm]
      rw [← S.strExpand_input, h, Option.getD_some]
      exact vr_strExpand rfl h hs
  | _ => exact hv

end Setting

end IxCC.Lam.Erase.Proof
