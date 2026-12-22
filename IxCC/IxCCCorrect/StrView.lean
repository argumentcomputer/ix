import IxCC.Ground.StrRead
import IxCCCorrect.ExtRead

/-!
# The observation of a `String` result (`IxCCCorrect.StrView`)

A `String` value SrcEval returns is `String.ofByteArray b …` or a string literal read as that
constructor form (`Src.Program.ctorForm`). Where the string pins are erasure's
(`SrcShape.strPinsOk`), both erase to the erasure of the byte field `b`: the constructor unboxes
at field 0, and a literal erases to the native array of its UTF-8 bytes, which is the erasure of
its constructor form's byte field (`eraseVal_strField`). So the object's observation of a
`String` result is its byte field's, and `kreadExt` reads it back at `ByteArray` as the byte
field's kernel term (`kreadStr_of_view`).

* `eraseVal_of_vr`: on a related value whose image has an observation, erasure is total and
  gives that image (the converse of `Lam.Erase.Proof.vr_eraseVal`).
* `eraseVal_strCtorForm`: a `String` value erases as its byte field.
-/

set_option autoImplicit false

namespace IxCC.Correct
namespace StrView

open IxCC.Lam.Erase (Input eraseVal eraseKept eraseNth eraseVal_eq_lit eraseVal_eq_str eraseKept_eq_nil
  eraseKept_eq_cons eraseNth_eq_zero)
open IxCC.Lam.Erase.Proof
open IxCC.Src (Value CId Program Levels)
open IxCC.Grounding
open IxCC.Lam (GlobalId)

section Total

variable {I : Input} {G : Key.GKey → GlobalId → Prop}

theorem obsList_cons_isSome {v : Lam.Val} {vs : List Lam.Val}
    (h : (obsList (v :: vs)).isSome = true) :
    (obsV v).isSome = true ∧ (obsList vs).isSome = true := by
  cases h1 : obsV v <;> cases h2 : obsList vs <;> simp_all [obsList]

theorem obsList_of_obsV_con {k : Key.CtorKey} {fs : List Lam.Val}
    (h : (obsV (.con k fs)).isSome = true) : (obsList fs).isSome = true := by
  cases k <;> cases h' : obsList fs <;> simp_all [obsV]

theorem obsV_ofList (cn cc : CId) : ∀ {xs : List Lam.Val}, (obsList xs).isSome = true →
    (obsV (Lam.Val.ofList (.src cn) (.src cc) xs)).isSome = true
  | [], _ => by simp [Lam.Val.ofList, obsV, obsList]
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := obsList_cons_isSome h
    have ih := obsV_ofList cn cc h2
    cases e1 : obsV x <;> cases e2 : obsV (Lam.Val.ofList (.src cn) (.src cc) xs) <;>
      simp_all [Lam.Val.ofList, obsV, obsList]

mutual

/-- **Erasure is total on related first-order values**: a Src value related to a Lam value
that has an observation erases to that value. -/
theorem eraseVal_of_vr : ∀ {v : Value} {v' : Lam.Val}, VR I G v v' →
    (obsV v').isSome = true → eraseVal I v = some v'
  | _, _, .lit, _ => by rw [eraseVal_eq_lit]
  | _, _, hv@(.str _), _ => eraseVal_str_of_vr hv
  | _, _, hv@(.strE9 _ _), _ => eraseVal_str_of_vr hv
  | _, _, hv@(.strForm _ _ _ _), _ => eraseVal_str_of_vr hv
  | _, _, .irr, h => by simp [obsV] at h
  | _, _, .quot hd ha, h => by
    rw [eraseVal_con, hd]
    simpa [eraseNth_eq_zero] using eraseVal_of_vr ha h
  | _, _, .unboxed hd _ hu hj ha _, h => by
    rw [eraseVal_con, hd]
    dsimp only
    rw [Input.unbox?_prof, hu]
    dsimp only
    rw [eraseNth_of_getElem? hj]
    exact eraseVal_of_vr ha h
  | _, _, .con (c := c) hd _ hu hna hk, h => by
    rw [eraseVal_con, hd]
    dsimp only
    rw [Input.unbox?_prof, hu]
    dsimp only
    have hf : (I.hasArray && I.known.arrayMk == some c) = false := by
      cases ha : I.hasArray with
      | false => rfl
      | true =>
        cases heq : (I.known.arrayMk == some c) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.1 heq) (hna ha)
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eraseKept_of_keptR hk (obsList_of_obsV_con h)]
    rfl
  | _, _, .arr (c := c) (l' := l') ha hp hmk hls _ hl has, h => by
    rw [hp.hMk] at hmk; cases hmk
    obtain ⟨_, _, _, hdMk⟩ := hp.dMk
    rw [eraseVal_con, hdMk]
    dsimp only
    rw [Input.unbox?_prof, hp.noUnboxArr]
    dsimp only
    have hbeq : (I.known.arrayMk == some hp.cMk) = true := by
      rw [hp.hMk]; exact beq_iff_eq.2 rfl
    rw [ha, hbeq, hls]
    simp only [Bool.and_self, ↓reduceIte]
    have hlsEq : (([0] : Levels) == [0]) = true := rfl
    rw [hlsEq]
    simp only [↓reduceIte]
    rw [hp.hNil, hp.hCons]
    dsimp only
    rw [eraseNth_of_getElem? (j := 0) rfl]
    have hl' : (obsV l').isSome = true := by
      rw [← Val.ofList_asList has]
      exact obsV_ofList _ _ (obsList_of_obsV_con h)
    rw [eraseVal_of_vr hl hl']
    simp [has]
  | _, _, .clo .., h => by simp [obsV] at h
  | _, _, .pap .., h => by simp [obsV] at h

theorem eraseKept_of_keptR : ∀ {c : CId} {i : Nat} {fs : List Value} {fs' : List Lam.Val},
    KeptR I G c i fs fs' → (obsList fs').isSome = true →
      ∀ (q : Src.Profile), eraseKept I c q i fs = some fs'
  | _, _, _, _, .nil, _, _ => by rw [eraseKept_eq_nil]
  | c, i, _, _, .kept hk hv hr, h, q => by
    obtain ⟨h1, h2⟩ := obsList_cons_isSome h
    have hk' : I.kept c q i = true := by rw [Input.kept_prof]; exact hk
    rw [eraseKept_eq_cons, eraseKept_of_keptR hr h2 q]
    simp [hk', eraseVal_of_vr hv h1]
  | c, i, _, _, .drop hk _ hr, h, q => by
    have hk' : I.kept c q i = false := by rw [Input.kept_prof]; exact hk
    rw [eraseKept_eq_cons, eraseKept_of_keptR hr h q]
    simp [hk']

end

end Total

/-- The string pins give `String.ofByteArray`'s unboxing at field 0. -/
theorem unboxStr {p : Program} {I : Input} (hpin : SrcShape.strPinsOk p I = true) {ofBA : CId}
    (hofBA : p.known.stringOfByteArray = some ofBA) : UnboxesAt0 I ofBA 2 := by
  obtain ⟨hs, hk, -⟩ := SrcShape.strPinsOk_spec hpin
  simp only [Input.strArrB, Bool.and_eq_true] at hs
  have h2 := hs.1.2
  rw [← hk, hofBA] at h2
  exact unboxesAt0_of_B (by simpa using h2)

/-- **A string literal's byte field erases to the array of its UTF-8 bytes**: the field `b` of
the constructor form E9 reads the literal `t` as erases to what the literal does. -/
theorem eraseVal_strField {p : Program} {I : Input} (hpin : SrcShape.strPinsOk p I = true)
    {t : String} {c : CId} {ls : Levels} {ps : List Src.Slot} {b : Value} {rest : List Value}
    (he : p.strExpand? t = some (.con c ls ps (b :: rest))) :
    eraseVal I b = some (.con .arr (t.toUTF8.toList.map fun x => .lit (.nat x.toNat))) := by
  have hspec := SrcShape.strPinsOk_spec hpin
  obtain ⟨hs, -, hE⟩ := hspec
  have he' : I.pinProg.strExpand? t = some (.con c ls ps (b :: rest)) := by rw [hE]; exact he
  have hc : p.known.stringOfByteArray = some c := by
    unfold Src.Program.strExpand? at he
    split at he
    · next cs' b' hcs _ => cases he; exact hcs
    · cases he
  have hv := vr_strExpand (G := fun _ _ => True) (p := I.pinProg) rfl he' hs
  have hvb := VR.unbox0_inv (unboxStr hpin hc) hv
  refine eraseVal_of_vr hvb ?_
  simp [obsV, SrcShape.obsList_bytes]

/-- **A `String` value erases as its byte field**: where the string pins are erasure's, a value
whose constructor form is `String.ofByteArray b …` (built, or a literal read by E9) erases to
the erasure of `b`. -/
theorem eraseVal_strCtorForm {p : Program} {I : Input} (hpin : SrcShape.strPinsOk p I = true)
    {ofBA : CId} (hofBA : p.known.stringOfByteArray = some ofBA) {sv : Value} {ls : Levels}
    {ps : List Src.Slot} {b : Value} {rest : List Value}
    (hcf : p.ctorForm sv = .con ofBA ls ps (b :: rest)) : eraseVal I sv = eraseVal I b := by
  cases sv with
  | str t =>
    simp only [Src.Program.ctorForm] at hcf
    cases he : p.strExpand? t with
    | none => rw [he] at hcf; cases hcf
    | some e =>
      rw [he, Option.getD_some] at hcf
      subst hcf
      obtain ⟨hs, -, hE⟩ := SrcShape.strPinsOk_spec hpin
      rw [eraseVal_strField hpin he, eraseVal_eq_str, Input.strImage, hE, he]
      simp [hs]
  | con c ls' ps' fs =>
    simp only [Src.Program.ctorForm] at hcf
    cases hcf
    obtain ⟨sf, lv, ind, cidx, np, ty, hd, hu⟩ := unboxStr hpin hofBA
    exact SrcShape.eraseVal_unboxed hd hu rfl
  | lit _ => simp [Src.Program.ctorForm] at hcf
  | irr _ _ _ => simp [Src.Program.ctorForm] at hcf
  | clo _ _ _ _ _ => simp [Src.Program.ctorForm] at hcf
  | pap _ _ _ => simp [Src.Program.ctorForm] at hcf

/-- **The observation of a `String` result reads back as its byte field's kernel term**: where
the string pins are erasure's and `ByteArray`'s reading facts hold, if `sv`'s constructor form is
`String.ofByteArray b …`, `b` reads as `eBA` at `ByteArray`, the erasure of `sv` is observed as
`o` and the tree view takes `o` to `w` at any readback type, then `kreadExt` reads `eBA` off
`w` at `ByteArray`. -/
theorem kreadStr_of_view {I : Input} {T : List Lam.CtorInfo} {p : Program} {sch : ExtSchemaP}
    {κ : CId → KKey} {G : Rt.Sig} {ty : Rt.FoTy}
    (hpin : SrcShape.strPinsOk p I = true) {ofBA : CId}
    (hofBA : p.known.stringOfByteArray = some ofBA)
    (hF : extReadFactsB I T p sch .byteArray = true) {sv : Value} {ls : Levels}
    {ps : List Src.Slot} {b : Value} {rest : List Value} {eBA : KExpr}
    (hcf : p.ctorForm sv = .con ofBA ls ps (b :: rest))
    (hO : foValExtRPB p sch κ .byteArray b eBA = true) {o w : Sem.Obs}
    (hE : (eraseVal I sv).bind obsV = some o)
    (hW : IxCC.Rt.Rc.Procs.Readback.treeView T G ty o = some w) :
    kreadExt I T p sch κ .byteArray w = some eBA := by
  rw [eraseVal_strCtorForm hpin hofBA hcf] at hE
  exact ExtRead.kreadExt_of_view hF hO hE hW

/-- `strResIds?` reads `String.ofByteArray` from the program's pins. -/
theorem strResIds?_ofBA {p : Program} {root str ofBA : CId} {baTy : Src.Term}
    (h : strResIds? p root = some (str, ofBA, baTy)) : p.known.stringOfByteArray = some ofBA := by
  unfold strResIds? at h
  cases hk : p.known.stringOfByteArray with
  | none => simp [hk] at h
  | some c =>
    simp only [hk, Option.bind_eq_bind, Option.bind_some] at h
    cases hs : ctorInd? p c with
    | none => simp [hs] at h
    | some s =>
      simp only [hs, Option.bind_some] at h
      split at h
      · rename_i ty _
        cases hb : (Src.Term.pis ty).1.head? with
        | none => simp [hb] at h
        | some bb =>
          simp only [hb, Option.bind_some] at h
          split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
      · simp at h

end StrView

/-! ## Axiom pins -/

/-- info: 'IxCC.Correct.StrView.eraseVal_of_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.StrView.eraseVal_of_vr

/-- info: 'IxCC.Correct.StrView.eraseVal_strCtorForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.StrView.eraseVal_strCtorForm

/-- info: 'IxCC.Correct.StrView.kreadStr_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.StrView.kreadStr_of_view

end IxCC.Correct
