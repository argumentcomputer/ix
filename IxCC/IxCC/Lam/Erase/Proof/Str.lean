import IxCC.Lam.Erase.Proof.Word
import IxCC.Lam.Erase.Proof.Array

/-! # Erasure's string literals (E9)

Where E9 reads a string literal as its constructor form `String.ofByteArray (ByteArray.mk
(Array.mk [b₀, …]))` (`Src.Program.strExpand?`), the literal erases to the native array of its
UTF-8 bytes (`Input.strImage`, `VR.strE9`). `vr_strExpand`: the constructor form is related to
that array, so a projection or a recursor's major, which read the literal through its
constructor form (`Src.Program.ctorForm`), read a related constructor value (`vr_ctorForm`).

Where `Input.strArrB` does not hold, the literal erases to that form's erasure (`VR.strForm`).
Erasure checks the form as a constructor value (`formOkB`); such a value is related to its erasure
(`vr_of_formOkB`), which is a first-order value of constructors with their kept-field counts and
native arrays with their pinned layout (`FormV`, `formV_of_vr`). -/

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

theorem irrExceptB_spec {j : Nat} :
    ∀ {i : Nat} {fs : List Src.Value}, irrExceptB j i fs = true →
      ∀ k f, fs[k]? = some f → i + k ≠ j → f.isIrr = true
  | _, [], _, k, f, hk, _ => by simp at hk
  | i, g :: fs, h, k, f, hk, hne => by
    simp only [irrExceptB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases h.1 with h1 | h1
      · exact absurd h1 (by simpa using hne)
      · exact h1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact irrExceptB_spec h.2 k f hk (by omega)

mutual

/-- **A checked constructor value is related to its erasure** (`formOkB`). -/
theorem vr_of_formOkB : ∀ {v : Src.Value} {w : Val}, formOkB I v = true → eraseVal I v = some w →
    VR I G v w
  | .lit _, _, _, h => by rw [eraseVal_eq_lit] at h; cases h; exact .lit
  | .irr .., _, _, h => by rw [eraseVal_eq_irr] at h; cases h; exact .irr
  | .str _, _, hf, _ => by simp [formOkB] at hf
  | .clo .., _, hf, _ => by simp [formOkB] at hf
  | .pap .., _, hf, _ => by simp [formOkB] at hf
  | .con c ls ps fs, w, hf, h => by
    rw [eraseVal_eq_con] at h
    simp only [formOkB] at hf
    cases hd : I.decl? c with
    | none => rw [hd] at hf; cases hf
    | some d =>
      rw [hd] at hf h
      cases d with
      | ctor sf lv ind cidx np nf ty =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨hlen, hrest⟩ := hf
        dsimp only at h
        rw [Input.unbox?_prof] at h
        cases hu : I.unbox? ind [] with
        | some j =>
          rw [hu] at h hrest
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨a, ha, hva⟩ := vr_of_formOkNthB hrest.1.2 h
          exact VR.unboxed hd hlen hu ha hva fun i f hf hne =>
            irrExceptB_spec hrest.2 i f hf (by omega)
        | none =>
          rw [hu] at h hrest
          dsimp only at h hrest
          by_cases harr : (I.hasArray && I.known.arrayMk == some c) = true
          · have harr' : I.hasArray = true ∧ I.known.arrayMk = some c := by simpa using harr
            simp only [harr, ↓reduceIte] at h
            simp only [harr', and_self, ↓reduceIte] at hrest
            simp only [Bool.and_eq_true, beq_iff_eq] at hrest harr
            obtain ⟨⟨⟨hpB, hps⟩, -⟩, hn⟩ := hrest
            have hp := arrayPinsOk_of_B hpB
            cases fs with
            | nil => cases h
            | cons l rest =>
              cases rest with
              | cons _ _ => cases h
              | nil =>
                by_cases hls : (ls == [0]) = true
                · simp only [hls, ↓reduceIte] at h
                  rw [hp.hNil, hp.hCons] at h
                  dsimp only at h
                  cases hl : eraseNth I 0 [l] with
                  | none => rw [hl] at h; cases h
                  | some l' =>
                    rw [hl] at h
                    simp only [Option.bind_some, Option.map_eq_some_iff] at h
                    obtain ⟨xs', has, rfl⟩ := h
                    obtain ⟨a, ha, hva⟩ := vr_of_formOkNthB hn hl
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
                    subst ha
                    refine VR.arr harr.1 hp harr.2 (beq_iff_eq.1 hls) hps hva ?_
                    rw [hp.hNil, hp.hCons]
                    exact has
                · simp [hls] at h
          · have harr' : ¬(I.hasArray = true ∧ I.known.arrayMk = some c) := fun ⟨a, b⟩ =>
              harr (by simp [a, b])
            simp only [harr, Bool.false_eq_true, ↓reduceIte] at h
            simp only [harr', ↓reduceIte] at hrest
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨fs', hk, rfl⟩ := h
            refine VR.con hd hlen hu (fun ha hm => harr ?_) (keptR_of_formOkKeptB hrest hk)
            simp [ha, hm]
      | _ => cases hf

theorem vr_of_formOkNthB : ∀ {j : Nat} {fs : List Src.Value} {w : Val},
    formOkNthB I j fs = true → eraseNth I j fs = some w → ∃ a, fs[j]? = some a ∧ VR I G a w
  | _, [], _, hf, _ => by simp [formOkNthB] at hf
  | 0, f :: _, _, hf, h =>
    ⟨f, rfl, vr_of_formOkB (by simpa [formOkNthB] using hf) (by rwa [eraseNth_eq_zero] at h)⟩
  | j + 1, _ :: fs, _, hf, h => by
    obtain ⟨a, ha, hv⟩ := vr_of_formOkNthB (j := j) (fs := fs) (by simpa [formOkNthB] using hf)
      (by rwa [eraseNth_eq_succ] at h)
    exact ⟨a, by simpa using ha, hv⟩

theorem keptR_of_formOkKeptB {c : CId} {q : Src.Profile} :
    ∀ {i : Nat} {fs : List Src.Value} {fs' : List Val}, formOkKeptB I c i fs = true →
      eraseKept I c q i fs = some fs' → KeptR I G c i fs fs'
  | _, [], _, _, h => by rw [eraseKept_eq_nil] at h; cases h; exact .nil
  | i, f :: fs, fs', hf, h => by
    simp only [formOkKeptB, Bool.and_eq_true] at hf
    rw [eraseKept_eq_cons] at h
    cases hrest : eraseKept I c q (i + 1) fs with
    | none => rw [hrest] at h; cases h
    | some rest =>
      rw [hrest] at h
      rw [Input.kept_prof] at h
      cases hk : I.kept c [] i with
      | true =>
        rw [hk] at hf h
        simp only [↓reduceIte] at hf h
        cases hv : eraseVal I f with
        | none => rw [hv] at h; cases h
        | some f' =>
          rw [hv] at h
          simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          subst h
          exact .kept hk (vr_of_formOkB hf.1 hv) (keptR_of_formOkKeptB hf.2 hrest)
      | false =>
        rw [hk] at hf h
        simp only [Bool.false_eq_true, ↓reduceIte] at hf h
        simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        exact .drop hk hf.1 (keptR_of_formOkKeptB hf.2 hrest)

end

theorem formOkNthB_get : ∀ {j : Nat} {fs : List Src.Value} {a : Src.Value},
    formOkNthB I j fs = true → fs[j]? = some a → formOkB I a = true
  | _, [], _, h, _ => by simp [formOkNthB] at h
  | 0, f :: _, a, h, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simpa [formOkNthB] using h
  | j + 1, _ :: fs, a, h, ha => by
    simp only [List.getElem?_cons_succ] at ha
    exact formOkNthB_get (j := j) (fs := fs) (by simpa [formOkNthB] using h) ha

/-- An erased first-order value as `valTerm` writes it: constructors under the key of a constructor
with their kept-field count, native arrays where arrays are native with their pinned layout. -/
inductive FormV (I : Input) : Val → Prop
  | lit {n : Nat} : FormV I (.lit (.nat n))
  | box : FormV I .box
  | con {c : CId} {fs : List Val} {sf : Bool} {lv : Nat} {ind : CId} {cidx np nf : Nat}
      {ty : Src.Term} :
      I.decl? c = some (.ctor sf lv ind cidx np nf ty) → fs.length = I.keptCount c [] nf →
      (∀ f ∈ fs, FormV I f) → FormV I (.con (I.ctorKey c) fs)
  | arr {xs : List Val} : I.hasArray = true → ArrayPinsOk I → (∀ x ∈ xs, FormV I x) →
      FormV I (.con .arr xs)

/-- The elements of a `List` spine have what its constructors' fields have. -/
theorem asList_forall {P : Val → Prop} (hP : ∀ k fs, P (.con k fs) → ∀ f ∈ fs, P f)
    {nilK consK : Key.CtorKey} :
    ∀ {l : Val} {xs : List Val}, Val.asList nilK consK l = some xs → P l → ∀ x ∈ xs, P x
  | .con k [], xs, h, _, x, hx => by
    unfold Val.asList at h
    split at h
    · cases h; cases hx
    · cases h
  | .con k [hd, tl], xs, h, hl, x, hx => by
    unfold Val.asList at h
    split at h
    · obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hP _ _ hl _ List.mem_cons_self
      · exact asList_forall hP hys (hP _ _ hl _ (by simp)) x hx
    · cases h
  | .con _ [_], _, h, _, _, _ => by simp [Val.asList] at h
  | .con _ (_ :: _ :: _ :: _), _, h, _, _, _ => by simp [Val.asList] at h
  | .clos .., _, h, _, _, _ => by simp [Val.asList] at h
  | .lit _, _, h, _, _, _ => by simp [Val.asList] at h
  | .box, _, h, _, _, _ => by simp [Val.asList] at h

theorem FormV.fields {k : Key.CtorKey} {fs : List Val} (h : FormV I (.con k fs)) :
    ∀ f ∈ fs, FormV I f := by
  cases h with
  | con _ _ hf => exact hf
  | arr _ _ hf => exact hf

mutual

/-- **A checked constructor value's erasure is first order** (`FormV`). -/
theorem formV_of_vr : ∀ {v : Src.Value} {w : Val}, VR I G v w → formOkB I v = true → FormV I w
  | _, _, .lit, _ => .lit
  | _, _, .irr, _ => .box
  | _, _, .str _, hf | _, _, .strE9 _ _, hf | _, _, .strForm _ _ _ _, hf => by simp [formOkB] at hf
  | _, _, .clo .., hf => by simp [formOkB] at hf
  | _, _, .pap .., hf => by simp [formOkB] at hf
  | _, _, .quot hd _, hf => by simp [formOkB, hd] at hf
  | _, _, .unboxed hd _ hu hj ha _, hf => by
    simp only [formOkB, hd, hu, beq_iff_eq, Bool.and_eq_true] at hf
    exact formV_of_vr ha (formOkNthB_get hf.2.1.2 hj)
  | _, _, .con (c := c) hd hlen hu hna hk, hf => by
    simp only [formOkB, hd, hu, beq_iff_eq, Bool.and_eq_true] at hf
    have harr : ¬(I.hasArray = true ∧ I.known.arrayMk = some c) := fun ⟨a, b⟩ => hna a b
    simp only [harr, ↓reduceIte] at hf
    refine .con hd ?_ (formV_of_keptR hk hf.2)
    rw [hk.length, hlen, keptCount_eq_keptBelow]
  | _, _, .arr ha hp hmk _ _ hl has, hf => by
    rw [hp.hMk] at hmk
    cases hmk
    obtain ⟨_, _, _, hdMk⟩ := hp.dMk
    rw [formOkB, hdMk] at hf
    dsimp only at hf
    rw [hp.noUnboxArr] at hf
    dsimp only at hf
    have hbeq : (I.known.arrayMk == some hp.cMk) = true := by rw [hp.hMk]; exact beq_iff_eq.2 rfl
    rw [ha, hbeq] at hf
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hf
    have hl' := formV_of_vr hl (formOkNthB_get hf.2.2 rfl)
    exact .arr ha hp (asList_forall (fun _ _ h => h.fields) has hl')

theorem formV_of_keptR : ∀ {c : CId} {i : Nat} {fs : List Src.Value} {fs' : List Val},
    KeptR I G c i fs fs' → formOkKeptB I c i fs = true → ∀ f' ∈ fs', FormV I f'
  | _, _, _, _, .nil, _, _, hf' => by cases hf'
  | _, _, _, _, .kept hk hv hr, hf, f', hf' => by
    simp only [formOkKeptB, hk, ↓reduceIte, Bool.and_eq_true] at hf
    have ih := formV_of_vr hv hf.1
    rcases List.mem_cons.1 hf' with he | hf'
    · exact he ▸ ih
    · exact formV_of_keptR hr hf.2 f' hf'
  | _, _, _, _, .drop hk _ hr, hf, f', hf' => by
    simp only [formOkKeptB, hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
    exact formV_of_keptR hr hf.2 f' hf'

end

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
    | strForm h _ _ hv =>
      simp only [Src.Program.ctorForm]
      rw [← S.strExpand_input, h, Option.getD_some]
      exact hv
  | _ => exact hv

end Setting

end IxCC.Lam.Erase.Proof
