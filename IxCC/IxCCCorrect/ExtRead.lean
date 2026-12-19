import IxCC.Ground.ExtRead
import IxCC.Shape.Src.Tree

/-!
# The kernel reading of an object's observation (`IxCCCorrect.ExtRead`)

`kreadExt_of_view` (lemma (ii) of the direct data-result statement): when the reading facts
`extReadFactsB` hold at the result type, the kernel term `foValExtRPB` assigns to a source value
is the one `kreadExt` reads off the tree view of that value's erasure. So that term is a function
of the object's observation alone.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value CId Program Levels)
open IxCC.Grounding
open IxCC.Sem (Obs)
open IxCC.Rt.Rc.Procs.Readback (treeView fieldsView)

namespace ExtRead

variable {I : Lam.Erase.Input} {T : List Lam.CtorInfo}

/-! ## Erasure of the schema constructors -/

theorem plainCtorB_spec {c : CId} {ls : Levels} {nf : Nat} (h : plainCtorB I c ls nf = true) :
    (∀ ps fs, Lam.Erase.eraseVal I (.con c ls ps fs) =
      (Lam.Erase.eraseKept I c (ctorProfile I c ls) 0 fs).map (.con (I.ctorKey c))) ∧
    ∀ i, i < nf → I.kept c (ctorProfile I c ls) i = true := by
  unfold plainCtorB at h
  cases hd : I.decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    cases d with
    | ctor s lv ind cidx np nf' ty =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hu, hna⟩, hk⟩ := h
      have hna' : (I.hasArray && I.known.arrayMk == some c) = false := by
        revert hna
        generalize (I.hasArray && I.known.arrayMk == some c) = b
        cases b <;> simp
      exact ⟨fun ps fs => SrcShape.eraseVal_con hd (Option.isNone_iff_eq_none.1 hu) hna',
        fun i hi => List.all_eq_true.1 hk i (List.mem_range.2 hi)⟩
    | _ => simp at h

theorem unbox0B_spec {c : CId} {ls : Levels} (h : unbox0B I c ls = true) (ps : List Src.Slot)
    (x : Value) (xs : List Value) :
    Lam.Erase.eraseVal I (.con c ls ps (x :: xs)) = Lam.Erase.eraseVal I x := by
  unfold unbox0B at h
  cases hd : I.decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    cases d with
    | ctor s lv ind cidx np nf' ty =>
      have hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) = some 0 :=
        eq_of_beq h
      rw [Lam.Erase.Proof.eraseVal_con, hd]
      dsimp only
      rw [hu]
      rfl
    | _ => simp at h

theorem unbox0B_of_any {c : CId} (h : unbox0AnyB I c = true) (ls : Levels) :
    unbox0B I c ls = true := by
  simp only [unbox0AnyB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, hu⟩ := h
  have hp : ctorProfile I c ls = ctorProfile I c [] := by
    simp [ctorProfile, hl, Src.Profile.normalize]
  unfold unbox0B at hu ⊢
  rw [hp]
  exact hu

/-- Under `wordReadB`, a word value erases to its number. -/
theorem eraseVal_word {p : Program} {w : Src.Width} (hR : wordReadB I p w = true) {v : Value}
    {m : Nat} (hv : p.asWord? w v = some m) :
    Lam.Erase.eraseVal I v = Lam.Erase.eraseVal I (.lit m) := by
  obtain ⟨-, c, ls, c', ls', s1, c'', ls'', s2, pf, rfl, hc, hbv, hfin⟩ :=
    Lam.Erase.Proof.asWord?_some hv
  simp only [wordReadB, Program.wordCtor?, hc, hbv, hfin, Bool.and_eq_true] at hR
  obtain ⟨⟨hU, hBV⟩, hFin⟩ := hR
  rw [unbox0B_spec (unbox0B_of_any hU ls), unbox0B_spec (unbox0B_of_any hBV ls'),
    unbox0B_spec (unbox0B_of_any hFin ls'')]

theorem arrayCtorB_spec {c nil cons : CId} (h : arrayCtorB I c nil cons = true)
    (ps : List Src.Slot) (l : Value) {v : Lam.Val}
    (hv : Lam.Erase.eraseVal I (.con c [0] ps [l]) = some v) :
    ∃ l' xs, Lam.Erase.eraseVal I l = some l' ∧
      Lam.Val.asList (.src nil) (.src cons) l' = some xs ∧ v = .con .arr xs := by
  unfold arrayCtorB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, harr⟩, hmk⟩, hnil⟩, hcons⟩ := h
  have hnil' : I.known.listNil = some nil := eq_of_beq hnil
  have hcons' : I.known.listCons = some cons := eq_of_beq hcons
  have hmk' : (I.hasArray && I.known.arrayMk == some c) = true := by simp [harr, hmk]
  cases hd : I.decl? c with
  | none => rw [hd] at hc; cases hc
  | some d =>
    rw [hd] at hc
    cases d with
    | ctor s lv ind cidx np nf' ty =>
      have hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf [0]) (I.lvls c)) = none :=
        Option.isNone_iff_eq_none.1 hc
      rw [Lam.Erase.Proof.eraseVal_con, hd] at hv
      dsimp only at hv
      rw [hu] at hv
      dsimp only at hv
      simp only [hmk', ↓reduceIte] at hv
      simp only [beq_self_eq_true, ↓reduceIte, hnil', hcons'] at hv
      cases hl : Lam.Erase.eraseVal I l with
      | none => simp [Lam.Erase.eraseNth_eq_zero, hl] at hv
      | some l' =>
        cases hx : Lam.Val.asList (.src nil) (.src cons) l' with
        | none => simp [Lam.Erase.eraseNth_eq_zero, hl, hx] at hv
        | some xs =>
          simp [Lam.Erase.eraseNth_eq_zero, hl, hx] at hv
          exact ⟨l', xs, rfl, hx, by first | exact hv | exact hv.symm⟩
    | _ => simp at hc

theorem eraseKept_two {c : CId} {q : Src.Profile} {x y : Value} {ws : List Lam.Val}
    (h0 : I.kept c q 0 = true) (h1 : I.kept c q 1 = true)
    (h : Lam.Erase.eraseKept I c q 0 [x, y] = some ws) :
    ∃ a b, Lam.Erase.eraseVal I x = some a ∧ Lam.Erase.eraseVal I y = some b ∧ ws = [a, b] := by
  cases hx : Lam.Erase.eraseVal I x with
  | none => simp [Lam.Erase.eraseKept_eq_cons, Lam.Erase.eraseKept_eq_nil, h0, h1, hx] at h
  | some a =>
    cases hy : Lam.Erase.eraseVal I y with
    | none => simp [Lam.Erase.eraseKept_eq_cons, Lam.Erase.eraseKept_eq_nil, h0, h1, hy] at h
    | some b =>
      simp [Lam.Erase.eraseKept_eq_cons, Lam.Erase.eraseKept_eq_nil, h0, h1, hx, hy] at h
      exact ⟨a, b, rfl, rfl, h.symm⟩

/-- A field-less constructor value erases, when it erases, to a node of its own key. -/
theorem eraseVal_nullary {c : CId} {ls : Levels} {ps : List Src.Slot} {v : Lam.Val}
    (h : Lam.Erase.eraseVal I (.con c ls ps []) = some v) : v = .con (I.ctorKey c) [] := by
  rw [Lam.Erase.Proof.eraseVal_con] at h
  split at h
  · simp [Lam.Erase.eraseNth_eq_nil] at h
  · split at h
    · simp [Lam.Erase.eraseNth_eq_nil] at h
    · split at h
      · simp at h
      · simp [Lam.Erase.eraseKept_eq_nil] at h
        exact h.symm
  · cases h

/-! ## Observations and the tree view -/

theorem obsV_src {c : CId} {fs : List Lam.Val} {o : Obs}
    (h : Lam.Erase.Proof.obsV (.con (.src c) fs) = some o) :
    ∃ os, Lam.Erase.Proof.obsList fs = some os ∧ o = .ctor c os := by
  cases hl : Lam.Erase.Proof.obsList fs with
  | none => simp [Lam.Erase.Proof.obsV, hl] at h
  | some os =>
    simp [Lam.Erase.Proof.obsV, hl] at h
    exact ⟨os, rfl, h.symm⟩

theorem obsList_cons {x : Lam.Val} {xs : List Lam.Val} {os : List Obs}
    (h : Lam.Erase.Proof.obsList (x :: xs) = some os) :
    ∃ o os', Lam.Erase.Proof.obsV x = some o ∧ Lam.Erase.Proof.obsList xs = some os' ∧
      os = o :: os' := by
  cases h1 : Lam.Erase.Proof.obsV x with
  | none => simp [Lam.Erase.Proof.obsList, h1] at h
  | some o =>
    cases h2 : Lam.Erase.Proof.obsList xs with
    | none => simp [Lam.Erase.Proof.obsList, h1, h2] at h
    | some os' =>
      simp [Lam.Erase.Proof.obsList, h1, h2] at h
      exact ⟨o, os', rfl, rfl, h.symm⟩

theorem obsList_nil {os : List Obs} (h : Lam.Erase.Proof.obsList [] = some os) : os = [] := by
  simp [Lam.Erase.Proof.obsList] at h
  first | exact h | exact h.symm

theorem fieldsView_nil {G : Rt.Sig} {tys : List Rt.FoTy} {ws : List Obs}
    (h : fieldsView T G tys [] = some ws) : ws = [] := by
  cases tys with
  | nil => simp [fieldsView] at h; first | exact h | exact h.symm
  | cons _ _ => simp [fieldsView] at h

theorem fieldsView_cons {G : Rt.Sig} {tys : List Rt.FoTy} {o : Obs} {os ws : List Obs}
    (h : fieldsView T G tys (o :: os) = some ws) :
    ∃ ty tys' w ws', tys = ty :: tys' ∧ treeView T G ty o = some w ∧
      fieldsView T G tys' os = some ws' ∧ ws = w :: ws' := by
  cases tys with
  | nil => simp [fieldsView] at h
  | cons ty tys' =>
    cases h1 : treeView T G ty o with
    | none => simp [fieldsView, h1] at h
    | some w =>
      cases h2 : fieldsView T G tys' os with
      | none => simp [fieldsView, h1, h2] at h
      | some ws' =>
        simp [fieldsView, h1, h2] at h
        exact ⟨ty, tys', w, ws', rfl, h1, h2, by first | exact h | exact h.symm⟩

theorem treeView_nat {G : Rt.Sig} {ty : Rt.FoTy} {n : Nat} {w : Obs}
    (h : treeView T G ty (.nat n) = some w) : w = .nat n := by
  cases ty <;> simp [treeView] at h
  first | exact h | exact h.symm

theorem treeView_ctor {G : Rt.Sig} {ty : Rt.FoTy} {cid : Nat} {os : List Obs} {w : Obs}
    (h : treeView T G ty (.ctor cid os) = some w) :
    ∃ ci tys ws, Fir.CtorInfo.ofKey T (.src cid) = some ci ∧ fieldsView T G tys os = some ws ∧
      w = .ctor ci.tag ws := by
  cases ty with
  | ind i =>
    cases hc : Fir.CtorInfo.ofKey T (.src cid) with
    | none => simp [treeView, hc] at h
    | some ci =>
      cases ht : G.ctor? i ci.tag with
      | none => simp [treeView, hc, ht] at h
      | some tys =>
        cases hf : fieldsView T G tys os with
        | none => simp [treeView, hc, ht, hf] at h
        | some ws =>
          simp [treeView, hc, ht, hf] at h
          exact ⟨ci, tys, ws, rfl, hf, h.symm⟩
  | _ => simp [treeView] at h

theorem treeView_arr {G : Rt.Sig} {ty : Rt.FoTy} {os : List Obs} {w : Obs}
    (h : treeView T G ty (.arr os) = some w) :
    ∃ t ws, fieldsView T G (List.replicate os.length t) os = some ws ∧ w = .arr ws := by
  cases ty with
  | arr t =>
    cases hf : fieldsView T G (List.replicate os.length t) os with
    | none => simp [treeView, hf] at h
    | some ws =>
      simp [treeView, hf] at h
      exact ⟨t, ws, hf, by first | exact h | exact h.symm⟩
  | _ => simp [treeView] at h

theorem tagOf_of_ofKey {c : CId} {ci : Fir.CtorInfo}
    (h : Fir.CtorInfo.ofKey T (.src (I.alias c)) = some ci) : tagOf I T c = some ci.tag := by
  simp [tagOf, Lam.Erase.Input.ctorKey, h]

theorem find?_of_tagsApart {g : Nat} :
    ∀ {cs : List CId} {c : CId}, tagsApartB I T cs = true → c ∈ cs → tagOf I T c = some g →
      cs.find? (fun c' => tagOf I T c' == some g) = some c
  | [], _, _, hc, _ => by simp at hc
  | c' :: cs, c, h, hc, ht => by
    simp only [tagsApartB, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hg : tagOf I T c' = some g
    · simp only [List.find?, hg, beq_self_eq_true]
      rcases List.mem_cons.1 hc with rfl | hc'
      · rfl
      · have := h.1 c hc'
        rw [ht, hg] at this
        simp at this
    · have hne : c ≠ c' := fun e => hg (e ▸ ht)
      have hc' : c ∈ cs := (List.mem_cons.1 hc).resolve_left hne
      have hb : (tagOf I T c' == some g) = false := by simp [hg]
      simp only [List.find?, hb]
      exact find?_of_tagsApart h.2 hc' ht

theorem bind_obs {x : Option Lam.Val} {o : Obs} (h : x.bind Lam.Erase.Proof.obsV = some o) :
    ∃ v, x = some v ∧ Lam.Erase.Proof.obsV v = some o := by
  cases x with
  | none => cases h
  | some v => exact ⟨v, rfl, h⟩

theorem map_some_inv {α β : Type} {f : α → β} {x : Option α} {b : β} (h : x.map f = some b) :
    ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-! ## Lemma (ii) -/

section Read

variable {p : Program} {sch : ExtSchemaP} {κ : CId → KKey} {G : Rt.Sig}

theorem foValExtRPB_word {w : Src.Width} {v : Value} {e : KExpr}
    (h : foValExtRPB p sch κ (.word w) v e = true) :
    ∃ n, e = .app (.const (κ (sch.word w).ofNat) []) (.lit (.natVal n)) ∧
      p.asWord? w v = some n := by
  generalize hr : FoTyExtP.word w = r at h
  unfold foValExtRPB at h
  split at h
  all_goals first | (cases hr; done) | (simp at h; done) | skip
  cases hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hw⟩ := h
  exact ⟨_, rfl, hw⟩

/-- The byte list of a `ByteArray` result reads back. -/
theorem kreadBytes_of_view
    (hnil : plainCtorB I sch.list.nilCtor [0] 0 = true)
    (hcons : plainCtorB I sch.list.consCtor [0] 2 = true)
    (hkn : I.ctorKey sch.list.nilCtor = .src sch.list.nilCtor)
    (hkc : I.ctorKey sch.list.consCtor = .src sch.list.consCtor)
    (hR : wordReadB I p .w8 = true) :
    ∀ (n : Nat) (v : Value) (e : KExpr) (l' : Lam.Val) (xs : List Lam.Val) (os ws : List Obs)
      (t : Rt.FoTy), sizeOf v < n → foValExtRPB p sch κ (.list (.word .w8)) v e = true →
      Lam.Erase.eraseVal I v = some l' →
      Lam.Val.asList (.src sch.list.nilCtor) (.src sch.list.consCtor) l' = some xs →
      Lam.Erase.Proof.obsList xs = some os →
      fieldsView T G (List.replicate os.length t) os = some ws →
      kreadBytes sch κ ws = some e
  | 0, _, _, _, _, _, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, v, e, l', xs, os, ws, t, hn, hO, hE, hL, hX, hW => by
    generalize hr : FoTyExtP.list (.word .w8) = r at hO
    unfold foValExtRPB at hO
    split at hO
    all_goals first | (cases hr; done) | (simp at hO; done) | skip
    · cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hO
      rw [(plainCtorB_spec hnil).1] at hE
      obtain ⟨ws0, hk, hv⟩ := map_some_inv hE
      simp only [Lam.Erase.eraseKept_eq_nil, Option.some.injEq] at hk
      subst hk hv
      rw [hkn] at hL
      simp [Lam.Val.asList] at hL
      subst hL
      have := obsList_nil hX
      subst this
      have := fieldsView_nil hW
      subst this
      rfl
    · cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOh⟩, hOt⟩ := hO
      obtain ⟨hEr, hK⟩ := plainCtorB_spec hcons
      rw [hEr] at hE
      obtain ⟨ws0, hk, hv⟩ := map_some_inv hE
      obtain ⟨xh, xt, hxh, hxt, rfl⟩ := eraseKept_two (hK 0 (by decide)) (hK 1 (by decide)) hk
      subst hv
      rw [hkc] at hL
      cases hxs : Lam.Val.asList (.src sch.list.nilCtor) (.src sch.list.consCtor) xt with
      | none => simp [Lam.Val.asList, hxs] at hL
      | some xs' =>
        simp [Lam.Val.asList, hxs] at hL
        subst hL
        obtain ⟨m, rfl, hw⟩ := foValExtRPB_word hOh
        rw [eraseVal_word hR hw] at hxh
        simp [Lam.Erase.eraseVal_eq_lit] at hxh
        subst hxh
        obtain ⟨oh, os', hoh, hos', rfl⟩ := obsList_cons hX
        simp [Lam.Erase.Proof.obsV] at hoh
        subst hoh
        rw [List.length_cons, List.replicate_succ] at hW
        obtain ⟨_, _, wh, ws', he, hwh, hws', rfl⟩ := fieldsView_cons hW
        cases he
        rw [treeView_nat hwh]
        have ih := kreadBytes_of_view hnil hcons hkn hkc hR n _ _ xt xs' os'
          ws' t (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hOt
          hxt hxs hos' hws'
        simp [kreadBytes, ih]

/-- The elements of an `Array t` result read back, given that every value below the size bound
`N` reads back at `t`. -/
theorem kreadElems_of_view {t : FoTyExtP} {N : Nat}
    (hnil : plainCtorB I sch.list.nilCtor [0] 0 = true)
    (hcons : plainCtorB I sch.list.consCtor [0] 2 = true)
    (hkn : I.ctorKey sch.list.nilCtor = .src sch.list.nilCtor)
    (hkc : I.ctorKey sch.list.consCtor = .src sch.list.consCtor)
    (ih : ∀ (sv : Value) (eo : KExpr) (o w : Obs) (ty : Rt.FoTy), sizeOf sv < N →
      foValExtRPB p sch κ t sv eo = true →
      (Lam.Erase.eraseVal I sv).bind Lam.Erase.Proof.obsV = some o →
      treeView T G ty o = some w → kreadExt I T p sch κ t w = some eo) :
    ∀ (n : Nat) (v : Value) (e : KExpr) (l' : Lam.Val) (xs : List Lam.Val) (os ws : List Obs)
      (ty : Rt.FoTy), sizeOf v < n → sizeOf v < N → foValExtRPB p sch κ (.list t) v e = true →
      Lam.Erase.eraseVal I v = some l' →
      Lam.Val.asList (.src sch.list.nilCtor) (.src sch.list.consCtor) l' = some xs →
      Lam.Erase.Proof.obsList xs = some os →
      fieldsView T G (List.replicate os.length ty) os = some ws →
      kreadElems I T p sch κ t ws = some e
  | 0, _, _, _, _, _, _, _, hn, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, v, e, l', xs, os, ws, ty, hn, hN, hO, hE, hL, hX, hW => by
    generalize hr : FoTyExtP.list t = r at hO
    unfold foValExtRPB at hO
    split at hO
    all_goals first | (cases hr; done) | (simp at hO; done) | skip
    · cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hO
      rw [(plainCtorB_spec hnil).1] at hE
      obtain ⟨ws0, hk, hv⟩ := map_some_inv hE
      simp only [Lam.Erase.eraseKept_eq_nil, Option.some.injEq] at hk
      subst hk hv
      rw [hkn] at hL
      simp [Lam.Val.asList] at hL
      subst hL
      have := obsList_nil hX
      subst this
      have := fieldsView_nil hW
      subst this
      rfl
    · cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOh⟩, hOt⟩ := hO
      obtain ⟨hEr, hK⟩ := plainCtorB_spec hcons
      rw [hEr] at hE
      obtain ⟨ws0, hk, hv⟩ := map_some_inv hE
      obtain ⟨xh, xt, hxh, hxt, rfl⟩ := eraseKept_two (hK 0 (by decide)) (hK 1 (by decide)) hk
      subst hv
      rw [hkc] at hL
      cases hxs : Lam.Val.asList (.src sch.list.nilCtor) (.src sch.list.consCtor) xt with
      | none => simp [Lam.Val.asList, hxs] at hL
      | some xs' =>
        simp [Lam.Val.asList, hxs] at hL
        subst hL
        obtain ⟨oh, os', hoh, hos', rfl⟩ := obsList_cons hX
        rw [List.length_cons, List.replicate_succ] at hW
        obtain ⟨_, _, wh, ws', he, hwh, hws', rfl⟩ := fieldsView_cons hW
        cases he
        have hh := ih _ _ oh wh ty
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hN; omega) hOh
          (by rw [hxh]; exact hoh) hwh
        have it := kreadElems_of_view hnil hcons hkn hkc ih n _ _ xt xs' os' ws' ty
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega)
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hN; omega) hOt
          hxt hxs hos' hws'
        simp [kreadElems, hh, it]

/-- **Lemma (ii), below a size bound.** -/
theorem kreadExt_lt :
    ∀ (n : Nat) (res : FoTyExtP) (sv : Value) (eo : KExpr) (o w : Obs) (ty : Rt.FoTy),
      sizeOf sv < n → extReadFactsB I T p sch res = true → foValExtRPB p sch κ res sv eo = true →
      (Lam.Erase.eraseVal I sv).bind Lam.Erase.Proof.obsV = some o →
      treeView T G ty o = some w → kreadExt I T p sch κ res w = some eo
  | 0, _, _, _, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, res, sv, eo, o, w, ty, hn, hF, hO, hE, hW => by
    have hF0 := hF
    unfold foValExtRPB at hO
    split at hO
    all_goals first | (simp at hO; done) | (simp [extReadFactsB] at hF; done) | skip
    · -- `Nat`
      have he := of_decide_eq_true hO
      subst he
      simp [Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hE
      subst hE
      rw [treeView_nat hW]
      simp [kreadExt]
    · -- an enumeration
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨rfl, hcs⟩ := hO
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      have := eraseVal_nullary hv
      subst this
      simp only [Lam.Erase.Input.ctorKey] at hov
      obtain ⟨os, hos, rfl⟩ := obsV_src hov
      have := obsList_nil hos
      subst this
      obtain ⟨ci, tys, ws, hci, hfv, rfl⟩ := treeView_ctor hW
      have := fieldsView_nil hfv
      subst this
      have htag := tagOf_of_ofKey hci
      simp only [extReadFactsB] at hF
      split at hcs
      next cs hD =>
        rw [hD] at hF
        simp only [decide_eq_true_eq] at hcs
        simp [kreadExt, hD, find?_of_tagsApart hF hcs htag]
      next => cases hcs
    · -- a word
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨rfl, hw⟩ := hO
      simp only [extReadFactsB] at hF
      rw [eraseVal_word hF hw] at hE
      simp [Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hE
      subst hE
      rw [treeView_nat hW]
      simp [kreadExt]
    · -- a pair
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hOa⟩, hOb⟩ := hO
      simp only [extReadFactsB, Bool.and_eq_true] at hF
      obtain ⟨⟨hP, hFa⟩, hFb⟩ := hF
      obtain ⟨hEr, hK⟩ := plainCtorB_spec hP
      rw [hEr] at hE
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      obtain ⟨ws0, hk, rfl⟩ := map_some_inv hv
      obtain ⟨xa, xb, hxa, hxb, rfl⟩ := eraseKept_two (hK 0 (by decide)) (hK 1 (by decide)) hk
      simp only [Lam.Erase.Input.ctorKey] at hov
      obtain ⟨os, hos, rfl⟩ := obsV_src hov
      obtain ⟨oa, os1, hoa, hos1, rfl⟩ := obsList_cons hos
      obtain ⟨ob, os2, hob, hos2, rfl⟩ := obsList_cons hos1
      have := obsList_nil hos2
      subst this
      obtain ⟨ci, tys, ws, hci, hfv, rfl⟩ := treeView_ctor hW
      obtain ⟨ta', tys1, wa, ws1, rfl, hwa, hfv1, rfl⟩ := fieldsView_cons hfv
      obtain ⟨tb', tys2, wb, ws2, rfl, hwb, hfv2, rfl⟩ := fieldsView_cons hfv1
      have := fieldsView_nil hfv2
      subst this
      have ha := kreadExt_lt n _ _ _ oa wa ta'
        (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hFa hOa
        (by rw [hxa]; exact hoa) hwa
      have hb := kreadExt_lt n _ _ _ ob wb tb'
        (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hFb hOb
        (by rw [hxb]; exact hob) hwb
      simp [kreadExt, tagOf_of_ofKey hci, ha, hb]
    · -- `List.nil`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hO
      simp only [extReadFactsB, Bool.and_eq_true] at hF
      obtain ⟨⟨hN, -⟩, -⟩ := hF
      rw [(plainCtorB_spec hN).1] at hE
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      obtain ⟨ws0, hk, rfl⟩ := map_some_inv hv
      simp only [Lam.Erase.eraseKept_eq_nil, Option.some.injEq] at hk
      subst hk
      simp only [Lam.Erase.Input.ctorKey] at hov
      obtain ⟨os, hos, rfl⟩ := obsV_src hov
      have := obsList_nil hos
      subst this
      obtain ⟨ci, tys, ws, hci, hfv, rfl⟩ := treeView_ctor hW
      have := fieldsView_nil hfv
      subst this
      simp [kreadExt, tagOf_of_ofKey hci]
    · -- `List.cons`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOh⟩, hOt⟩ := hO
      simp only [extReadFactsB, Bool.and_eq_true] at hF
      obtain ⟨⟨-, hC⟩, hFt⟩ := hF
      obtain ⟨hEr, hK⟩ := plainCtorB_spec hC
      rw [hEr] at hE
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      obtain ⟨ws0, hk, rfl⟩ := map_some_inv hv
      obtain ⟨xh, xt, hxh, hxt, rfl⟩ := eraseKept_two (hK 0 (by decide)) (hK 1 (by decide)) hk
      simp only [Lam.Erase.Input.ctorKey] at hov
      obtain ⟨os, hos, rfl⟩ := obsV_src hov
      obtain ⟨oh, os1, hoh, hos1, rfl⟩ := obsList_cons hos
      obtain ⟨ot, os2, hot, hos2, rfl⟩ := obsList_cons hos1
      have := obsList_nil hos2
      subst this
      obtain ⟨ci, tys, ws, hci, hfv, rfl⟩ := treeView_ctor hW
      obtain ⟨th, tys1, wh, ws1, rfl, hwh, hfv1, rfl⟩ := fieldsView_cons hfv
      obtain ⟨tt, tys2, wt, ws2, rfl, hwt, hfv2, rfl⟩ := fieldsView_cons hfv1
      have := fieldsView_nil hfv2
      subst this
      have ih := kreadExt_lt n _ _ _ oh wh th
        (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hFt hOh
        (by rw [hxh]; exact hoh) hwh
      have it := kreadExt_lt n _ _ _ ot wt tt
        (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hF0 hOt
        (by rw [hxt]; exact hot) hwt
      simp [kreadExt, tagOf_of_ofKey hci, ih, it]
    · -- `ByteArray`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hOl⟩ := hO
      simp only [extReadFactsB, Bool.and_eq_true, beq_iff_eq] at hF
      obtain ⟨⟨⟨⟨⟨⟨hMk, hArr⟩, hN⟩, hC⟩, hkn⟩, hkc⟩, hW8⟩ := hF
      rw [unbox0B_spec hMk] at hE
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      obtain ⟨l', xs, hl', hxs, rfl⟩ := arrayCtorB_spec hArr _ _ hv
      cases hos : Lam.Erase.Proof.obsList xs with
      | none => simp [Lam.Erase.Proof.obsV, hos] at hov
      | some os =>
        simp [Lam.Erase.Proof.obsV, hos] at hov
        subst hov
        obtain ⟨t, ws, hfv, rfl⟩ := treeView_arr hW
        have hb := kreadBytes_of_view (G := G) hN hC hkn hkc hW8
          (sizeOf _ + 1) _ _ l' xs os ws t (Nat.lt_succ_self _) hOl hl' hxs hos hfv
        simp [kreadExt, hb]
    · -- `Array t`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hO
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hOl⟩ := hO
      simp only [extReadFactsB, Bool.and_eq_true, beq_iff_eq] at hF
      obtain ⟨⟨⟨⟨⟨hArr, hN⟩, hC⟩, hkn⟩, hkc⟩, hFt⟩ := hF
      obtain ⟨v, hv, hov⟩ := bind_obs hE
      obtain ⟨l', xs, hl', hxs, rfl⟩ := arrayCtorB_spec hArr _ _ hv
      cases hos : Lam.Erase.Proof.obsList xs with
      | none => simp [Lam.Erase.Proof.obsV, hos] at hov
      | some os =>
        simp [Lam.Erase.Proof.obsV, hos] at hov
        subst hov
        obtain ⟨t', ws, hfv, rfl⟩ := treeView_arr hW
        have hb := kreadElems_of_view (G := G) (N := n) hN hC hkn hkc
          (fun sv' eo' o' w' ty' hs hO' hE' hW' => kreadExt_lt n _ sv' eo' o' w' ty' hs hFt hO' hE' hW')
          (sizeOf _ + 1) _ _ l' xs os ws t' (Nat.lt_succ_self _)
          (by simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn; omega) hOl hl' hxs hos hfv
        simp [kreadExt, hb]

/-- **Lemma (ii)**: under the reading facts, the kernel term `foValExtRPB` assigns to a source
value is the one `kreadExt` reads off the tree view of the value's erasure, at any readback
type. -/
theorem kreadExt_of_view {res : FoTyExtP} {sv : Value} {eo : KExpr} {o w : Obs}
    {ty : Rt.FoTy} (hF : extReadFactsB I T p sch res = true)
    (hO : foValExtRPB p sch κ res sv eo = true)
    (hE : (Lam.Erase.eraseVal I sv).bind Lam.Erase.Proof.obsV = some o)
    (hW : treeView T G ty o = some w) : kreadExt I T p sch κ res w = some eo :=
  kreadExt_lt (sizeOf sv + 1) res sv eo o w ty (Nat.lt_succ_self _) hF hO hE hW

end Read
end ExtRead

end IxCC.Correct
