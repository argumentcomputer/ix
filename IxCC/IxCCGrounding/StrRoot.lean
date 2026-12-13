import IxCCGrounding.RootCheckExt

/-!
# A `String` result, read through its byte field (`IxCCGrounding.StrRoot`)

A Lean `String` is the structure `String.ofByteArray (bytes : ByteArray) (isValidUTF8 : …)`. Its
only data field is `bytes`; the other field is a proof, which carries no data. So a `String`
result is read through its byte field: the kernel term of the result is the projection
`.proj String 0 (root es)`, and the reading is the `ByteArray` reading of the result's field 0
(`FoValExtR .byteArray`).

* `StrResStored`: the stored `String` facts the reading needs: `String` is an inductive whose
  projection 0 is the field 0 of `String.ofByteArray`, a constructor without parameters, with two
  fields, the first of type `ByteArray`.
* `RootFactsStrRes`: `RootFactsExt` with the result type the `String` constant.
* `rootRelV_strFaith`: the root's result value is related (`RelV`) to the denotation of the
  kernel application.
* `rootSoundStr_bytes`: **the root theorem**. The root's result `v` has the constructor form
  (`Program.ctorForm`, which reads a string literal as its E9 constructor form)
  `String.ofByteArray b …`, `b` reads back as `eBA` at `ByteArray`, and every set field 0 of the
  kernel application denotes, `eBA` denotes.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width)

universe w

/-- The stored `String` facts the byte-field reading reads: `str` is an inductive, its projection 0 is field 0 of the constructor `ofBA` in a structure of sort
`Type`, `ofBA` has no parameters and two fields, the first of type the
schema's `ByteArray`, whose constant has no level parameters. -/
structure StrResStored (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (str ofBA : CId) :
    Prop where
  ind : ∃ (cvT : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? (κ str) = some (.indInfo cvT caps)
  ctor : ∃ (cvC : ConstantVal .anon) (P B : KExpr) (m1 m2 : BinderMeta),
    env.find? (κ ofBA) = some (.ctorInfo cvC 0 2) ∧
    cvC.type = .forallE (.const (κ sch.byteArray.ind) []) (.forallE P B m2) m1
  proj : ∃ entry : ProjEntry .anon, env.findProj? (κ str) 0 = some entry ∧
    entry.ctor = κ ofBA ∧ entry.structSort = .succ .zero
  ba : ∃ ci : ConstantInfo .anon, env.find? (κ sch.byteArray.ind) = some ci ∧
    ci.toConstantVal.levelParams = []

/-- `RootFactsExt` at a `String` result: the root is stored at
`args → String`, its arguments' types are stored. -/
structure RootFactsStrRes (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) (root : CId)
    (args : List FoTyExt) (str : CId) : Prop where
  mem : S root
  ok : Ok p ann root []
  stored : ∃ ci : ConstantInfo .anon, env.find? (κ root) = some ci ∧
    ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type =
      piTele (args.map fun t => (t.kexpr sch κ, { pw := PropWhen.never })) (.const (κ str) [])
  argTypes : ∀ t ∈ args, ExtTypeStored p env sch κ S t

/-! ## The decisions -/

/-- `StrResStored`, decided. -/
def strResStoredB (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (str ofBA : CId) : Bool :=
  (match env.find? (κ str) with
   | some (.indInfo _ _) => true
   | _ => false) &&
  (match env.find? (κ ofBA) with
   | some (.ctorInfo cvC np nf) =>
     np == 0 && nf == 2 &&
     match cvC.type with
     | .forallE d (.forallE _ _ _) _ => decide (d = .const (κ sch.byteArray.ind) [])
     | _ => false
   | _ => false) &&
  (match env.findProj? (κ str) 0 with
   | some e => decide (e.ctor = κ ofBA) && decide (e.structSort = .succ .zero)
   | none => false) &&
  (match env.find? (κ sch.byteArray.ind) with
   | some ci => ci.toConstantVal.levelParams == []
   | none => false)

/-- `RootFactsStrRes`, decided: `rootCheckExt` with the result the constant `str` and no
result-type facts. -/
def rootCheckStrResB (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (Sl : List CId) (ann : IxCC.Src.Relevance.Ann) (root : CId) (args : List FoTyExt)
    (str : CId) : Bool :=
  decide (root ∈ Sl) &&
  (lvlsOf p root == 0 &&
    match constClass ann root with
    | some r => r.irrAt [] == false
    | none => false) &&
  (match env.find? (κ root) with
   | some ci => ci.toConstantVal.levelParams == [] &&
       decide (ci.toConstantVal.type =
         piTele (args.map fun t => (t.kexpr sch κ, { pw := PropWhen.never })) (.const (κ str) []))
   | none => false) &&
  args.all (extTypeStoredB p env sch κ Sl)

theorem strResStored_of_check {env : KEnv} {sch : ExtSchema} {κ : CId → KKey} {str ofBA : CId}
    (h : strResStoredB env sch κ str ofBA = true) : StrResStored env sch κ str ofBA := by
  unfold strResStoredB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hI, hC⟩, hP⟩, hB⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hf : env.find? (κ str) with
    | none => rw [hf] at hI; cases hI
    | some ci =>
      rw [hf] at hI
      cases ci with
      | indInfo cvT caps => exact ⟨cvT, caps, rfl⟩
      | _ => cases hI
  · cases hf : env.find? (κ ofBA) with
    | none => rw [hf] at hC; cases hC
    | some ci =>
      rw [hf] at hC
      cases ci with
      | ctorInfo cvC np nf =>
        cases ht : cvC.type with
        | forallE d B m1 =>
          cases B with
          | forallE P B' m2 =>
            simp only [ht, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hC
            exact ⟨cvC, P, B', m1, m2, rfl, ht⟩
          | _ => simp [ht] at hC
        | _ => simp [ht] at hC
      | _ => cases hC
  · cases hf : env.findProj? (κ str) 0 with
    | none => rw [hf] at hP; cases hP
    | some e =>
      rw [hf] at hP
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      exact ⟨e, rfl, hP.1, hP.2⟩
  · cases hf : env.find? (κ sch.byteArray.ind) with
    | none => rw [hf] at hB; cases hB
    | some ci =>
      rw [hf] at hB
      simp only [beq_iff_eq] at hB
      exact ⟨ci, rfl, hB⟩

theorem rootFactsStrRes_of_check {p : Program} {env : KEnv} {sch : ExtSchema} {κ : CId → KKey}
    {Sl : List CId} {ann : IxCC.Src.Relevance.Ann} {root : CId} {args : List FoTyExt} {str : CId}
    (h : rootCheckStrResB p env sch κ Sl ann root args str = true) :
    RootFactsStrRes p env sch κ ann (· ∈ Sl) root args str := by
  unfold rootCheckStrResB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hm, ho⟩, hs⟩, hargs⟩ := h
  refine ⟨hm, ?_, ?_, fun t ht => extTypeStored_of_check (hargs t ht)⟩
  · simp only [beq_iff_eq] at ho
    obtain ⟨hl, hr⟩ := ho
    split at hr
    · rename_i r hc
      exact ⟨by simp [hl], r, hc, by simpa using hr⟩
    · cases hr
  · split at hs
    · rename_i ci hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      exact ⟨ci, hf, hs.1, hs.2⟩
    · cases hs

section StrRoot

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **The root's result is related to the kernel application** (`rootSoundExt_coreFaith` up to
its last step, at a `String` result). -/
theorem rootRelV_strFaith {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root str : CId}
    {args : List FoTyExt} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFactsStrRes p env sch κ ann (· ∈ Sl) root args str)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value}
    (hA : FoArgsExt p sch κ args xs es)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    RelV M p κ lpsOf (· ∈ Sl) Ok' v X := by
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  -- δ on the root
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
  obtain ⟨F, Es, hFd, hEs, rfl⟩ := (den_mkAppN es).mp hX
  obtain rfl : F = M.cval (κ root) φ := (den_const0 hfr hlr).mp hFd
  have hargs : ∀ {ts : List FoTyExt} {xs : List Value} {es : List KExpr} {Es : List V},
      FoArgsExt p sch κ ts xs es →
      (∀ t ∈ ts, ExtTypeStored p env sch κ (· ∈ Sl) t) →
      (∀ t ∈ ts, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t) →
      ExtArgsSlotsOk sch κ ts xs →
      DenotesList M.cval env φ ρ es Es →
      RelSlots M p κ lpsOf (· ∈ Sl) Ok' (xs.map .val) Es ∧
        ∀ (E : BVarIdx → V), Fits M.cval env φ E
          (piTele (ts.map fun t => (t.kexpr sch κ, { pw := PropWhen.never }))
            (.const (κ str) [])) Es
          (pushAll Es E) (.const (κ str) []) := by
    intro ts xs es Es hA' hSts hCs hPS' hEs'
    induction hA' generalizing Es with
    | nil => cases hEs'; exact ⟨.nil, fun E => by rw [pushAll_nil]; exact .nil⟩
    | @cons t ts x xs e es hv _ ih =>
      cases hEs' with
      | @cons _ _ Y Ys hY hYs =>
        have htSt := hSts t (List.mem_cons_self ..)
        have htC := hCs t (List.mem_cons_self ..)
        obtain ⟨ih1, ih2⟩ := ih
          (fun t' ht' => hSts t' (List.mem_cons_of_mem _ ht'))
          (fun t' ht' => hCs t' (List.mem_cons_of_mem _ ht'))
          hPS'.2 hYs
        have hRelY : RelV M p κ lpsOf (· ∈ Sl) Ok' x Y :=
          foValExt_relV hL hfaith hN φ ρ htSt htC hv hPS'.1 hY
        obtain ⟨T, hTD, _⟩ := foTyExt_denotes M hL.cval_params φ htSt
        obtain ⟨Y', T', hY'D, hT'D, hY'Mem⟩ := foValExt_denotes M hL.cval_params φ ρ htSt hv
        have hYeq : Y' = Y := Denotes_functional hY'D hY
        have hTeq : T' = T := Denotes_functional hT'D (hTD ρ)
        rw [hYeq, hTeq] at hY'Mem
        refine ⟨.cons (.val hRelY) ih1, fun E => ?_⟩
        have h2 := ih2 (push Y E)
        rw [← pushAll_cons] at h2
        exact .cons (hTD E) hY'Mem (by simpa using h2)
  obtain ⟨hrelEs, hfitEs⟩ := hargs hA hR.argTypes hArgC hPS hEs
  obtain ⟨TT, hTT, hmem⟩ := mem_key M hfr φ ρ
  rw [htr] at hTT
  have hchain : AppChain (M.cval (κ root) φ) Es :=
    appChain_of_fits _ _ hTT hmem (hfitEs ρ) (by
      have := denotesList_length hEs
      have hl := (foArgsExt_length hA).2
      simp; omega) (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  exact hAll.applyAll f (xs.map .val) v _ Es happ hrelf hrelEs hchain

/-- **A `String` result, read through its byte field.** A root stored at `args → String`, run on
arguments read at `args`, returns `v` whose constructor form is `String.ofByteArray b …` (a
string literal is read as its E9 constructor form); `b` reads back at `ByteArray` as `eBA`. Then
every set field 0 of the kernel application denotes is the set `eBA` denotes. Field 0 is the
whole value: a `String`'s only other field is its validity proof, which carries no data. -/
theorem rootSoundStr_bytes {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root str ofBA : CId}
    {args : List FoTyExt} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFactsStrRes p env sch κ ann (· ∈ Sl) root args str)
    (hS : StrResStored env sch κ str ofBA)
    (hBSt : ExtTypeStored p env sch κ (· ∈ Sl) .byteArray)
    (hBC : ExtResCanon p env sch κ lpsOf (· ∈ Sl) .byteArray)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p env sch κ lpsOf (· ∈ Sl) Ok' t)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {ls : Levels} {ps : List Slot}
    {b : Value} {rest : List Value} {eBA : KExpr}
    (hA : FoArgsExt p sch κ args xs es)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hrun : IxCC.Src.run p k root xs = .ok v)
    (hcf : p.ctorForm v = .con ofBA ls ps (b :: rest))
    (hO : FoValExtR p sch κ .byteArray b eBA)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V)
    (hY : Denotes M.cval env φ ρ (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) es)) Y) :
    Denotes M.cval env φ ρ eBA Y := by
  obtain ⟨cvT, caps, hind⟩ := hS.ind
  obtain ⟨cvC, _, _, _, _, hfC, htyC⟩ := hS.ctor
  obtain ⟨entry, hproj, hent, hss⟩ := hS.proj
  obtain ⟨ciB, hfB, hlB⟩ := hS.ba
  cases hY with
  | proj_table ht he =>
    rw [hproj] at ht
    cases ht
    have hrel := relV_ctorForm (rootRelV_strFaith hL hfaith hN hR hAllK hOkR hArgC hA hPS hrun
      φ ρ _ he)
    rw [hcf] at hrel
    cases hrel with
    | @con _ _ _ _ ψ cvC' np nf Ps Fs ρc σc Rc _ _ hfc' hPl hFl _ hFs hFit _ =>
      rw [hfC] at hfc'
      cases hfc'
      cases hFs with
      | @cons _ _ Xb Xs hb _ =>
        have hpc := hL.proj_ctor (κ str) 0 entry cvC 0 2 cvT caps ψ ρc σc Rc Ps (Xb :: Xs) Xb
          hproj (by rw [hent]; exact hfC) hind (by rw [hss]; simp [Level.eval]) hPl hFl hFit (by simp)
        rw [hent] at hpc
        rw [hpc]
        cases Ps with
        | cons _ _ => simp at hPl
        | nil =>
          rw [htyC, List.nil_append] at hFit
          cases hFit with
          | cons hDA hmemA _ =>
            obtain ⟨T, hTD, -⟩ := foTyExt_denotes M hL.cval_params φ hBSt
            have hT : T = M.cval (κ sch.byteArray.ind) φ := (den_const0 hfB hlB).mp (hTD ρ)
            have hXA := (den_const0 hfB hlB).mp hDA
            rw [hXA, hL.cval_params _ _ hfB ψ φ (by simp [hlB]), ← hT] at hmemA
            exact relV_foValExtR_denotes hL hN φ ρ hBSt hBC hO hb (hTD ρ) hmemA
  | proj_fst ht _ =>
    rw [hproj] at ht
    cases ht

end StrRoot

/-- info: 'IxCC.Grounding.rootSoundStr_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundStr_bytes

end IxCC.Grounding
