import IxCCGrounding.StrRoot
import IxCCGrounding.StoredEnv

/-!
# A `String` result is determined by its byte field (`IxCCGrounding.StrUtf8`)

`String.ofByteArray (b : ByteArray) (h : ByteArray.IsValidUTF8 b) : String` has a proof as its
second field. In the set model a proof is the point `pt`: the field's type `IsValidUTF8 b`
denotes a member of `univ 0`, being a constant stored at `ByteArray → Prop` applied to `b`, and
every member of a member of `univ 0` is `pt` (`eq_pt_of_mem_univZero`). So a `String` value is
`String.ofByteArray` applied to its byte field and `pt`: the byte field determines it.

* `StrUtf8Stored`: the constructor `ofBA` has no level parameters, no parameters and two fields,
  the first of type `ByteArray` and the second of type `kv (bvar 0)`, where the constant `kv` has
  no level parameters and is stored at `ByteArray → Prop`.
* `strUtf8StoredB`, `strUtf8Stored_of_check`: the decision and its soundness.
* `rootSoundStr_call`: under the hypotheses of `rootSoundStr_bytes` and `StrUtf8Stored`, whatever
  the kernel application of the root denotes is `String.ofByteArray` applied to a denotation of
  `eBA` and to `pt`.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width)

universe w

/-- The constant `kv` is stored without level parameters at `ByteArray → Prop`. -/
def Utf8PropStored (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (kv : KKey) : Prop :=
  ∃ (civ : ConstantInfo .anon) (mv : BinderMeta), env.find? kv = some civ ∧
    civ.toConstantVal.levelParams = [] ∧
    civ.toConstantVal.type = .forallE (.const (κ sch.byteArray.ind) []) (.sort .zero) mv

/-- The stored facts that make a `String` value a function of its byte field: `ofBA` has no level
parameters, no parameters and two fields, of types `ByteArray` and `kv (bvar 0)`, with `kv` a
predicate on `ByteArray` (`Utf8PropStored`). -/
structure StrUtf8Stored (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (ofBA : CId) :
    Prop where
  ctor : ∃ (cvC : ConstantVal .anon) (kv : KKey) (B : KExpr) (m1 m2 : BinderMeta),
    env.find? (κ ofBA) = some (.ctorInfo cvC 0 2) ∧ cvC.levelParams = [] ∧
    cvC.type = .forallE (.const (κ sch.byteArray.ind) [])
      (.forallE (.app (.const kv []) (.bvar 0)) B m2) m1 ∧
    Utf8PropStored env sch κ kv

/-- `Utf8PropStored`, decided. -/
def utf8PropStoredB (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (kv : KKey) : Bool :=
  match env.find? kv with
  | some civ =>
    civ.toConstantVal.levelParams == [] &&
    match civ.toConstantVal.type with
    | .forallE d s _ => decide (d = .const (κ sch.byteArray.ind) []) && decide (s = .sort .zero)
    | _ => false
  | none => false

/-- `StrUtf8Stored`, decided. -/
def strUtf8StoredB (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (ofBA : CId) : Bool :=
  match env.find? (κ ofBA) with
  | some (.ctorInfo cvC np nf) =>
    np == 0 && nf == 2 && cvC.levelParams == [] &&
    match cvC.type with
    | .forallE d (.forallE P _ _) _ =>
      decide (d = .const (κ sch.byteArray.ind) []) &&
      match P with
      | .app (.const kv us) a => decide (us = []) && decide (a = .bvar 0) &&
          utf8PropStoredB env sch κ kv
      | _ => false
    | _ => false
  | _ => false

theorem utf8PropStored_of_check {env : KEnv} {sch : ExtSchema} {κ : CId → KKey} {kv : KKey}
    (h : utf8PropStoredB env sch κ kv = true) : Utf8PropStored env sch κ kv := by
  unfold utf8PropStoredB at h
  cases hf : env.find? kv with
  | none => rw [hf] at h; cases h
  | some civ =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, ht⟩ := h
    cases hty : civ.toConstantVal.type with
    | forallE d s mv =>
      rw [hty] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨civ, mv, hf, hl, hty⟩
    | _ => rw [hty] at ht; cases ht

/-- **Soundness of `strUtf8StoredB`**. -/
theorem strUtf8Stored_of_check {env : KEnv} {sch : ExtSchema} {κ : CId → KKey} {ofBA : CId}
    (h : strUtf8StoredB env sch κ ofBA = true) : StrUtf8Stored env sch κ ofBA := by
  unfold strUtf8StoredB at h
  cases hf : env.find? (κ ofBA) with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    cases ci with
    | ctorInfo cvC np nf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, ht⟩ := h
      cases hty : cvC.type with
      | forallE d B0 m1 =>
        rw [hty] at ht
        cases B0 with
        | forallE P B m2 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          obtain ⟨rfl, hP⟩ := ht
          cases P with
          | app f a =>
            cases f with
            | const kv us =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
              obtain ⟨⟨rfl, rfl⟩, hk⟩ := hP
              exact ⟨⟨cvC, kv, B, m1, m2, hf, hl, hty, utf8PropStored_of_check hk⟩⟩
            | _ => cases hP
          | _ => cases hP
        | _ => cases ht
      | _ => rw [hty] at ht; cases ht
    | _ => cases h

section StrUtf8

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **A proof field of type `kv b` is `pt`**: with `kv` stored at `ByteArray → Prop` and `b` a
member of what `ByteArray` denotes, every member of what `kv b` denotes is `pt`. -/
theorem utf8_field_pt {M : Model V env} {sch : ExtSchema} {κ : CId → KKey} {kv : KKey}
    (hU : Utf8PropStored env sch κ kv) {ψ : LevelParam → Nat} {ρ : BVarIdx → V} {b XP h : V}
    (hb : b ∈ˢ M.cval (κ sch.byteArray.ind) ψ)
    (hfB : ∃ ci : ConstantInfo .anon, env.find? (κ sch.byteArray.ind) = some ci ∧
      ci.toConstantVal.levelParams = [])
    (hDP : Denotes M.cval env ψ (push b ρ) (.app (.const kv []) (.bvar 0)) XP)
    (hh : h ∈ˢ XP) : h = pt := by
  obtain ⟨civ, mv, hfv, hlv, htyv⟩ := hU
  obtain ⟨ciB, hfB', hlB⟩ := hfB
  obtain ⟨F, A0, hF, hA0, hXP⟩ := den_app.mp hDP
  rw [(den_const0 hfv hlv).mp hF, den_bvar.mp hA0] at hXP
  obtain ⟨Tv, hTv, hmv⟩ := M.mem civ (mem_of_find hfv) ψ ρ
  rw [name_of_find hfv] at hmv
  rw [htyv] at hTv
  obtain ⟨Ad, Bf, hAd, hBf, hP0, rfl⟩ := den_pi.mp hTv
  rw [(den_const0 hfB' hlB).mp hAd] at hBf hP0 hmv
  have happ := app_mem_piR hmv hb (fun h0 x hx => by rw [← univ_zero]; exact hP0 h0 x hx)
  have hBb : Bf b = univ 0 := by
    rw [den_sort.mp (hBf b hb)]
    rfl
  rw [hBb, univ_zero] at happ
  subst hXP
  exact eq_pt_of_mem_univZero happ (by simpa [push] using hh)

/-- **The call's meaning is determined by its byte field**: under the hypotheses of
`rootSoundStr_bytes`, with `String.ofByteArray`'s second field a proof of a predicate on
`ByteArray` (`StrUtf8Stored`), whatever the kernel application of the root denotes is
`String.ofByteArray` applied to a denotation of `eBA` and to `pt`. -/
theorem rootSoundStr_call {M : Model V env} (hL : LawsCore M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root str ofBA : CId}
    {args : List FoTyExt} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFactsStrRes p env sch κ ann (· ∈ Sl) root args str)
    (hS : StrResStored env sch κ str ofBA)
    (hU : StrUtf8Stored env sch κ ofBA)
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
    (hY : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) Y) :
    ∃ Xb, Denotes M.cval env φ ρ eBA Xb ∧ Y = app (app (M.cval (κ ofBA) φ) Xb) pt := by
  obtain ⟨cvC, kv, B, m1, m2, hfC, hlC, htyC, hkv⟩ := hU.ctor
  obtain ⟨ciB, hfB, hlB⟩ := hS.ba
  have hrel := relV_ctorForm (rootRelV_strFaith hL hfaith hN hR hAllK hOkR hArgC hA hPS hrun
    φ ρ Y hY)
  rw [hcf] at hrel
  cases hrel with
  | @con _ _ _ _ ψ cvC' np nf Ps Fs ρc σc Rc _ _ hfc' hPl hFl _ hFs hFit _ =>
    rw [hfC] at hfc'
    cases hfc'
    cases Ps with
    | cons _ _ => simp at hPl
    | nil =>
      cases hFs with
      | @cons _ _ Xb Xs hb _ =>
        rw [htyC, List.nil_append] at hFit
        cases hFit with
        | cons hDA hmemA hFit2 =>
          cases Xs with
          | nil => simp at hFl
          | cons Xh Xs' =>
            cases Xs' with
            | cons _ _ => simp at hFl
            | nil =>
              cases hFit2 with
              | cons hDP hmemP _ =>
                have hXA := (den_const0 hfB hlB).mp hDA
                rw [hXA] at hmemA
                have hpt := utf8_field_pt hkv hmemA ⟨ciB, hfB, hlB⟩ hDP hmemP
                obtain ⟨T, hTD, -⟩ := foTyExt_denotes M hL.cval_params φ hBSt
                have hT : T = M.cval (κ sch.byteArray.ind) φ := (den_const0 hfB hlB).mp (hTD ρ)
                rw [hL.cval_params _ _ hfB ψ φ (by simp [hlB]), ← hT] at hmemA
                refine ⟨Xb, relV_foValExtR_denotes hL hN φ ρ hBSt hBC hO hb (hTD ρ) hmemA, ?_⟩
                rw [hpt, hL.cval_params _ _ hfC ψ φ (fun q hq => absurd hq (by
                  rw [show (ConstantInfo.ctorInfo cvC 0 2 : ConstantInfo .anon).toConstantVal = cvC
                    from rfl, hlC]; simp))]
                rfl

end StrUtf8

/-- info: 'IxCC.Grounding.strUtf8Stored_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strUtf8Stored_of_check

/-- info: 'IxCC.Grounding.rootSoundStr_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundStr_call

end IxCC.Grounding
