import IxCCGrounding.PcProp

/-!
# `Lit.str` denotation and the literal-admitting correspondence check (`IxCCGrounding.StrLit`, G4)

1. **`StrBasis` & `strBasisB`**: the 7 string-literal role constants (`String`, `String.ofList`,
   `List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat`) plus `NatBasis` are stored with the exact
   types checked by `Ix.Kernel.strLitSupported`.
2. **Model denotation (`str_den`)**: in every `Ix.Kernel.Model V env` satisfying `StrBasis env`,
   `.lit (.strVal s)` denotes `strSet M φ s` (the constructor form `String.ofList [Char.ofNat c₀, …]`).
   Its parts lie in their types (`char_mem`, `char_mem_univ1`, `strList_mem`), which
   `str_denotes_inj` reads.
3. **Literal-admitting correspondence (`corrStrSB`, `eqnCorrStrB`, `valueCorrStrB`)**: `corrSB`
   widened to admit `.strLit s ↔ .lit (.strVal s)` into `TermCorrS.strLit`; the BigNat families
   check their `eqnCorr` and `valueCorr` conjuncts with it.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Result)

universe w

/-! ## `StrBasis`: the stored string-literal basis -/

/-- The kernel environment stores the `Nat` basis and the 7 string-literal role constants
(`String`, `String.ofList`, `List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat`) at the shapes
checked by `Ix.Kernel.strLitSupported`. -/
structure StrBasis (env : KEnv) : Prop where
  nat : NatBasis env
  string : ∃ ci : ConstantInfo .anon, env.find? stringName = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero)
  char : ∃ ci : ConstantInfo .anon, env.find? charName = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero)
  charOfNat : ∃ (ci : ConstantInfo .anon) (mb : BinderMeta),
    env.find? charOfNatName = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .forallE (.const natName []) (.const charName []) mb
  list : ∃ (ci : ConstantInfo .anon) (p : LevelParam) (mb : BinderMeta),
    env.find? listName = some ci ∧ ci.toConstantVal.levelParams = [p] ∧
    ci.toConstantVal.type = .forallE (.sort (.succ (.param p))) (.sort (.succ (.param p))) mb
  listNil : ∃ (ci : ConstantInfo .anon) (p : LevelParam) (mb : BinderMeta),
    env.find? listNilName = some ci ∧ ci.toConstantVal.levelParams = [p] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param p))) (.app (.const listName [.param p]) (.bvar 0)) mb
  listCons : ∃ (ci : ConstantInfo .anon) (p : LevelParam) (mb1 mb2 mb3 : BinderMeta),
    env.find? listConsName = some ci ∧ ci.toConstantVal.levelParams = [p] ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param p)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const listName [.param p]) (.bvar 1))
            (.app (.const listName [.param p]) (.bvar 2)) mb3) mb2) mb1
  stringOfList : ∃ (ci : ConstantInfo .anon) (mb : BinderMeta),
    env.find? stringOfListName = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type =
      .forallE (.app (.const listName [.zero]) (.const charName [])) (.const stringName []) mb

/-- Decidable check for `StrBasis env`: `natBasisB` plus the kernel's `strLitSupported`. -/
def strBasisB (env : KEnv) : Bool :=
  natBasisB env && strLitSupported env

/-- **`strBasisB` is sound.** -/
theorem strBasis_of_check {env : KEnv} (h : strBasisB env = true) : StrBasis env := by
  simp only [strBasisB, strLitSupported, Bool.and_eq_true] at h
  obtain ⟨hNat, ⟨⟨⟨⟨⟨⟨⟨_, hStr⟩, hSOL⟩, hList⟩, hNil⟩, hCons⟩, hChar⟩, hCON⟩⟩ := h
  refine ⟨natBasis_of hNat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hf : env.find? stringName with
    | none => simp [stringTyOk, hf] at hStr
    | some ci =>
      simp only [stringTyOk, hf, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hStr
      exact ⟨ci, rfl, hStr.1, hStr.2⟩
  · cases hf : env.find? charName with
    | none => simp [charTyOk, hf] at hChar
    | some ci =>
      simp only [charTyOk, hf, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hChar
      exact ⟨ci, rfl, hChar.1, hChar.2⟩
  · cases hf : env.find? charOfNatName with
    | none => simp [charOfNatTyOk, hf] at hCON
    | some ci =>
      simp only [charOfNatTyOk, hf, Bool.and_eq_true, List.isEmpty_iff] at hCON
      obtain ⟨hlp, hty⟩ := hCON
      cases ht : ci.toConstantVal.type with
      | forallE d b mb =>
        rw [ht] at hty
        cases d with
        | const c1 us1 =>
          cases us1 with
          | nil =>
            cases b with
            | const c2 us2 =>
              cases us2 with
              | nil =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hty
                exact ⟨ci, mb, rfl, hlp, by rw [ht, hty.1, hty.2]⟩
              | cons _ _ => simp at hty
            | _ => simp at hty
          | cons _ _ => simp at hty
        | _ => simp at hty
      | _ => rw [ht] at hty; simp at hty
  · cases hf : env.find? listName with
    | none => simp [listTyOk, hf] at hList
    | some ci =>
      simp only [listTyOk, hf] at hList
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hList; cases hList
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hList; cases hList
        | nil =>
          rw [hlp] at hList
          cases ht : ci.toConstantVal.type with
          | forallE d b mb =>
            rw [ht] at hList
            cases d with
            | sort u1 =>
              cases b with
              | sort u2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hList
                exact ⟨ci, p, mb, rfl, hlp, by rw [ht, hList.1, hList.2]⟩
              | _ => simp at hList
            | _ => simp at hList
          | _ => rw [ht] at hList; cases hList
  · cases hf : env.find? listNilName with
    | none => simp [listNilTyOk, hf] at hNil
    | some ci =>
      simp only [listNilTyOk, hf] at hNil
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hNil; cases hNil
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hNil; cases hNil
        | nil =>
          rw [hlp] at hNil
          cases ht : ci.toConstantVal.type with
          | forallE d b mb =>
            rw [ht] at hNil
            cases d with
            | sort u1 =>
              cases b with
              | app f a =>
                cases f with
                | const l1 us1 =>
                  cases a with
                  | bvar i =>
                    cases i with
                    | zero =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hNil
                      exact ⟨ci, p, mb, rfl, hlp, by rw [ht, hNil.1.1, hNil.1.2, hNil.2]⟩
                    | succ _ => simp at hNil
                  | _ => simp at hNil
                | _ => simp at hNil
              | _ => simp at hNil
            | _ => simp at hNil
          | _ => rw [ht] at hNil; cases hNil
  · cases hf : env.find? listConsName with
    | none => simp [listConsTyOk, hf] at hCons
    | some ci =>
      simp only [listConsTyOk, hf] at hCons
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hCons; cases hCons
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hCons; cases hCons
        | nil =>
          rw [hlp] at hCons
          cases ht : ci.toConstantVal.type with
          | forallE d1 b1 mb1 =>
            rw [ht] at hCons
            cases d1 with
            | sort u1 =>
              cases b1 with
              | forallE d2 b2 mb2 =>
                cases d2 with
                | bvar i0 =>
                  cases i0 with
                  | zero =>
                    cases b2 with
                    | forallE d3 b3 mb3 =>
                      cases d3 with
                      | app f1 a1 =>
                        cases f1 with
                        | const l1 us1 =>
                          cases a1 with
                          | bvar i1 =>
                            cases i1 with
                            | zero => simp at hCons
                            | succ i1' =>
                              cases i1' with
                              | zero =>
                                cases b3 with
                                | app f2 a2 =>
                                  cases f2 with
                                  | const l2 us2 =>
                                    cases a2 with
                                    | bvar i2 =>
                                      cases i2 with
                                      | zero => simp at hCons
                                      | succ i2' =>
                                        cases i2' with
                                        | zero => simp at hCons
                                        | succ i2'' =>
                                          cases i2'' with
                                          | zero =>
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hCons
                                            obtain ⟨⟨⟨⟨hu1, hl1⟩, hl2⟩, hus1⟩, hus2⟩ := hCons
                                            exact ⟨ci, p, mb1, mb2, mb3, rfl, hlp, by
                                              rw [ht, hu1, hl1, hl2, hus1, hus2]⟩
                                          | succ _ => simp at hCons
                                    | _ => simp at hCons
                                  | _ => simp at hCons
                                | _ => simp at hCons
                              | succ _ => simp at hCons
                          | _ => simp at hCons
                        | _ => simp at hCons
                      | _ => simp at hCons
                    | _ => simp at hCons
                  | succ _ => simp at hCons
                | _ => simp at hCons
              | _ => simp at hCons
            | _ => simp at hCons
          | _ => rw [ht] at hCons; cases hCons
  · cases hf : env.find? stringOfListName with
    | none => simp [stringOfListTyOk, hf] at hSOL
    | some ci =>
      simp only [stringOfListTyOk, hf, Bool.and_eq_true, List.isEmpty_iff] at hSOL
      obtain ⟨hlp, hty⟩ := hSOL
      cases ht : ci.toConstantVal.type with
      | forallE d b mb =>
        rw [ht] at hty
        cases d with
        | app f a =>
          cases f with
          | const l1 us1 =>
            cases a with
            | const c1 us2 =>
              cases us2 with
              | nil =>
                cases b with
                | const c2 us3 =>
                  cases us3 with
                  | nil =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hty
                    obtain ⟨⟨⟨hl1, hus1⟩, hc1⟩, hc2⟩ := hty
                    exact ⟨ci, mb, rfl, hlp, by rw [ht, hl1, hus1, hc1, hc2]⟩
                  | cons _ _ => simp at hty
                | _ => simp at hty
              | cons _ _ => simp at hty
            | _ => simp at hty
          | _ => simp at hty
        | _ => simp at hty
      | _ => rw [ht] at hty; simp at hty

/-! ## Model denotation and membership for `Lit.str` -/

/-- Recursive expression form of the character list in `strLitToConstructor`. -/
def strListE : List Char → KExpr
  | [] => .app (.const listNilName [.zero]) (.const charName [])
  | c :: cs =>
    .app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (.lit (.natVal c.toNat))))
      (strListE cs)

theorem strListE_foldr : ∀ cs : List Char,
    cs.foldr
      (fun c (e : KExpr) =>
        .app (.app (.app (.const listConsName [.zero]) (.const charName []))
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e)
      (.app (.const listNilName [.zero]) (.const charName [])) = strListE cs
  | [] => rfl
  | c :: cs => by rw [List.foldr_cons, strListE_foldr cs, strListE]

theorem strLitToConstructor_eq_strListE (s : String) :
    (strLitToConstructor (md := .anon)) s =
      .app (.const stringOfListName []) (strListE s.toList) := by
  unfold strLitToConstructor
  rw [strListE_foldr s.toList]

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- The model element of a character `c : Char` (`Char.ofNat (lit c.toNat)`). -/
noncomputable def charSet (M : Model V env) (φ : LevelParam → Nat) (c : Char) : V :=
  app (M.cval charOfNatName φ) (litSet M φ c.toNat)

/-- The model element of a character list (`List.nil Char` / `List.cons Char (charSet c) ...`). -/
noncomputable def strListSet (M : Model V env) (φ : LevelParam → Nat) : List Char → V
  | [] => app (M.cval listNilName (fun _ => 0)) (M.cval charName φ)
  | c :: cs =>
    app (app (app (M.cval listConsName (fun _ => 0)) (M.cval charName φ))
      (charSet M φ c)) (strListSet M φ cs)

/-- The model element of a string literal (`String.ofList (strListSet s.toList)`). -/
noncomputable def strSet (M : Model V env) (φ : LevelParam → Nat) (s : String) : V :=
  app (M.cval stringOfListName φ) (strListSet M φ s.toList)

/-- A constant with a single level parameter `[p]`, instantiated at `[.zero]`, denotes
`M.cval n (fun _ => 0)` (by `CvalParams`). -/
theorem den_const_zero1 {M : Model V env} (hcv : CvalParams M) {φ : LevelParam → Nat}
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {p : LevelParam} {X : V}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [p]) :
    Denotes M.cval env φ ρ (.const n [.zero]) X ↔ X = M.cval n (fun _ => 0) := by
  have heq : M.cval n (Level.substFn φ [p] [.zero]) = M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun q hq => by
      rw [hl, List.mem_singleton] at hq
      subst hq
      simp [Level.substFn, Level.eval]
  constructor
  · intro h
    cases h with
    | const hf' _ =>
      rw [hf] at hf'; cases hf'
      rw [hl]
      exact heq
  · rintro rfl
    rw [← heq]
    have h' := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (us := [.zero])
      hf (by rw [hl]; rfl)
    rwa [hl] at h'

theorem char_den (M : Model V env) (hS : StrBasis env) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) (c : Char) (X : V) :
    Denotes M.cval env φ ρ (.app (.const charOfNatName []) (.lit (.natVal c.toNat))) X ↔
      X = charSet M φ c := by
  obtain ⟨ci, _, hf, hlp, _⟩ := hS.charOfNat
  have hF := natFacts M hS.nat φ
  rw [den_app]
  constructor
  · rintro ⟨F, A, hF', hA', rfl⟩
    rw [(den_const0 hf hlp).mp hF', (lit_den M hF ρ c.toNat A).mp hA']
    rfl
  · rintro rfl
    exact ⟨_, _, (den_const0 hf hlp).mpr rfl, (lit_den M hF ρ c.toNat _).mpr rfl, rfl⟩

theorem strList_den (M : Model V env) (hcv : CvalParams M) (hS : StrBasis env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∀ (cs : List Char) (X : V),
      Denotes M.cval env φ ρ (strListE cs) X ↔ X = strListSet M φ cs
  | [], X => by
    obtain ⟨ciN, pN, _, hfN, hlpN, _⟩ := hS.listNil
    obtain ⟨ciC, hfC, hlpC, _⟩ := hS.char
    simp only [strListE, strListSet, den_app]
    constructor
    · rintro ⟨F, A, hF, hA, rfl⟩
      rw [(den_const_zero1 hcv hfN hlpN).mp hF, (den_const0 hfC hlpC).mp hA]
    · rintro rfl
      exact ⟨_, _, (den_const_zero1 hcv hfN hlpN).mpr rfl, (den_const0 hfC hlpC).mpr rfl, rfl⟩
  | c :: cs, X => by
    obtain ⟨ciK, pK, _, _, _, hfK, hlpK, _⟩ := hS.listCons
    obtain ⟨ciC, hfC, hlpC, _⟩ := hS.char
    rw [strListE, strListSet]
    constructor
    · intro h
      obtain ⟨F3, A3, hF3, hA3, rfl⟩ := den_app.mp h
      obtain ⟨F2, A2, hF2, hA2, rfl⟩ := den_app.mp hF3
      obtain ⟨F1, A1, hF1, hA1, rfl⟩ := den_app.mp hF2
      rw [(den_const_zero1 hcv hfK hlpK).mp hF1, (den_const0 hfC hlpC).mp hA1,
        (char_den M hS φ ρ c A2).mp hA2, (strList_den M hcv hS φ ρ cs A3).mp hA3]
    · rintro rfl
      exact .app (.app (.app ((den_const_zero1 hcv hfK hlpK).mpr rfl)
        ((den_const0 hfC hlpC).mpr rfl)) ((char_den M hS φ ρ c _).mpr rfl))
        ((strList_den M hcv hS φ ρ cs _).mpr rfl)

/-- **A `String` literal denotes `strSet M φ s`** in every `Ix.Kernel.Model` satisfying
`StrBasis env`, in every variable environment `ρ`. -/
theorem str_den (M : Model V env) (hcv : CvalParams M) (hS : StrBasis env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (s : String) (X : V) :
    Denotes M.cval env φ ρ (.lit (.strVal s)) X ↔ X = strSet M φ s := by
  obtain ⟨ciS, _, hfS, hlpS, _⟩ := hS.stringOfList
  constructor
  · intro h
    cases h with
    | strLit h' =>
      rw [strLitToConstructor_eq_strListE, den_app] at h'
      obtain ⟨F, A, hF, hA, rfl⟩ := h'
      rw [(den_const0 hfS hlpS).mp hF, (strList_den M hcv hS φ ρ s.toList A).mp hA]
      rfl
  · rintro rfl
    refine .strLit ?_
    rw [strLitToConstructor_eq_strListE]
    exact .app ((den_const0 hfS hlpS).mpr rfl) ((strList_den M hcv hS φ ρ s.toList _).mpr rfl)

/-- Every character element lies in `Char`. -/
theorem char_mem (M : Model V env) (hS : StrBasis env) (φ : LevelParam → Nat) (c : Char) :
    charSet M φ c ∈ˢ M.cval charName φ := by
  obtain ⟨ci, mb, hf, _, hty⟩ := hS.charOfNat
  obtain ⟨ciC, hfC, hlpC, _⟩ := hS.char
  have hF := natFacts M hS.nat φ
  obtain ⟨T, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
  rw [hty] at hT
  obtain ⟨B, hB, hmem⟩ :=
    app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF c.toNat)
  rwa [(den_const0 hfC hlpC).mp hB] at hmem

/-- `Char` lies in `univ 1` (`Type 0`). -/
theorem char_mem_univ1 (M : Model V env) (hS : StrBasis env) (φ : LevelParam → Nat) :
    M.cval charName φ ∈ˢ (univ 1 : V) := by
  obtain ⟨ciC, hfC, _, htyC⟩ := hS.char
  obtain ⟨T, hT, hm⟩ := mem_key M hfC φ (fun _ => empty)
  rw [htyC] at hT
  have hTe := den_sort.mp hT
  simpa [Level.eval] using hTe ▸ hm

/-- Every character-list element lies in `List.{0} Char`. -/
theorem strList_mem (M : Model V env) (hcv : CvalParams M) (hS : StrBasis env)
    (φ : LevelParam → Nat) :
    ∀ cs : List Char,
      strListSet M φ cs ∈ˢ app (M.cval listName (fun _ => 0)) (M.cval charName φ)
  | [] => by
    obtain ⟨ciN, pN, mbN, hfN, hlpN, htyN⟩ := hS.listNil
    obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hS.list
    have hChar1 := char_mem_univ1 M hS φ
    obtain ⟨T, hT, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hT
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.sort (.succ (.param pN))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hT hU hm hChar1
    rw [den_app] at hB
    obtain ⟨FL, AL, hFL, hAL, rfl⟩ := hB
    have hFLe : FL = M.cval listName (fun _ => 0) := by
      cases hFL with
      | const hfL' _ =>
        rw [hfL] at hfL'; cases hfL'
        exact hcv listName ciL hfL _ _ fun q hq => by
          rw [hlpL, List.mem_singleton] at hq; subst hq
          rw [hlpL]; simp [Level.substFn, Level.eval]
    have hALe : AL = M.cval charName φ := den_bvar.mp hAL
    rw [hFLe, hALe] at hmem
    exact hmem
  | c :: cs => by
    obtain ⟨ciK, pK, mb1, mb2, mb3, hfK, hlpK, htyK⟩ := hS.listCons
    obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hS.list
    have hChar1 := char_mem_univ1 M hS φ
    have hcm := char_mem M hS φ c
    have hcsm := strList_mem M hcv hS φ cs
    obtain ⟨T, hT, hm⟩ := mem_key M hfK (fun _ => 0) (fun _ => empty)
    rw [htyK] at hT
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.sort (.succ (.param pK))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hChar1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hcm
    have hListChar : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = M.cval charName φ →
        Denotes M.cval env (fun _ => 0) ρ' (.app (.const listName [.param pK]) (.bvar i))
          (app (M.cval listName (fun _ => 0)) (M.cval charName φ)) := by
      intro i ρ' hi
      refine .app ?_ (den_bvar.mpr hi.symm)
      have hconst := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ')
        (us := [.param pK]) hfL (by rw [hlpL]; rfl)
      have heq : M.cval listName (Level.substFn (fun _ => 0) ciL.toConstantVal.levelParams [.param pK]) =
          M.cval listName (fun _ => 0) :=
        hcv listName ciL hfL _ _ fun q hq => by
          rw [hlpL, List.mem_singleton] at hq; subst hq
          rw [hlpL]; simp [Level.substFn, Level.eval]
      rwa [heq] at hconst
    obtain ⟨B3, hB3, hm3⟩ :=
      app_mem_den_pi hB2 (hListChar 1 _ rfl) hm2 hcsm
    have hB3e := Denotes_functional hB3 (hListChar 2 _ rfl)
    rw [hB3e] at hm3
    exact hm3

end Sem

/-! ## String-admitting correspondence check (`corrStrSB`) -/

/-- `corrSB` widened to admit string literals `.strLit s ↔ .lit (.strVal s)` (without changing
`corrSB` itself, preserving all existing decline-corpus test assertions). -/
def corrStrSB (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Bool
  | σ, .var i, e => match σ[i]? with | some (some e') => decide (e' = e) | _ => false
  | _, .sort u, .sort l => univCorrB lps u l
  | _, .const c us, .const k ls =>
    decide (k = κ c) && us.length == ls.length && (us.zip ls).all fun (u, l) => univCorrB lps u l
  | σ, .app f a _ _, .app f' a' => corrStrSB κ lps σ f f' && corrStrSB κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ => corrStrSB κ lps σ d d' && corrStrSB κ lps (liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ => corrStrSB κ lps σ d d' && corrStrSB κ lps (liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' => decide (k = κ s) && i == j && corrStrSB κ lps σ x x'
  | _, .natLit n, .lit (.natVal m) => n == m
  | _, .strLit s, .lit (.strVal s') => s == s'
  | σ, .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' =>
      (if subAt0B v' e then corrStrSB κ lps σ v v'
        else if cloShapeB b e v' then
          corrStrSB κ lps (σ.map (·.map (Expr.liftLooseBVars 1 0))) v (v'.liftLooseBVars 1 0)
        else
          match witSite? b e with
          | some (Δ, cp) => corrStrSB κ lps (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) v cp
          | none => false) &&
        corrStrSB κ lps (some v' :: σ) b e
    | none => corrStrSB κ lps (none :: σ) b e
  | _, _, _ => false

/-- **`corrStrSB` is sound** for `TermCorrS` (including `.strLit`). -/
theorem termCorrS_of_corrStrSB {κ : CId → KKey} {lps : List Nat} :
    ∀ (σ : Sig) (t : Term) (e : KExpr), corrStrSB κ lps σ t e = true → TermCorrS κ lps σ t e := by
  intro σ t
  induction t generalizing σ with
  | var i =>
    intro e h
    simp only [corrStrSB] at h
    split at h
    · rename_i e' he
      simp only [decide_eq_true_eq] at h
      subst h
      exact .var he
    · cases h
  | sort u =>
    intro e h; cases e <;> simp [corrStrSB] at h; exact .sort (univCorr_of_check _ _ h)
  | const c us =>
    intro e h
    cases e <;> simp only [corrStrSB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
    refine .const hlen fun i u l hu hl => univCorr_of_check _ _ ?_
    exact hall (u, l) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hu, hl⟩))
  | app f a m r ihf iha =>
    intro e h; cases e <;> simp [corrStrSB] at h; exact .app (ihf _ _ h.1) (iha _ _ h.2)
  | lam b d body ihd ihb =>
    intro e h; cases e <;> simp [corrStrSB] at h; exact .lam (ihd _ _ h.1) (ihb _ _ h.2)
  | pi b d c ihd ihc =>
    intro e h; cases e <;> simp [corrStrSB] at h; exact .pi (ihd _ _ h.1) (ihc _ _ h.2)
  | letE nonDep m r ty v b _ ihv ihb =>
    intro e h
    simp only [corrStrSB] at h
    split at h
    · rename_i v' hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, hb⟩ := h
      cases hsub : subAt0B v' e
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hv
        cases hcs : cloShapeB b e v'
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hv
          cases hws : witSite? b e with
          | none => rw [hws] at hv; cases hv
          | some p =>
            simp only [hws] at hv
            obtain ⟨Δ, cp⟩ := p
            obtain ⟨v1, hz1, _, _, hcp, _, _⟩ := witSite?_spec hws
            rw [hz] at hz1
            cases hz1
            subst hcp
            exact .letWit hz hws (ihv _ _ hv) (ihb _ _ hb)
        · simp only [hcs, ↓reduceIte] at hv
          cases b with
          | lam bz d body =>
            cases e with
            | lam A b' mb =>
              simp only [cloShapeB] at hcs
              exact .letClo hz hsub hcs (ihv _ _ hv) (ihb _ _ hb)
            | _ => simp [cloShapeB] at hcs
          | _ => simp [cloShapeB] at hcs
      · simp only [hsub, ↓reduceIte] at hv
        exact .letLive hz hsub (ihv _ _ hv) (ihb _ _ hb)
    · rename_i hz
      exact .letDead hz (ihb _ _ h)
  | proj s i x ih =>
    intro e h
    cases e <;> simp only [corrStrSB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := h
    exact .proj (ih _ _ hx)
  | natLit n =>
    intro e h
    cases e with
    | lit l => cases l <;> simp [corrStrSB] at h; subst h; exact .natLit
    | _ => simp [corrStrSB] at h
  | strLit s =>
    intro e h
    cases e with
    | lit l => cases l <;> simp [corrStrSB] at h; subst h; exact .strLit
    | _ => simp [corrStrSB] at h

def eqnCorrStrB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (c : CId) :
    Bool :=
  match p.table.resolveOf c with
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => corrStrSB κ (lpsOf c) [] body d.body
    | none => false
  | _ => true

def valueCorrStrB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (c : CId) :
    Bool :=
  match p.table.resolveOf c, p.decl? c, env.find? (κ c) with
  | none, some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
    corrStrSB κ (lpsOf c) [] v val
  | _, _, _ => true

end IxCC.Grounding
