module

public import IxCK.Kernel.Model.Inductives.WrapSwap
public import IxCK.Kernel.Model.Inductives.RecStored
public import IxCK.Kernel.Model.Inductives.DeclBlock
public import IxCK.Kernel.Semantics.Inductives.LeanRecEqSound
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
import IxCK.Kernel.Verify.Inductives.RecStage
import IxCK.Kernel.Verify.Inductives.BlockWF
import IxCK.Kernel.Verify.Inductives.SumRec
import IxCK.Kernel.Verify.InstSpine
import IxCK.Kernel.Verify.Inductives.NestedRuleSyn

public section

/-!
# The stored recursor family, in place of the generated one

The recursors' stage (`BlockRecStagedT`) gives a model of the environment holding the block's
generated recursor family. The installer conses, at each position, the stored recursor checked
against the generated one (`checkStoredRecs`): a recursor at the same name and level parameters
whose type and right-hand sides `leanRecEq` built from the generated ones (`LeanBuilt`), with the
generated rules' constructors and counts; at a member major every rule fires plain, at an outside
major every rule fires as the built type reads, which is as the generated type reads. `recSwapStage` gives the same four facts at the
environment holding that family, with the same leaves:

* position by position the two environments' constants are equal or a replaced recursor
  (`RecSwapPos`, `forall₂_consBlockRecsT`);
* the replaced types and right-hand sides read to `AW`-relatives of the generated readings
  (`wrapRel_read`), so the model crosses by `EnvModelM.swapWrap`;
* the replaced recursors are well formed where the generated ones are (`envWF_of_swapPos`), their
  rules' constructors stored as the generated rules' are (`recCtorsStored_of_swapPos`), and they
  mention no projection slot the generated ones do not (`noProjEnv_of_swapPos`).
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal RecRule BlockShape
  TargetMajor)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The rules of a member-major recursor -/

/-- A firing rule `sumRules` builds is plain, at a constructor and a right-hand side of the same
position. -/
theorem sumRules_plain_of_fire {f : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} {ctors : List (ConstantVal md × Nat)}
    {rhss : List (Expr md)} {rl : RecRule md}
    (hrl : rl ∈ Ix.Kernel.sumRules f recName nP mI rP recTy ctors rhss)
    (hfire : rl.fire ≠ .inert) :
    ∃ (j : Nat) (cA : ConstantVal md × Nat) (rhs : Expr md),
      ctors[j]? = some cA ∧ rhss[j]? = some rhs ∧
      Expr.recRulePlain recTy mI rP nP cA.1.levelParams = true ∧
      rl = Ix.Kernel.recRuleBits f recName
        { ctor := cA.1.name, nfields := cA.2, ctorParams := nP, fire := .plain, rhs := rhs,
          paramsBlind := true } := by
  obtain ⟨j, cA, rhs, hj, hr, rfl⟩ := Ix.Kernel.sumRules_getElem? hrl
  by_cases hpl : Expr.recRulePlain recTy mI rP nP cA.1.levelParams = true
  · refine ⟨j, cA, rhs, hj, hr, hpl, ?_⟩
    rw [if_pos hpl]
  · exact absurd (by simp [Ix.Kernel.recRuleBits, hpl]) hfire

/-- At a family whose rules all fire, the rule at a position is plain. -/
theorem sumRules_at_plain {f : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} {ctors : List (ConstantVal md × Nat)}
    {rhss : List (Expr md)}
    (hall : ∀ rl ∈ Ix.Kernel.sumRules f recName nP mI rP recTy ctors rhss, rl.fire ≠ .inert)
    {j : Nat} {cA : ConstantVal md × Nat} {rhs : Expr md} (hc : ctors[j]? = some cA)
    (hr : rhss[j]? = some rhs) :
    Expr.recRulePlain recTy mI rP nP cA.1.levelParams = true ∧
      Ix.Kernel.recRuleBits f recName
        { ctor := cA.1.name, nfields := cA.2, ctorParams := nP, fire := .plain, rhs := rhs,
          paramsBlind := true } ∈ Ix.Kernel.sumRules f recName nP mI rP recTy ctors rhss := by
  have h := sumRules_mem_of_getElem? (find? := f) (recName := recName) (nP := nP) (mI := mI)
    (rP := rP) (recTy := recTy) hc hr
  by_cases hpl : Expr.recRulePlain recTy mI rP nP cA.1.levelParams = true
  · rw [if_pos hpl] at h
    exact ⟨hpl, h⟩
  · exact absurd (hall _ h) (by simp [Ix.Kernel.recRuleBits, hpl])

/-- A plain major premise names one level-parameter list. -/
theorem recRulePlain_lps_eq {recTy : Expr md} {mI rP cnP : Nat} {l₁ l₂ : List LevelParam}
    (h₁ : Expr.recRulePlain recTy mI rP cnP l₁ = true)
    (h₂ : Expr.recRulePlain recTy mI rP cnP l₂ = true) : l₁ = l₂ := by
  obtain ⟨pre, dom, body, bm, D, hs, hd, -⟩ := Ix.Kernel.recRulePlain_shapeT h₁
  obtain ⟨pre', dom', body', bm', D', hs', hd', -⟩ := Ix.Kernel.recRulePlain_shapeT h₂
  rw [hs] at hs'
  injection hs' with hs'
  injection hs' with _ hs'
  injection hs' with hdom
  subst hdom
  rw [hd] at hd'
  injection hd' with _ hl
  exact (List.map_inj_right (fun _ _ h => Level.param.inj h)).mp hl

/-! ## The rules of an outside-major recursor -/

/-- An outside major's rules never fire plain. -/
theorem auxRuleFireR_ne_plain {res : Expr md → Bool} {cv : ConstantVal md} {mI rP nPc : Nat} :
    Ix.Kernel.auxRuleFireR res cv mI rP nPc ≠ .plain := by
  unfold Ix.Kernel.auxRuleFireR
  split <;> exact fun h => nomatch h

/-- A nested firing is the type's reading. -/
theorem auxRuleFireR_nested {res : Expr md → Bool} {cv : ConstantVal md} {mI rP nPc : Nat}
    {lvls : List Level} {pins : List (Expr md)}
    (h : Ix.Kernel.auxRuleFireR res cv mI rP nPc = .nested lvls pins) :
    Expr.nestedRuleSyn res cv.levelParams cv.type mI rP nPc = some (lvls, pins) := by
  unfold Ix.Kernel.auxRuleFireR at h
  split at h
  · rename_i lvls' pins' hs
    cases h
    exact hs
  · exact nomatch h

/-- A firing outside-major rule's recursor type has its major premise. -/
theorem auxRuleFireR_stripPis {res : Expr md → Bool} {cv : ConstantVal md} {mI rP nPc : Nat}
    (h : Ix.Kernel.auxRuleFireR res cv mI rP nPc ≠ .inert) :
    (cv.type.stripPis (mI + 1)).isSome = true := by
  unfold Ix.Kernel.auxRuleFireR at h
  split at h
  · rename_i lvls pins hs
    obtain ⟨-, -, -, pre, dom, body, bm, D, hstrip, -⟩ := Ix.Kernel.nestedRuleSyn_inv hs
    rw [Ix.Kernel.stripPis_append _ hstrip
      (show (Expr.forallE dom body bm).stripPis 1 = some ([(dom, bm)], body) from rfl)]
    rfl
  · exact absurd rfl h

theorem ite_some_filter {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] {x : α}
    {g : α → Bool} (h : P ↔ Q ∧ g x = true) :
    (if P then some x else none) = (if Q then some x else none).filter g := by
  by_cases hq : Q <;> by_cases hg : g x = true <;> simp [hq, hg, h, Option.filter]

/-- `nestedRuleSyn` is its reading with every constant accepted, kept when the instantiations'
constants resolve. -/
theorem nestedRuleSyn_eq_filter (res : Expr md → Bool) (lps : List LevelParam) (ty : Expr md)
    (mI rP cnP : Nat) :
    Expr.nestedRuleSyn res lps ty mI rP cnP =
      (Expr.nestedRuleSyn (fun _ => true) lps ty mI rP cnP).filter (fun q => q.2.all res) := by
  unfold Expr.nestedRuleSyn
  split
  · split
    · split
      · apply ite_some_filter
        simp only [List.all_eq_true, Bool.and_eq_true, Bool.and_true]
        constructor
        · rintro ⟨hA, hB, hC, hD, hE⟩
          exact ⟨⟨hA, hB, hC, fun x hx => ⟨(hD x hx).1.1, (hD x hx).2⟩, hE⟩,
            fun x hx => (hD x hx).1.2⟩
        · rintro ⟨⟨hA, hB, hC, hD, hE⟩, hr⟩
          exact ⟨hA, hB, hC, fun x hx => ⟨⟨(hD x hx).1, hr x hx⟩, (hD x hx).2⟩, hE⟩
      · rfl
    · rfl
  · rfl

/-- Two types reading alike with every constant accepted fire alike at an outside major. -/
theorem auxRuleFireR_congr {res : Expr md → Bool} {cv cv' : ConstantVal md} {mI rP nPc : Nat}
    (hl : cv'.levelParams = cv.levelParams)
    (h : Expr.nestedRuleSyn (fun _ => true) cv.levelParams cv'.type mI rP nPc =
      Expr.nestedRuleSyn (fun _ => true) cv.levelParams cv.type mI rP nPc) :
    Ix.Kernel.auxRuleFireR res cv' mI rP nPc = Ix.Kernel.auxRuleFireR res cv mI rP nPc := by
  unfold Ix.Kernel.auxRuleFireR
  rw [hl, nestedRuleSyn_eq_filter res, nestedRuleSyn_eq_filter res cv.levelParams cv.type, h]

/-- An outside major's rules fire as the type reads. -/
theorem tgtAux_fire {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    {rl : RecRule md} (hM : M.member = none)
    (hrl : rl ∈ Ix.Kernel.tgtStoredRules f res cv mI rP M rhss) :
    rl.fire = Ix.Kernel.auxRuleFireR res cv mI rP M.nPc := by
  simp only [Ix.Kernel.tgtStoredRules, hM] at hrl
  obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hrl
  rfl

/-- **A rule of a replaced outside-major recursor, against the generated family**: at the same
position the generated rule is the stored one with the generated right-hand side, when the two
recursors share their name and firing. -/
theorem tgtAux_pair {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {cv cv' : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss rhss' : List (Expr md)}
    {R : Expr md → Expr md → Prop} {rl : RecRule md} (hM : M.member = none)
    (hname : cv'.name = cv.name)
    (hF : Ix.Kernel.auxRuleFireR res cv' mI rP M.nPc = Ix.Kernel.auxRuleFireR res cv mI rP M.nPc)
    (hR : Forall₂ R rhss rhss')
    (hrl : rl ∈ Ix.Kernel.tgtStoredRules f res cv' mI rP M rhss') :
    ∃ rhsG, R rhsG rl.rhs ∧
      { rl with rhs := rhsG } ∈ Ix.Kernel.tgtStoredRules f res cv mI rP M rhss := by
  simp only [Ix.Kernel.tgtStoredRules, hM] at hrl ⊢
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hrl
  obtain ⟨j, cA, rhsD, hj, hrj, rfl⟩ := Ix.Kernel.sumRules_getElem? hr0
  obtain ⟨rhsG, hgj, hBj⟩ := forall₂_getElem? hR hrj
  refine ⟨rhsG, hBj, List.mem_map.mpr ⟨_, sumRules_mem_of_getElem? (find? := f)
    (recName := cv.name) (nP := M.nPc) (mI := mI) (rP := rP) (recTy := cv.type) hj hgj, ?_⟩⟩
  simp only [Ix.Kernel.recRuleBits, hname, hF]

/-! ## The two families, position by position -/

/-- **A generated constant and the one stored in its place**: the same, or a recursor at a name
fresh below the family and not reserved, stored at the same level parameters with the type and
right-hand sides `leanRecEq` built from the generated ones: at a member major every rule of both
firing, at an outside major (its rules firing as `res` reads the recursor type,
`tgtStoredRules`) the built type firing as the generated one. -/
@[expose] def RecSwapPos (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (c₀ c : ConstantInfo md) : Prop :=
  c = c₀ ∨ (∃ (cv cv' : ConstantVal md) (mI rP nPc : Nat) (ctors : List (ConstantVal md × Nat))
      (rhss rhss' : List (Expr md)),
    c₀ = .recInfo cv mI rP (Ix.Kernel.sumRules f cv.name nPc mI rP cv.type ctors rhss) ∧
    c = .recInfo cv' mI rP (Ix.Kernel.sumRules f cv'.name nPc mI rP cv'.type ctors rhss') ∧
    cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
    f cv.name = none ∧ Ix.Kernel.reservedBasisNames.contains cv.name = false ∧
    LeanBuilt f cv.levelParams cv.type cv'.type ∧ Forall₂ (LeanBuilt f cv.levelParams) rhss rhss' ∧
    (∀ rl ∈ Ix.Kernel.sumRules f cv.name nPc mI rP cv.type ctors rhss, rl.fire ≠ .inert) ∧
    (∀ rl ∈ Ix.Kernel.sumRules f cv'.name nPc mI rP cv'.type ctors rhss', rl.fire ≠ .inert)) ∨
  ∃ (cv cv' : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (rhss rhss' : List (Expr md)),
    M.member = none ∧
    c₀ = .recInfo cv mI rP (Ix.Kernel.tgtStoredRules f res cv mI rP M rhss) ∧
    c = .recInfo cv' mI rP (Ix.Kernel.tgtStoredRules f res cv' mI rP M rhss') ∧
    cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
    f cv.name = none ∧ Ix.Kernel.reservedBasisNames.contains cv.name = false ∧
    LeanBuilt f cv.levelParams cv.type cv'.type ∧ Forall₂ (LeanBuilt f cv.levelParams) rhss rhss' ∧
    Ix.Kernel.auxRuleFireR res cv' mI rP M.nPc = Ix.Kernel.auxRuleFireR res cv mI rP M.nPc

theorem RecSwapPos.name {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {c₀ c : ConstantInfo md} (h : RecSwapPos f res c₀ c) : c.name = c₀.name := by
  rcases h with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, rfl, hn, -⟩ |
    ⟨cv, cv', mI, rP, M, rhss, rhss', -, rfl, rfl, hn, -⟩
  · rfl
  · exact hn
  · exact hn

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → Forall₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons hab hr => .cons (h _ _ hab) (forall₂_imp h hr)

theorem forall₂_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) :
    ∀ l : List α, Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (h a) (forall₂_refl h l)

section Pos

variable {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool} {Eg Ed : Env md}

theorem find?_swapPos (hcs : Forall₂ (RecSwapPos f res) Eg.consts Ed.consts) (n : Key md) :
    (Eg.find? n = none ∧ Ed.find? n = none) ∨
      ∃ c₀ c, Eg.find? n = some c₀ ∧ Ed.find? n = some c ∧ RecSwapPos f res c₀ c :=
  find?_forall₂ (fun _ _ h => h.name) n hcs

/-- A replaced recursor's readings: its type and its firing rules' right-hand sides read to
`AW`-relatives of the generated ones. -/
theorem RecSwapPos.wrapPair {μ : CheckMode} (mp : EnvModelM V μ Eg)
    (hfind : ∀ w ci, f w = some ci → Eg.find? w = some ci) {c₀ c : ConstantInfo md}
    (h : RecSwapPos f res c₀ c) : RecWrapPair mp.base2.acval Eg c₀ c := by
  rcases h with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, rfl, hname, hlps, _, hnres,
    hB, hBr, hfG, _⟩ | ⟨cv, cv', mI, rP, M, rhss, rhss', hM, rfl, rfl, hname, hlps, _, hnres, hB,
    hBr, hF⟩
  · exact Or.inl rfl
  rotate_left
  · refine Or.inr ⟨cv, cv', mI, rP, _, _, rfl, rfl, hname, hlps, hnres,
      fun ψ ta hta => wrapRel_read hfind mp.defn_reads hB.wrapRel hB.letFree_true hta, ?_⟩
    intro rl hrl hfire
    obtain ⟨rhsG, hBj, hmemG⟩ := tgtAux_pair hM hname hF hBr hrl
    refine ⟨rl, rhsG, rfl, hmemG, fun ψ ta hta => ?_, fun ψ ra hra => ?_⟩
    · have hfG : Ix.Kernel.auxRuleFireR res cv mI rP M.nPc ≠ .inert := by
        rw [← hF, ← tgtAux_fire hM hrl]; exact hfire
      exact Rules.piChain_of_stripPis (mI + 1) (auxRuleFireR_stripPis hfG) hta
    · exact wrapRel_read hfind mp.defn_reads hBj.wrapRel hBj.letFree_true hra
  refine Or.inr ⟨cv, cv', mI, rP, _, _, rfl, rfl, hname, hlps, hnres,
    fun ψ ta hta => wrapRel_read hfind mp.defn_reads hB.wrapRel hB.letFree_true hta, ?_⟩
  intro rl hrl hfire
  obtain ⟨j, cA, rhsD, hj, hrj, -, rfl⟩ := sumRules_plain_of_fire hrl hfire
  obtain ⟨rhsG, hgj, hBj⟩ := forall₂_getElem? hBr hrj
  obtain ⟨hplg, hmemG⟩ := sumRules_at_plain hfG hj hgj
  refine ⟨Ix.Kernel.recRuleBits f cv.name
      { ctor := cA.1.name, nfields := cA.2, ctorParams := nPc, fire := .plain, rhs := rhsG,
        paramsBlind := true }, rhsG, ?_, hmemG, ?_, ?_⟩
  · rw [hname]
    rfl
  · intro ψ ta hta
    obtain ⟨pre, dom, body, bm, _D, hs, -, -⟩ := Ix.Kernel.recRulePlain_shapeT hplg
    have hiss : (cv.type.stripPis (mI + 1)).isSome = true := by
      rw [Ix.Kernel.stripPis_append _ hs
        (show (Expr.forallE dom body bm).stripPis 1 = some ([(dom, bm)], body) from rfl)]
      rfl
    exact Rules.piChain_of_stripPis (mI + 1) hiss hta
  · intro ψ ra hra
    exact wrapRel_read hfind mp.defn_reads hBj.wrapRel hBj.letFree_true hra

/-- The stored environment is well formed where the generated one is. -/
theorem envWF_of_swapPos (hcs : Forall₂ (RecSwapPos f res) Eg.consts Ed.consts) (hwf : EnvWF Eg) :
    EnvWF Ed := by
  have hsome : ∀ n, (Eg.find? n).isSome = true → (Ed.find? n).isSome = true := by
    intro n hn
    rcases find?_swapPos hcs n with ⟨h0, -⟩ | ⟨c₀, c, -, h3, -⟩
    · rw [h0] at hn; exact nomatch hn
    · rw [h3]; rfl
  intro c hc
  obtain ⟨c₀, hc₀, hp⟩ := mem_forall₂ hcs c hc
  have hwd := Ix.Kernel.ConstWF.mono hsome (hwf _ hc₀)
  rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, rfl, _, hlps, _, _, hB, hBr,
    _, _⟩ | ⟨cv, cv', mI, rP, M, rhss, rhss', hM, rfl, rfl, hname, hlps, _, _, hB, hBr, hF⟩
  · exact hwd
  rotate_left
  · obtain ⟨hw1, hw2, hw3, hw4, -, hw6, -, -⟩ := hwd
    refine ⟨hB.hasFvar_false, ?_, hB.constsResolve_of Ed hw3, hB.looseBVarsBounded_of 0 hw4, ?_,
      ?_, ?_, ?_⟩
    · show cv'.type.allLevelParamsDefined cv'.levelParams = true
      rw [hlps]
      exact hB.allLevelParamsDefined_of hw2
    · intro _ _ _ h
      cases h
    · intro cv'' mI' rP' rules heq r hr
      cases heq
      obtain ⟨rhsG, hBj, hmemG⟩ := tgtAux_pair hM hname hF hBr hr
      obtain ⟨g1, g2, g3, g4, g5⟩ := hw6 cv mI rP _ rfl _ hmemG
      refine ⟨hBj.hasFvar_false, ?_, hBj.constsResolve_of Ed g3, hBj.looseBVarsBounded_of 0 g4, ?_⟩
      · show r.rhs.allLevelParamsDefined cv'.levelParams = true
        rw [hlps]
        exact hBj.allLevelParamsDefined_of g2
      · intro lvls pins hn
        obtain ⟨-, -, hpins, -⟩ := g5 lvls pins hn
        have hs := auxRuleFireR_nested ((tgtAux_fire hM hr).symm.trans hn)
        obtain ⟨hle, hlv, -, pre, dom, body, bm, D, hstrip, hhd, hargs, -⟩ :=
          Ix.Kernel.nestedRuleSyn_inv hs
        exact ⟨hle, hlv, fun pin hpin => by
          obtain ⟨a1, a2, a3, a4⟩ := hpins pin hpin
          exact ⟨a1, by rw [hlps]; exact a2, a3, a4⟩, pre, dom, body, bm, D, hstrip, hhd, hargs⟩
    · intro _ h
      cases h
    · intro _ _ h
      cases h
  obtain ⟨hw1, hw2, hw3, hw4, -, hw6, -, -⟩ := hwd
  refine ⟨hB.hasFvar_false, ?_, hB.constsResolve_of Ed hw3, hB.looseBVarsBounded_of 0 hw4, ?_, ?_,
    ?_, ?_⟩
  · show cv'.type.allLevelParamsDefined cv'.levelParams = true
    rw [hlps]
    exact hB.allLevelParamsDefined_of hw2
  · intro _ _ _ h
    cases h
  · intro cv'' mI' rP' rules heq r hr
    cases heq
    obtain ⟨j, cA, rhsD, hj, hrj, rfl⟩ := Ix.Kernel.sumRules_getElem? hr
    obtain ⟨rhsG, hgj, hBj⟩ := forall₂_getElem? hBr hrj
    obtain ⟨g1, g2, g3, g4, -⟩ := hw6 cv mI rP _ rfl _
      (sumRules_mem_of_getElem? (find? := f) (recName := cv.name) (nP := nPc) (mI := mI)
        (rP := rP) (recTy := cv.type) hj hgj)
    simp only [Ix.Kernel.recRuleBits_rhs] at g1 g2 g3 g4
    refine ⟨hBj.hasFvar_false, ?_, hBj.constsResolve_of Ed g3, hBj.looseBVarsBounded_of 0 g4, ?_⟩
    · show rhsD.allLevelParamsDefined cv'.levelParams = true
      rw [hlps]
      exact hBj.allLevelParamsDefined_of g2
    · intro lvls pins hn
      simp only [Ix.Kernel.recRuleBits_fire] at hn
      split at hn <;> cases hn
  · intro _ h
    cases h
  · intro _ _ h
    cases h

/-- The stored rules' constructors are stored as the generated rules' are. -/
theorem recCtorsStored_of_swapPos (hcs : Forall₂ (RecSwapPos f res) Eg.consts Ed.consts)
    (hct : Ix.Kernel.RecCtorsStored Eg) : Ix.Kernel.RecCtorsStored Ed := by
  have hkeep : ∀ (m : Key md) (ci : ConstantInfo md),
      (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      Eg.find? m = some ci → Ed.find? m = some ci := by
    intro m ci hnr hf
    rcases find?_swapPos hcs m with ⟨h0, -⟩ | ⟨c₀, c, h0, h3, hp⟩
    · rw [h0] at hf; exact nomatch hf
    · rw [h0] at hf
      cases hf
      rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', heq, -⟩ |
        ⟨cv, cv', mI, rP, M, rhss, rhss', -, heq, -⟩
      · exact h3
      · exact absurd heq (hnr _ _ _ _)
      · exact absurd heq (hnr _ _ _ _)
  intro n cv mI rP rules hf r hr
  rcases find?_swapPos hcs n with ⟨-, h3⟩ | ⟨c₀, c, h0, h3, hp⟩
  · rw [h3] at hf; exact nomatch hf
  rw [h3] at hf
  cases hf
  rcases hp with heq | ⟨cvg, cv', mI', rP', nPc, ctors, rhss, rhss', rfl, hc, hname, _, _, _, _,
    hBr, hfG, hfD⟩ | ⟨cvg, cv', mI', rP', M, rhss, rhss', hM, rfl, hc, hname, _, _, _, _, hBr, hF⟩
  · subst heq
    obtain ⟨hok, hk, he⟩ := hct n cv mI rP rules h0 r hr
    exact ⟨Ix.Kernel.RuleCtorOk.mono hkeep hok,
      fun hb => Ix.Kernel.recRuleKOf_mono hkeep (hk hb),
      fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep (he hb)⟩
  rotate_left
  · cases hc
    obtain ⟨rhsG, -, hmemG⟩ := tgtAux_pair hM hname hF hBr hr
    obtain ⟨⟨cvj, hfj, -, hpins, hne, htele⟩, hk, he⟩ := hct n cvg mI rP _ h0 _ hmemG
    refine ⟨⟨cvj, hkeep _ _ (fun _ _ _ _ h => by cases h) hfj, fun hp => ?_, hpins, hne, htele⟩,
      fun hb => Ix.Kernel.recRuleKOf_mono hkeep (hk hb),
      fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep (he hb)⟩
    exact absurd ((tgtAux_fire hM hr).symm.trans hp) auxRuleFireR_ne_plain
  cases hc
  obtain ⟨j, cA, rhsD, hj, hrj, hpl, rfl⟩ := sumRules_plain_of_fire hr (hfD _ hr)
  obtain ⟨rhsG, hgj, -⟩ := forall₂_getElem? hBr hrj
  obtain ⟨hplg, hmemG⟩ := sumRules_at_plain hfG hj hgj
  obtain ⟨⟨cvj, hfj, hpj, -, -, htele⟩, hk, he⟩ := hct n cvg mI rP _ h0 _ hmemG
  have hlpsj : cvj.levelParams = cA.1.levelParams := recRulePlain_lps_eq (hpj rfl) hplg
  refine ⟨⟨cvj, hkeep _ _ (fun _ _ _ _ h => by cases h) hfj, fun _ => ?_, ?_, ?_, htele⟩,
    fun hb => Ix.Kernel.recRuleKOf_mono hkeep (hk hb), fun hb => ?_⟩
  · rw [hlpsj]
    exact hpl
  · intro lvls pins h
    cases h
  · intro h
    cases h
  · refine Ix.Kernel.recRuleEtaOf_mono hkeep (he ?_)
    show Ix.Kernel.recRuleEtaOf f cvg.name cA.1.name = true
    rw [← hname]
    exact hb

/-- The stored environment mentions no projection slot the generated one does not. -/
theorem noProjEnv_of_swapPos (hcs : Forall₂ (RecSwapPos f res) Eg.consts Ed.consts)
    (hwf : EnvWF Eg) {T : Key md} {i : Nat} (h : NoProjEnv Eg T i) : NoProjEnv Ed T i where
  type := by
    intro c hc
    obtain ⟨c₀, hc₀, hp⟩ := mem_forall₂ hcs c hc
    rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, rfl, _, _, _, _, hB, _⟩ |
      ⟨cv, cv', mI, rP, M, rhss, rhss', -, rfl, rfl, _, _, _, _, hB, _⟩
    · exact h.type c hc₀
    · exact (hB.wrapRel.toWrapT hB.letFree_true).noProjAt T i (hwf _ hc₀).1 (h.type _ hc₀)
    · exact (hB.wrapRel.toWrapT hB.letFree_true).noProjAt T i (hwf _ hc₀).1 (h.type _ hc₀)
  defn := by
    intro cv v hint hc
    obtain ⟨c₀, hc₀, hp⟩ := mem_forall₂ hcs _ hc
    rcases hp with heq | ⟨_, _, _, _, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, _, -, _, heq, _⟩
    · rw [← heq] at hc₀
      exact h.defn cv v hint hc₀
    · cases heq
    · cases heq
  rule := by
    intro cv mI rP rules hc r hr
    obtain ⟨c₀, hc₀, hp⟩ := mem_forall₂ hcs _ hc
    rcases hp with heq | ⟨cvg, cv', mI', rP', nPc, ctors, rhss, rhss', rfl, hc', _, _, _, _, _,
      hBr, hfG, hfD⟩ | ⟨cvg, cv', mI', rP', M, rhss, rhss', hM, rfl, hc', hname, _, _, _, _, hBr, hF⟩
    · rw [← heq] at hc₀
      exact h.rule cv mI rP rules hc₀ r hr
    rotate_left
    · cases hc'
      obtain ⟨rhsG, hBj, hmemG⟩ := tgtAux_pair hM hname hF hBr hr
      have hG := h.rule _ _ _ _ hc₀ _ hmemG
      have hfvG := ((hwf _ hc₀).2.2.2.2.2.1 _ _ _ _ rfl _ hmemG).1
      exact ⟨(hBj.wrapRel.toWrapT hBj.letFree_true).noProjAt T i hfvG hG.1, hG.2⟩
    · cases hc'
      obtain ⟨j, cA, rhsD, hj, hrj, -, rfl⟩ := sumRules_plain_of_fire hr (hfD _ hr)
      obtain ⟨rhsG, hgj, hBj⟩ := forall₂_getElem? hBr hrj
      obtain ⟨-, hmemG⟩ := sumRules_at_plain hfG hj hgj
      have hnG := (h.rule _ _ _ _ hc₀ _ hmemG).1
      have hfvG := ((hwf _ hc₀).2.2.2.2.2.1 _ _ _ _ rfl _ hmemG).1
      exact ⟨(hBj.wrapRel.toWrapT hBj.letFree_true).noProjAt T i hfvG hnG,
        fun _ _ h => by cases h⟩
  table := by
    intro tbl hc
    obtain ⟨c₀, hc₀, hp⟩ := mem_forall₂ hcs _ hc
    rcases hp with heq | ⟨_, _, _, _, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, _, -, _, heq, _⟩
    · rw [← heq] at hc₀
      exact h.table tbl hc₀
    · cases heq
    · cases heq

/-- A theorem stored after the swap was stored before it: the swap replaces recursors only. -/
theorem thm_mem_of_swapPos : ∀ {l₀ l : List (ConstantInfo md)}, Forall₂ (RecSwapPos f res) l₀ l →
    ∀ {cv : ConstantVal md} {v : Expr md}, ConstantInfo.thmInfo cv v ∈ l →
      ConstantInfo.thmInfo cv v ∈ l₀
  | _, _, .nil, _, _, h => nomatch h
  | _, _, .cons hp hr, _, _, h => by
    rcases List.mem_cons.mp h with heq | hm
    · rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', -, hc, -⟩ |
        ⟨cv, cv', mI, rP, M, rhss, rhss', -, -, hc, -⟩
      · rw [heq]; exact List.mem_cons_self
      · rw [hc] at heq; exact nomatch heq
      · rw [hc] at heq; exact nomatch heq
    · exact List.mem_cons_of_mem _ (thm_mem_of_swapPos hr hm)

/-- The two environments' lookups agree off recursors whose level parameters agree. -/
theorem swapCongr_of_swapPos (hcs : Forall₂ (RecSwapPos f res) Eg.consts Ed.consts)
    (hstr : Ix.Kernel.strLitSupported Eg = Ix.Kernel.strLitSupported Ed) :
    Ix.Kernel.SwapCongr Eg Ed :=
  swapCongr_ofCorr (fun n => by
    rcases find?_swapPos hcs n with ⟨h0, h3⟩ | ⟨c₀, c, h0, h3, hp⟩
    · exact Or.inl (h3.trans h0.symm)
    · rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, rfl, _, hl, _⟩ |
        ⟨cv, cv', mI, rP, M, rhss, rhss', -, rfl, rfl, _, hl, _⟩
      · exact Or.inl (h3.trans h0.symm)
      · exact Or.inr ⟨cv, cv', mI, rP, _, _, hl, h0, h3⟩
      · exact Or.inr ⟨cv, cv', mI, rP, _, _, hl, h0, h3⟩) hstr

end Pos

/-- Two families consed at their majors, related position by position, give stores related
position by position. -/
theorem forall₂_consBlockRecsT {R : ConstantInfo md → ConstantInfo md → Prop}
    {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool} {p : BlockShape md} :
    ∀ (m : Nat) (out out' : List (ConstantVal md × TargetMajor md × List (Expr md)))
      (EA EB : Env md),
      out'.length = out.length → Forall₂ R EA.consts EB.consts →
      (∀ (j : Nat) (t t' : ConstantVal md × TargetMajor md × List (Expr md)),
        out[j]? = some t → out'[j]? = some t' →
        R (.recInfo t.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (Ix.Kernel.tgtStoredRules f res t.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
              t.2.1 t.2.2))
          (.recInfo t'.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (Ix.Kernel.tgtStoredRules f res t'.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
              t'.2.1 t'.2.2))) →
      Forall₂ R (Ix.Kernel.consBlockRecsT f res p m out EA).consts
        (Ix.Kernel.consBlockRecsT f res p m out' EB).consts
  | _, [], [], _, _, _, h, _ => h
  | _, [], _ :: _, _, _, hlen, _, _ => absurd hlen (by simp)
  | _, _ :: _, [], _, _, hlen, _, _ => absurd hlen (by simp)
  | m, (cv, M, rhss) :: rest, (cv', M', rhss') :: rest', EA, EB, hlen, h, hpos => by
    have h0 := hpos 0 (cv, M, rhss) (cv', M', rhss') rfl rfl
    rw [Nat.add_zero] at h0
    exact forall₂_consBlockRecsT (m + 1) rest rest' _ _ (by simpa using hlen) (.cons h0 h)
      (fun j t t' ht ht' => by
        have := hpos (j + 1) t t' (by simpa using ht) (by simpa using ht')
        rwa [show m + (j + 1) = m + 1 + j by omega] at this)

/-- The `String`-literal guard is the constructors' environment's above a family at names that
are not reserved. -/
theorem strLitSupported_consBlockRecsT {envC : Env md} {p : BlockShape md}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hres : ∀ x ∈ out, Ix.Kernel.reservedRecName x.1.name = false) :
    Ix.Kernel.strLitSupported
        (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out envC)
      = Ix.Kernel.strLitSupported envC := by
  rw [Ix.Kernel.consBlockRecsT_eq_R]
  refine Ix.Kernel.strLitSupported_consBlockRecsR (fun r hr => ?_)
  unfold Ix.Kernel.tgtRs at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact hres x hx

/-- **The generated recursors take no guarded name**: each is named for its record, whose name
the records' pins keep off the guards (`blockRecNamesUnreserved`). -/
theorem genRecCheck_out_unreservedAt {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env : Env md} {p : BlockShape md}
    {nestedBit : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : Ix.Kernel.ClassRead md} {Ms₀ : List (TargetMajor md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.genRecCheck (Ix.Kernel.ShadowOps.ofOps ops) (Ix.Kernel.mkFEnv env) p
      nestedBit params tbl rd Ms₀ cvTas block = .ok out) :
    ∀ o ∈ out, Ix.Kernel.reservedRecName o.1.name = false := by
  obtain ⟨R⟩ := Ix.Kernel.genRecCheck_run h
  have hunres := (Ix.Kernel.targetRecPins_inv R.pins).unreserved
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨hlenG, hallG⟩ := Ix.Kernel.classRecTysOk_run hcvGs
  obtain ⟨hlenO, hallO⟩ := Ix.Kernel.classRecsRulesOk_run hrules
  intro o ho
  obtain ⟨i, hoi⟩ := List.getElem?_of_mem ho
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hoi).1; rw [hlenO] at this; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i p.recs[i] (List.getElem?_eq_getElem hil)
  obtain ⟨rhss, hoi', -⟩ := hallO i cvG c hG hc
  rw [hoi] at hoi'
  obtain rfl := Option.some.inj hoi'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcv⟩ := Ix.Kernel.classConstOk_inv T.hcv
  have hn : cvG.name = p.recs[i].cvR.name := by rw [hcv]
  show Ix.Kernel.reservedRecName cvG.name = false
  rw [hn]
  have := List.all_eq_true.mp hunres p.recs[i] (List.getElem_mem hil)
  exact eq_of_beq (by simpa using this)

/-- `genRecCheck_out_unreservedAt` at the kernel's fuelled operations. -/
theorem genRecCheck_out_unreserved {mode : CheckMode} {env : Env md} {p : BlockShape md}
    {nestedBit : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : Ix.Kernel.ClassRead md} {Ms₀ : List (TargetMajor md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {F : Nat}
    (h : Ix.Kernel.genRecCheck (Ix.Kernel.ShadowOps.fueled mode F) (Ix.Kernel.mkFEnv env) p
      nestedBit params tbl rd Ms₀ cvTas block = .ok out) :
    ∀ o ∈ out, Ix.Kernel.reservedRecName o.1.name = false :=
  genRecCheck_out_unreservedAt h

set_option maxHeartbeats 1000000 in
/-- **The stored family's stage**: the recursors' stage's four facts at the environment holding,
at each position, the recursor the installer conses in place of the generated one: the generated
recursor itself, or one at the same name and level parameters with the type and right-hand sides
`leanRecEq` built from the generated ones, every rule firing, at an outside major the built type
firing as the generated one. -/
theorem recSwapStage {μ : CheckMode} {envC : Env md} {p : BlockShape md}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {mpC : EnvModelM V μ envC}
    (hst : BlockRecStagedT μ envC p out mpC)
    (hlen : out'.length = out.length)
    (hfreshR : ∀ x ∈ out, envC.find? x.1.name = none)
    (hres : ∀ x ∈ out, Ix.Kernel.reservedRecName x.1.name = false)
    (hfireG : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1 (p.majorIdxAt j)
          (p.rulePrefixAt j) t.2.1 t.2.2, rl.fire ≠ .inert)
    (hfireD : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out'[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1 (p.majorIdxAt j)
          (p.rulePrefixAt j) t.2.1 t.2.2, rl.fire ≠ .inert)
    (hpos : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out[j]? = some t → ∃ x, out'[j]? = some x ∧
        x.2.1 = t.2.1 ∧ x.1.name = t.1.name ∧ x.1.levelParams = t.1.levelParams ∧
        (x = t ∨ (LeanBuilt envC.find? t.1.levelParams t.1.type x.1.type ∧
          Forall₂ (LeanBuilt envC.find? t.1.levelParams) t.2.2 x.2.2 ∧
          (t.2.1.member = none →
            Ix.Kernel.auxRuleFireR (·.constsResolve envC) x.1 (p.majorIdxAt j) (p.rulePrefixAt j)
                t.2.1.nPc =
              Ix.Kernel.auxRuleFireR (·.constsResolve envC) t.1 (p.majorIdxAt j)
                (p.rulePrefixAt j) t.2.1.nPc)))) :
    BlockRecStagedAt μ envC
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out' envC) mpC := by
  unfold BlockRecStagedT at hst
  obtain ⟨mpg, hag, hfind, hden, hnp, hextg⟩ := hst
  have hcs : Forall₂ (RecSwapPos envC.find? (·.constsResolve envC))
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out envC).consts
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out' envC).consts := by
    refine forall₂_consBlockRecsT 0 out out' envC envC hlen
      (forall₂_refl (R := RecSwapPos envC.find? (·.constsResolve envC)) (fun _ => Or.inl rfl) _) (fun j t t' ht ht' => ?_)
    obtain ⟨x, hx, hM, hname, hlps, hcase⟩ := hpos j t ht
    rw [ht'] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨cv, M, rhss⟩ := t
    obtain ⟨cv', M', rhss'⟩ := t'
    simp only at hM hname hlps hcase ⊢
    rw [Nat.zero_add, hM]
    rcases hcase with heq | ⟨hB, hBr, hF⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, -, rfl⟩ := heq
      exact Or.inl rfl
    have hmemx : (cv, M, rhss) ∈ out := List.mem_of_getElem? ht
    have hnres : Ix.Kernel.reservedBasisNames.contains cv.name = false := by
      have h := hres _ hmemx
      simp only [Ix.Kernel.reservedRecName, Bool.or_eq_false_iff] at h
      exact h.1.1.1
    cases hmb' : M.member with
    | none =>
      exact Or.inr (Or.inr ⟨cv, cv', p.majorIdxAt j, p.rulePrefixAt j, M, rhss, rhss', hmb', rfl,
        rfl, hname, hlps, hfreshR _ hmemx, hnres, hB, hBr, hF hmb'⟩)
    | some t0 =>
    have hfD := hfireD j _ ht'
    rw [hM] at hfD
    refine Or.inr (Or.inl ⟨cv, cv', p.majorIdxAt j, p.rulePrefixAt j, M.nPc, M.ctors, rhss, rhss', ?_, ?_,
      hname, hlps, hfreshR _ hmemx, hnres, hB, hBr, ?_, ?_⟩)
    · simp only [Ix.Kernel.tgtStoredRules, hmb']
    · simp only [Ix.Kernel.tgtStoredRules, hmb']
    · intro rl hrl
      exact hfireG j _ ht rl (by simpa only [Ix.Kernel.tgtStoredRules, hmb'] using hrl)
    · intro rl hrl
      exact hfD rl (by simpa only [Ix.Kernel.tgtStoredRules, hmb'] using hrl)
  have hres' : ∀ x ∈ out', Ix.Kernel.reservedRecName x.1.name = false := by
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have hjl : j < out.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨y, hy, -, hname, -⟩ := hpos j out[j] (List.getElem?_eq_getElem hjl)
    rw [hj] at hy
    cases hy
    rw [hname]
    exact hres _ (List.getElem_mem hjl)
  have hstr : Ix.Kernel.strLitSupported
        (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out envC)
      = Ix.Kernel.strLitSupported
        (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out' envC) := by
    rw [strLitSupported_consBlockRecsT hres, strLitSupported_consBlockRecsT hres']
  obtain ⟨mpd, hacd⟩ := EnvModelM.swapWrap mpg
    (forall₂_imp (fun _ _ h => RecSwapPos.wrapPair mpg hfind h) hcs) hstr
    (envWF_of_swapPos hcs mpg.base2.wf) (recCtorsStored_of_swapPos hcs mpg.base2.rec_ctors)
  have hcg := swapCongr_of_swapPos hcs hstr
  have hsome : ∀ n,
      ((Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out envC).find? n).isSome
        = true →
      ((Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out' envC).find? n).isSome
        = true := by
    intro n hn
    rcases find?_swapPos hcs n with ⟨h0, -⟩ | ⟨c₀, c, -, h3, -⟩
    · rw [h0] at hn; exact nomatch hn
    · rw [h3]; rfl
  refine ⟨mpd, fun n hn => by rw [hacd]; exact hag n hn, ?_, ?_, ?_,
    .swap hextg hsome (fun _ _ hm => thm_mem_of_swapPos hcs hm)
      (fun ψ d e => denoteMeta_swap hcg ψ d e) hacd⟩
  · intro n c hc
    have h0 := hfind n c hc
    rcases find?_swapPos hcs n with ⟨h0', -⟩ | ⟨c₀, c', h0', h3, hp⟩
    · rw [h0] at h0'; exact nomatch h0'
    · rw [h0] at h0'
      cases h0'
      rcases hp with rfl | ⟨cv, cv', mI, rP, nPc, ctors, rhss, rhss', rfl, _, _, _, hfr, _⟩ |
        ⟨cv, cv', mI, rP, M, rhss, rhss', -, rfl, _, _, _, hfr, _⟩
      · exact h3
      · have hn : cv.name = n := Ix.Kernel.Semantics.Env.find?_name h0
        rw [hn, hc] at hfr
        exact nomatch hfr
      · have hn : cv.name = n := Ix.Kernel.Semantics.Env.find?_name h0
        rw [hn, hc] at hfr
        exact nomatch hfr
  · intro ψ dd e hcb
    rw [hacd, ← denoteMeta_swap hcg]
    exact hden ψ dd e hcb
  · intro T i hslot hnpC
    exact noProjEnv_of_swapPos hcs mpg.base2.wf (hnp T i hslot hnpC)

/-- **The stored family's stage, off the check**: `recSwapStage` at the family `checkStoredRecs`
returns, its positions read off `checkStoredRecs_inv` and `leanRecEq_built`, and at an outside
major the built type's reading (`auxMajorRead`, `auxRuleFireR_congr`). -/
theorem recSwapStage_of_check {μ : CheckMode} {envC : Env md} {p : BlockShape md}
    {rd : Ix.Kernel.ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {mpC : EnvModelM V μ envC}
    (hst : BlockRecStagedT μ envC p out mpC)
    (hchk : Ix.Kernel.checkStoredRecs (m := Ix.Kernel.CheckM md) envC.find? p rd block out
      = .ok out')
    (hfreshR : ∀ x ∈ out, envC.find? x.1.name = none)
    (hres : ∀ x ∈ out, Ix.Kernel.reservedRecName x.1.name = false)
    (hfireG : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1 (p.majorIdxAt j)
          (p.rulePrefixAt j) t.2.1 t.2.2, rl.fire ≠ .inert)
    (hfireD : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out'[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1 (p.majorIdxAt j)
          (p.rulePrefixAt j) t.2.1 t.2.2, rl.fire ≠ .inert) :
    BlockRecStagedAt μ envC
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p 0 out' envC) mpC := by
  obtain ⟨_, _, _, -, -, hlen, -, hall⟩ := Ix.Kernel.checkStoredRecs_inv hchk
  refine recSwapStage hst hlen hfreshR hres hfireG hfireD (fun j t ht => ?_)
  obtain ⟨_, x, -, hx, hacc, hn, hl, hM, -, -⟩ := hall j t ht
  refine ⟨x, hx, hM, hn, hl, ?_⟩
  unfold Ix.Kernel.StoredRecAccepted at hacc
  obtain ⟨-, -, -, sh, l, -, hx1, hle, haux⟩ := hacc
  obtain ⟨hB, hBr⟩ := leanRecEq_built hle
  refine Or.inr ⟨hB, hBr, fun hmn => ?_⟩
  have hl' : x.1.levelParams = t.1.levelParams := by rw [hx1]
  exact auxRuleFireR_congr hl' (haux hmn)

/-- **The stored family's stage, off the install's run** at any operations:
`recSwapStage_of_check` with the generated family's freshness, guards and firing read off the
recursors' check `checkBlockRec`. -/
theorem recSwapStage_of_rec {μ : CheckMode} {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {envC : Env md} {p : Ix.Kernel.BlockParts md} {nested : Bool} {params : List (Expr md)}
    {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : Ix.Kernel.ClassRead md} {Ms : List (TargetMajor md)}
    {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {mpC : EnvModelM V μ envC}
    (hst : BlockRecStagedT μ envC p.toBlockShape out mpC)
    (hRec : Ix.Kernel.checkBlockRec ops envC p nested params tbl rd Ms block cvTas = .ok out)
    (hchk : Ix.Kernel.checkStoredRecs (m := Ix.Kernel.CheckM md) envC.find? p.toBlockShape rd block
      out = .ok out')
    (hfireD : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
      out'[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) :
    BlockRecStagedAt μ envC
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p.toBlockShape 0 out' envC)
      mpC := by
  have hgen := Ix.Kernel.checkBlockRec_gen hRec
  exact recSwapStage_of_check hst hchk (Ix.Kernel.genRecCheck_out_fresh hgen.1)
    (genRecCheck_out_unreservedAt hgen.1) hgen.2 hfireD

end Ix.Kernel.Model
