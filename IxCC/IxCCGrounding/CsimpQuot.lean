import IxCCGrounding.Fundamental
import IxCCGrounding.PcProp
import IxCCGrounding.WordCheck

/-!
# `.csimp`, `Quot`, and Pin-Independence Grounding Theorems (`IxCCGrounding.CsimpQuot`)

Completes Square 1 findings `S1-06` (part 2), `S1-07` (part 2), and `S1-12` (part 1) directly over
`Ix.Kernel.Model V env` (zero `sorry`, zero custom axioms, strictly `[propext, Classical.choice,
Quot.sound]`, zero imports of `IxCCCorrect`):

1. **`.csimp` grounding (`S1-06`)**:
   - `CsimpGround`, `csimpOkB_sound`, `csimpOkClosed_of_check`: soundness of the decidable
     `csimpOkAllB` / `csimpOkClosedB` checks from `IxCC.Ground.Check`.
   - `csimp_cval_eq`: any checked `.csimp g us thm` entry satisfies
     `M.cval (κ f) φ = M.cval (κ g) (Level.substFn φ (lpsOf g) lsG)` via `eq_of_inhabited`.
   - `csimp_chain_resolves`: under `csimpAcyclicB`, every `.csimp` chain in `Sl` terminates in
     `< Sl.length + 1` steps at a non-`.csimp` constant in `Sl` with equal `M.cval`.
   - `csimp_evalConst_relV`: redirecting `IxCC.Src.evalConst` along any `.csimp` chain preserves
     `RelV M p κ lpsOf (· ∈ Sl) Ok v (M.cval (κ c) φ)`.

2. **`Quot.mk` & `Quot.lift` grounding (`S1-07`)**:
   - `quotOkB_sound` & `quotInstUniform_of_check`: soundness of `quotOkAllB` and `quotInstUniformB`.
   - `quotMk_fire_relV` (rule F7): firing `.quotMk c` produces a `.con` value satisfying `RelV`
     with `Quot.mk`'s denotation in every `Model V env`.
   - `quotLift_mk_model_eq` & `quotLift_fire_relV` (rule F8): in every `Model V env` with
     `QuotBasis env` (using `M.iota_rule` via `paramsBlindIotaG` and `last_regime`), firing
     `.quotLift c` on a `.quotMk` constructor value reduces to `apply p k fv (.val a)` and satisfies
     `RelV` with `Quot.lift`'s denotation.

3. **Pin-independence (`S1-12`)**:
   - `PinsVerifiedBase` & `PinsVerifiedWPP`: direct `env.find?` verification of all pinned
     constants (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`, `Eq`, `.prim` ops, and
     word towers/bridges/statements) against `env` itself.
   - `pins_verified_by_groundCheck`, `pins_verified_by_groundCheckWPP`,
     `pins_verified_by_wordCheck`, and `groundCheck_pins_invariant`: once `groundCheck` /
     `groundCheckWPP` / `wordB` passes, every pinned constant's kernel declaration, type, and
     bridge theorem in `env` is certified directly regardless of how `p.known.pins` was discovered
     (`pinsOfTable` vs `Pins.fixed`).
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Result later later_succ later_zero)

universe w

/-! ## Part 1: `.csimp` Grounding (`S1-06`) -/

/-- Semantic `.csimp` grounding invariant on a closure `Sl`: every `.csimp g us thm` entry in `Sl`
targets a distinct constant `g ∈ Sl` with duplicate-free level parameters and a stored equality
theorem (`CsimpShape`), and every `.csimp` chain inside `Sl` is acyclic (`csimpAcyclicB`). -/
structure CsimpGround (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) : Prop where
  entry : ∀ c g us thm, c ∈ Sl → p.table.resolveOf c = some (.csimp g us thm) →
    g ∈ Sl ∧ g ≠ c ∧ (lpsOf g).Nodup ∧ CsimpShape env κ lpsOf c g us thm
  acyclic : ∀ c, c ∈ Sl → csimpAcyclicB p Sl c = true

/-- **Soundness of `csimpOkAllB`**: the decidable `.csimp` check establishes `CsimpGround`. -/
theorem csimpOkB_sound {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} (h : csimpOkAllB p env κ lpsOf Sl = true) :
    CsimpGround p env κ lpsOf Sl where
  entry c g us thm hc hr := by
    have h1 := csimpOk_of_check (List.all_eq_true.mp h c hc) hr
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  acyclic c hc := by
    have h1 := List.all_eq_true.mp h c hc
    cases hr : p.table.resolveOf c with
    | none => simp [csimpAcyclicB, csimpChainB, hr]
    | some r =>
      cases r with
      | csimp g us thm =>
        exact (csimpOk_of_check h1 hr).2.2.2.2
      | _ => simp [csimpAcyclicB, csimpChainB, hr]

/-- Helper: `evalUniv` on a 0/1 profile list matches `evalUniv` on any concrete `Levels` with the
same profile (for zero-ness checks). -/
private theorem evalUniv_profile_zero (ls : Levels) :
    ∀ u : IxCC.Ixon.Univ,
      (IxCC.Src.evalUniv ls u == 0) =
        (IxCC.Src.evalUniv (ls.map fun x => if x = 0 then 0 else 1) u == 0)
  | .zero => rfl
  | .succ _ => rfl
  | .max a b => by
    have ha := evalUniv_profile_zero ls a
    have hb := evalUniv_profile_zero ls b
    rw [Bool.eq_iff_iff] at ha hb ⊢
    simp only [IxCC.Src.evalUniv, beq_iff_eq, Nat.max_eq_zero_iff] at ha hb ⊢
    exact ⟨fun ⟨h1, h2⟩ => ⟨ha.mp h1, hb.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ha.mpr h1, hb.mpr h2⟩⟩
  | .imax a b => by
    have hb := evalUniv_profile_zero ls b
    rw [Bool.eq_iff_iff] at hb ⊢
    simp only [IxCC.Src.evalUniv, beq_iff_eq] at hb ⊢
    by_cases hbz : IxCC.Src.evalUniv ls b = 0
    · have hbz' : IxCC.Src.evalUniv (ls.map fun x => if x = 0 then 0 else 1) b = 0 := hb.mp hbz
      simp [hbz, hbz']
    · have hbz' : IxCC.Src.evalUniv (ls.map fun x => if x = 0 then 0 else 1) b ≠ 0 :=
        fun h => hbz (hb.mpr h)
      simp [hbz, hbz']
  | .var i => by
    simp only [IxCC.Src.evalUniv, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ls[i.toNat]? with
    | none => simp
    | some n =>
      cases n with
      | zero => simp
      | succ _ => simp

/-- **Soundness of `csimpOkClosedB`**: `Ok p ann` is preserved across `.csimp` redirects in `Sl`. -/
theorem csimpOkClosed_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (h : csimpOkClosedB p ann Sl = true) {c g thm : CId} {us : List IxCC.Ixon.Univ}
    {ls : Levels} (hc : c ∈ Sl) (hr : p.table.resolveOf c = some (.csimp g us thm))
    (hOk : Ok p ann c ls) :
    Ok p ann g (us.map (IxCC.Src.evalUniv ls)) := by
  obtain ⟨hlen, r, hrc, hirr⟩ := hOk
  have h1 := List.all_eq_true.mp h c hc
  simp only [hr] at h1
  have hprof := List.all_eq_true.mp h1 (IxCC.Src.profileOf ls)
    (mem_profiles _ _ (by rw [IxCC.Src.profileOf, List.length_map, hlen]))
  rw [hrc] at hprof
  rw [irrAt_profile] at hirr
  simp only [hirr, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hprof
  obtain ⟨hus, hg⟩ := hprof
  cases hrg : constClass ann g with
  | none => rw [hrg] at hg; cases hg
  | some r' =>
    rw [hrg] at hg
    refine ⟨by rw [List.length_map, hus], r', hrg, ?_⟩
    have hListEq : (IxCC.Src.profileOf ls).map (fun b => if b then 0 else 1) =
        ls.map (fun x => if x = 0 then 0 else 1) := by
      simp [IxCC.Src.profileOf]
    have hprofEq : IxCC.Src.profileOf (us.map (IxCC.Src.evalUniv ls)) =
        IxCC.Src.profileOf (us.map (IxCC.Src.evalUniv
          ((IxCC.Src.profileOf ls).map fun b => if b then 0 else 1))) := by
      rw [hListEq]
      simp only [IxCC.Src.profileOf, List.map_map]
      apply List.map_congr_left
      intro u _
      exact evalUniv_profile_zero ls u
    simp only [IxCC.Src.Rel.irrAt]
    rw [IxCC.Src.PropWhen.holds_profile, hprofEq, ← IxCC.Src.PropWhen.holds_profile]
    simpa using hg

section CsimpSem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **`.csimp` model-value equality (`S1-06`)**: in every `Model V env`, if `f` has a checked
`.csimp g us thm` entry (`CsimpShape env κ lpsOf f g us thm`), then `M.cval (κ f) φ` equals
`M.cval (κ g) (Level.substFn φ (lpsOf g) lsG)` for the exact matching kernel levels `lsG`. -/
theorem csimp_cval_eq (M : Model V env) {κ : CId → KKey} {lpsOf : CId → List Nat}
    {f g thm : CId} {us : List IxCC.Ixon.Univ}
    (hShape : CsimpShape env κ lpsOf f g us thm) (φ : LevelParam → Nat) :
    ∃ lsG : List Level,
      us.length = lsG.length ∧
      lsG.length = (lpsOf g).length ∧
      (∀ (i : Nat) (u' : IxCC.Ixon.Univ) (l' : Level),
        us[i]? = some u' → lsG[i]? = some l' → UnivCorr (lpsOf f) u' l') ∧
      M.cval (κ f) φ = M.cval (κ g) (Level.substFn φ (lpsOf g) lsG) := by
  obtain ⟨ciF, hfF, hlpF⟩ := hShape.fStored
  obtain ⟨ciG, hfG, hlpG⟩ := hShape.gStored
  obtain ⟨cvT, pf, u, T, lsG, hfT, _, htyT, hlen1, hlen2, hcorr⟩ := hShape.thmStored
  obtain ⟨XT, hXT, hmemT⟩ := mem_key M hfT φ (fun _ => empty)
  simp only [ConstantInfo.toConstantVal] at hXT
  rw [htyT] at hXT
  obtain ⟨x, hfx, hgx⟩ := eq_of_inhabited M hShape.eqBasis hXT hmemT
  have hdenF : Denotes M.cval env φ (fun _ => empty)
      (.const (κ f) ((lpsOf f).map Level.param)) (M.cval (κ f) φ) := by
    have h1 : Denotes M.cval env φ (fun _ => empty)
        (.const (κ f) ((lpsOf f).map Level.param))
        (M.cval (κ f) (Level.substFn φ ciF.toConstantVal.levelParams ((lpsOf f).map Level.param))) :=
      Denotes.const hfF (by simp [hlpF])
    rw [hlpF, substFn_self] at h1
    exact h1
  have hdenG : Denotes M.cval env φ (fun _ => empty)
      (.const (κ g) lsG) (M.cval (κ g) (Level.substFn φ (lpsOf g) lsG)) := by
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := fun _ => empty)
      hfG (by rw [hlpG]; exact hlen2)
    rwa [hlpG] at h1
  have hEqF : x = M.cval (κ f) φ := Denotes_functional hfx hdenF
  have hEqG : x = M.cval (κ g) (Level.substFn φ (lpsOf g) lsG) := Denotes_functional hgx hdenG
  exact ⟨lsG, hlen1, hlen2, hcorr, hEqF.symm.trans hEqG⟩

/-- One step of `evalConst` at a `.csimp` redirect. -/
theorem csimp_evalConst_step {p : Program} {k : Nat} {ls : Levels} {c g thm : CId}
    {us : List IxCC.Ixon.Univ} {v : Value}
    (hr : p.table.resolveOf c = some (.csimp g us thm))
    (hev : IxCC.Src.evalConst p (k + 1) ls c = .ok v) :
    IxCC.Src.evalConst p k (us.map (IxCC.Src.evalUniv ls)) g = .ok v := by
  rw [IxCC.Src.evalConst_eq, hr] at hev
  simp only [later_succ] at hev
  rw [IxCC.Src.eval_const] at hev
  exact hev

/-- Helper: following `csimpChainB` for at most `fuel` steps reaches a non-`.csimp` constant
in `Sl` with equal `M.cval` and matching `LvAt`. -/
private theorem csimp_chain_resolves_aux (M : Model V env) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId}
    (hCG : CsimpGround p env κ lpsOf Sl) {start : CId} :
    ∀ (fuel : Nat) (c : CId) (ls : Levels) (φ : LevelParam → Nat),
      c ∈ Sl → LvAt φ (lpsOf c) ls → csimpChainB p Sl start fuel c = true →
      ∃ (g : CId) (ls' : Levels) (φ' : LevelParam → Nat),
        g ∈ Sl ∧
        (∀ g2 us2 thm2, p.table.resolveOf g ≠ some (.csimp g2 us2 thm2)) ∧
        LvAt φ' (lpsOf g) ls' ∧
        M.cval (κ c) φ = M.cval (κ g) φ'
  | 0, _, _, _, _, _, hch => by simp [csimpChainB] at hch
  | fuel + 1, c, ls, φ, hc, hlv, hch => by
    cases hr : p.table.resolveOf c with
    | none =>
      exact ⟨c, ls, φ, hc, (fun _ _ _ h => by rw [hr] at h; cases h), hlv, rfl⟩
    | some res =>
      cases res with
      | csimp g us thm =>
        simp only [csimpChainB, hr, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hch
        obtain ⟨⟨hgSl, _⟩, hch'⟩ := hch
        obtain ⟨_, _, hndG, hShape⟩ := hCG.entry c g us thm hc hr
        obtain ⟨lsG, hlen1, hlen2, hcorr, hcvalEq⟩ := csimp_cval_eq M hShape φ
        have hlvG := lvAt_inst hlv hndG hlen1 hlen2 hcorr
        obtain ⟨g', ls', φ', hg'Sl, hnoC, hlv', hcvalEq'⟩ :=
          csimp_chain_resolves_aux M hCG fuel g (us.map (IxCC.Src.evalUniv ls))
            (Level.substFn φ (lpsOf g) lsG) hgSl hlvG hch'
        exact ⟨g', ls', φ', hg'Sl, hnoC, hlv', hcvalEq.trans hcvalEq'⟩
      | _ =>
        exact ⟨c, ls, φ, hc, (fun _ _ _ h => by rw [hr] at h; cases h), hlv, rfl⟩

/-- **Acyclic `.csimp` chains always terminate at a non-`.csimp` constant in `Sl` with identical
model value**: combines `csimpAcyclicB` (`CsimpGround.acyclic`) with `csimp_cval_eq`. -/
theorem csimp_chain_resolves (M : Model V env) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId}
    (hCG : CsimpGround p env κ lpsOf Sl) {c : CId} {ls : Levels} {φ : LevelParam → Nat}
    (hc : c ∈ Sl) (hlv : LvAt φ (lpsOf c) ls) :
    ∃ (g : CId) (ls' : Levels) (φ' : LevelParam → Nat),
      g ∈ Sl ∧
      (∀ g2 us2 thm2, p.table.resolveOf g ≠ some (.csimp g2 us2 thm2)) ∧
      LvAt φ' (lpsOf g) ls' ∧
      M.cval (κ c) φ = M.cval (κ g) φ' :=
  csimp_chain_resolves_aux M hCG (Sl.length + 1) c ls φ hc hlv (hCG.acyclic c hc)

/-- **`evalConst` preservation across `.csimp` redirects (`S1-06`)**: given `CsimpGround` on `Sl`,
`Ok`-preservation across `.csimp` redirects, and `RelV` soundness for non-`.csimp` constants in
`Sl`, redirecting `IxCC.Src.evalConst` along any `.csimp` chain preserves `RelV` for every clock
`k : Nat`. -/
theorem csimp_evalConst_relV (M : Model V env) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId} {Ok : CId → Levels → Prop}
    (hCG : CsimpGround p env κ lpsOf Sl)
    (hOkStep : ∀ c g us thm ls, c ∈ Sl → p.table.resolveOf c = some (.csimp g us thm) →
      Ok c ls → Ok g (us.map (IxCC.Src.evalUniv ls)))
    (hBase : ∀ k' ls' g' v' φ',
      (∀ g2 us2 thm2, p.table.resolveOf g' ≠ some (.csimp g2 us2 thm2)) →
      IxCC.Src.evalConst p k' ls' g' = .ok v' → g' ∈ Sl → Ok g' ls' → LvAt φ' (lpsOf g') ls' →
      RelV M p κ lpsOf (· ∈ Sl) Ok v' (M.cval (κ g') φ')) :
    ∀ (k : Nat) (ls : Levels) (c : CId) (v : Value) (φ : LevelParam → Nat),
      IxCC.Src.evalConst p k ls c = .ok v → c ∈ Sl → Ok c ls → LvAt φ (lpsOf c) ls →
      RelV M p κ lpsOf (· ∈ Sl) Ok v (M.cval (κ c) φ) := by
  intro k
  induction k with
  | zero =>
    intro ls c v φ hev hc hok hlv
    cases hr : p.table.resolveOf c with
    | none =>
      exact hBase 0 ls c v φ (fun _ _ _ h => by rw [hr] at h; cases h) hev hc hok hlv
    | some res =>
      cases res with
      | csimp g us thm =>
        simp only [IxCC.Src.evalConst_eq, hr, later_zero] at hev
        cases hev
      | _ =>
        exact hBase 0 ls c v φ (fun _ _ _ h => by rw [hr] at h; cases h) hev hc hok hlv
  | succ k ih =>
    intro ls c v φ hev hc hok hlv
    cases hr : p.table.resolveOf c with
    | none =>
      exact hBase (k + 1) ls c v φ (fun _ _ _ h => by rw [hr] at h; cases h) hev hc hok hlv
    | some res =>
      cases res with
      | csimp g us thm =>
        have hstep := csimp_evalConst_step hr hev
        obtain ⟨hgSl, _, hndG, hShape⟩ := hCG.entry c g us thm hc hr
        obtain ⟨lsG, hlen1, hlen2, hcorr, hcvalEq⟩ := csimp_cval_eq M hShape φ
        have hlvG := lvAt_inst hlv hndG hlen1 hlen2 hcorr
        have hokG := hOkStep c g us thm ls hc hr hok
        rw [hcvalEq]
        exact ih (us.map (IxCC.Src.evalUniv ls)) g v (Level.substFn φ (lpsOf g) lsG)
          hstep hgSl hokG hlvG
      | _ =>
        exact hBase (k + 1) ls c v φ (fun _ _ _ h => by rw [hr] at h; cases h) hev hc hok hlv

end CsimpSem

/-! ## Part 2: `Quot.mk` & `Quot.lift` Grounding (`S1-07`) -/

/-- **Soundness of `quotOkAllB`**: every constant in `Sl` satisfies `QuotDeclOk`. -/
theorem quotOkB_sound {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} (h : quotOkAllB p env κ lpsOf Sl = true) :
    ∀ c, c ∈ Sl → QuotDeclOk p env κ lpsOf c :=
  fun c hc => quotDeclOk_of_check (List.all_eq_true.mp h c hc)

/-- **Soundness of `quotInstUniformB`**: if `quotInstUniformB p Inst = true`, every `Quot.mk`
instance `(c', lsc) ∈ Inst` has level `[ls.getD 0 0]` matching any `Quot.lift` instance
`(c, ls) ∈ Inst`. -/
theorem quotInstUniform_of_check {p : Program} {Inst : List (CId × Levels)}
    (h : quotInstUniformB p Inst = true) {c c' : CId} {ls lsc : Levels}
    {lv : Nat} {ty : Term}
    (hc : (c, ls) ∈ Inst) (hd : p.decl? c = some (.quot .lift lv ty))
    (hc' : (c', lsc) ∈ Inst) (hq : p.isQuotCtor c' = true) :
    lsc = [ls.getD 0 0] := by
  have h1 := List.all_eq_true.mp h (c, ls) hc
  simp only [hd] at h1
  have h2 := List.all_eq_true.mp h1 (c', lsc) hc'
  unfold Program.isQuotCtor at hq
  split at hq
  · rename_i lv' ty' hd'
    simp only [hd', beq_iff_eq] at h2
    exact h2
  · cases hq

section QuotSem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **F7 (`Quot.mk`) grounding (`S1-07`)**: when `IxCC.Src.fire` fires `.quotMk c` on three slots
`[α, r, a]`, the resulting `.con c ls [α, r] [va]` value satisfies `RelV` with `Quot.mk`'s
denotation in every `Model V env`. -/
theorem quotMk_fire_relV (M : Model V env) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop}
    {k : Nat} {c : CId} {ls : Levels} {args : List Slot} {v : Value}
    {φ : LevelParam → Nat} {cvMk : ConstantVal .anon} {ρ σ : BVarIdx → V} {R : KExpr}
    {As : List V} {lv : Nat} {ty : Term}
    (hForce : ForceP M p κ lpsOf S Ok k)
    (hSc : S c) (hLv : LvAt φ (lpsOf c) ls) (hOk : lpsOf c = [] ∨ Ok c ls)
    (hd : p.decl? c = some (.quot .ctor lv ty))
    (hQ : QuotDeclOk p env κ lpsOf c)
    (hfMk : env.find? quotMkName = some (.ctorInfo cvMk 2 1))
    (hFire : IxCC.Src.fire p k (.quotMk c) ls args = .ok v)
    (hRs : RelSlots M p κ lpsOf S Ok args As)
    (hFit : Fits M.cval env φ ρ cvMk.type As σ R) :
    RelV M p κ lpsOf S Ok v (As.foldl app (M.cval (κ c) φ)) := by
  obtain ⟨hKey, _, _, _⟩ := hQ .ctor lv ty hd
  simp only [quotKindKey] at hKey
  rw [IxCC.Src.fire_quotMk] at hFire
  cases hRs with
  | nil => simp at hFire
  | cons hα hRs1 =>
    cases hRs1 with
    | nil => simp at hFire
    | cons hr hRs2 =>
      cases hRs2 with
      | nil => simp at hFire
      | cons ha hRs3 =>
        cases hRs3 with
        | cons _ _ => simp at hFire
        | nil =>
          obtain ⟨va, hva, hveq⟩ := Result.bind_eq_ok_iff.mp hFire
          cases hveq
          have hRelVa := hForce _ _ _ hva ha
          have hfC : env.find? (κ c) = some (.ctorInfo cvMk 2 1) := by rw [hKey]; exact hfMk
          have hcon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
            (Ps := [_, _]) (Fs := [_]) hSc hLv hfC rfl rfl
            (.cons hα (.cons hr .nil)) (.cons hRelVa .nil) (by simpa using hFit) hOk
          simpa using hcon

/-- Helper: `quotRelK mr1 mr2` (with `mr1.pw = .never`, `mr2.pw = .never`) denotes the exact same
relation space `piR 1 A' (fun _ => piR 1 A' (fun _ => univ 0))` under any `(φ, ρ)` holding `A'` at
index 0. -/
private theorem den_quotRelK (M : Model V env) {mr1 mr2 : BinderMeta}
    (hmr1 : mr1.pw = .never) (hmr2 : mr2.pw = .never)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (A' : V) :
    Denotes M.cval env φ (push A' ρ) (quotRelK mr1 mr2)
      (piR 1 A' fun _ => piR 1 A' fun _ => (univ 0 : V)) := by
  unfold quotRelK
  have hr1 : regime φ mr1.pw = 1 := by rw [hmr1, regime_never]
  have hr2 : regime φ mr2.pw = 1 := by rw [hmr2, regime_never]
  rw [den_pi]
  refine ⟨A', fun _ => piR 1 A' fun _ => (univ 0 : V), .bvar, ?_, ?_, by rw [hr1]⟩
  · intro x _
    rw [den_pi]
    refine ⟨A', fun _ => (univ 0 : V), .bvar, fun _ _ => by rw [den_sort]; rfl, ?_, by rw [hr2]⟩
    intro h0; rw [hr2] at h0; cases h0
  · intro h0; rw [hr1] at h0; cases h0

/-- Transport a 3-argument `Fits` of `Quot.mk`'s stored type from assignment `ψ` to `φ` through
level instantiation `[uMk] ↦ [.param u]` when `φ u = ψ uMk`. -/
private theorem fits_quotMk_substLevel (M : Model V env)
    {cvMk : ConstantVal .anon} {uMk u : LevelParam} {m1 m2 m3 mr1 mr2 : BinderMeta}
    (hlp : cvMk.levelParams = [uMk])
    (hmr1 : mr1.pw = .never) (hmr2 : mr2.pw = .never)
    (hty : cvMk.type = .forallE (.sort (.param uMk))
      (.forallE (quotRelK mr1 mr2)
        (.forallE (.bvar 1) (.app (.app (.const quotName [.param uMk]) (.bvar 2)) (.bvar 1)) m3) m2) m1)
    {φ ψ : LevelParam → Nat} (hEqU : φ u = ψ uMk)
    {ρc ρ σc : BVarIdx → V} {Rc : KExpr} {ys : List V}
    (hFit : Fits M.cval env ψ ρc cvMk.type ys σc Rc) (hlen : ys.length = 3) :
    ∃ σC RC, Fits M.cval env φ ρ (cvMk.type.instantiateLevelParams cvMk.levelParams [.param u])
      ys σC RC := by
  rcases ys with _ | ⟨A', _ | ⟨R', _ | ⟨Xa, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      rw [hty] at hFit
      cases hFit with
      | cons hD1 hA' hF2 =>
        cases hF2 with
        | cons hD2 hR' hF3 =>
          cases hF3 with
          | cons hD3 hXa _ =>
            have hA'U : A' ∈ˢ (univ (φ u) : V) := by
              rw [den_sort.mp hD1] at hA'
              simpa [Level.eval, hEqU] using hA'
            have hR'M : R' ∈ˢ (piR 1 A' fun _ => piR 1 A' fun _ => (univ 0 : V)) := by
              have hEqRel := Denotes_functional hD2 (den_quotRelK M hmr1 hmr2 ψ ρc A')
              rwa [hEqRel] at hR'
            have hXaM : Xa ∈ˢ A' := by
              rwa [den_bvar.mp hD3] at hXa
            have hSubU : Level.subst [uMk] [.param u] (.param uMk) = .param u := by
              simp [Level.subst, Level.subst.go]
            have hSubZ : Level.subst [uMk] [.param u] .zero = .zero := by
              simp [Level.subst]
            have hSubPW : Level.substPW [uMk] [.param u] PropWhen.never = PropWhen.never := rfl
            refine ⟨push Xa (push R' (push A' ρ)),
              .app (.app (.const quotName [.param u]) (.bvar 2)) (.bvar 1), ?_⟩
            rw [hty, hlp]
            simp only [Expr.instantiateLevelParams, quotRelK, List.map_cons, List.map_nil,
              hSubU, hSubZ, hmr1, hmr2, hSubPW]
            exact .cons (by rw [den_sort]; rfl) hA'U
              (.cons (den_quotRelK M (mr1 := { mr1 with pw := .never })
                (mr2 := { mr2 with pw := .never }) rfl rfl φ ρ A') hR'M
                (.cons .bvar hXaM .nil))

/-- **Model-level `Quot.lift` / `Quot.mk` ι-reduction law in every `Model V env` (`S1-07`)**:
in any `Model V env` with `QuotBasis env`, `Quot.lift α r β f h (Quot.mk α' r' a) = f a`, with
`f ∈ˢ piR (regime φ m6.pw) α (fun _ => β)` and `a ∈ˢ α`, whenever the eliminator's return sort is
not `Prop` (`regime φ m6.pw ≠ 0`) and `Quot.mk`'s universe agrees with `Quot.lift`'s `u`. -/
theorem quotLift_mk_model_eq (M : Model V env) (hcv : CvalParams M) (hι : IotaLaw M.cval env)
    {cvMk cvLift : ConstantVal .anon} {uMk u v : LevelParam} {krl : RecRule .anon}
    {m1 m2 m3 m4 m5 m6 mr1 mr2 mf mh1 mh2 mh3 : BinderMeta}
    {mk1 mk2 mk3 mkr1 mkr2 : BinderMeta} {bs : List (KExpr × BinderMeta)}
    (hfMk : env.find? quotMkName = some (.ctorInfo cvMk 2 1))
    (hlpMk : cvMk.levelParams = [uMk])
    (hmkr1 : mkr1.pw = .never) (hmkr2 : mkr2.pw = .never)
    (htyMk : cvMk.type = .forallE (.sort (.param uMk))
      (.forallE (quotRelK mkr1 mkr2)
        (.forallE (.bvar 1) (.app (.app (.const quotName [.param uMk]) (.bvar 2)) (.bvar 1)) mk3) mk2) mk1)
    (hfLift : env.find? quotLiftName = some (.recInfo cvLift 5 5 [krl]))
    (htyLift : cvLift.type =
      .forallE (.sort (.param u))
        (.forallE (quotRelK mr1 mr2)
          (.forallE (.sort (.param v))
            (.forallE (.forallE (.bvar 2) (.bvar 1) mf)
              (.forallE (quotLiftHK v mh1 mh2 mh3)
                (.forallE (.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3))
                  (.bvar 3) m6) m5) m4) m3) m2) m1)
    (hmf : mf.pw = m6.pw)
    (hctor : krl.ctor = quotMkName) (hcmp : krl.compareParams = false)
    (hrhs : krl.rhs = lamTele bs (.app (.bvar 2) (.bvar 0)))
    (hbsLen : bs.length = 6) (hbsReg : ∀ bm ∈ bs, bm.2.pw = m6.pw)
    (hbs5 : bs[5]?.map Prod.fst = some (.bvar 4))
    {φ ψ : LevelParam → Nat} (hEqU : φ u = ψ uMk) (hReg : regime φ m6.pw ≠ 0)
    {ρ σ ρc σc : BVarIdx → V} {Rt Rc : KExpr}
    {A R B F H Xa : V} {Ps : List V} (hPsLen : Ps.length = 2)
    (hFitLift : Fits M.cval env φ ρ cvLift.type
      [A, R, B, F, H, (Ps ++ [Xa]).foldl app (M.cval quotMkName ψ)] σ Rt)
    (hFitMk : Fits M.cval env ψ ρc cvMk.type (Ps ++ [Xa]) σc Rc) :
    [A, R, B, F, H, (Ps ++ [Xa]).foldl app (M.cval quotMkName ψ)].foldl app (M.cval quotLiftName φ)
      = app F Xa ∧
    F ∈ˢ piR (regime φ m6.pw) A (fun _ => B) ∧
    Xa ∈ˢ A := by
  -- Extract `F ∈ˢ piR (regime φ m6.pw) A (fun _ => B)` from `hFitLift`
  have hFmem : F ∈ˢ piR (regime φ m6.pw) A (fun _ => B) := by
    have hF := hFitLift
    rw [htyLift] at hF
    cases hF with
    | cons _ _ hF1 =>
      cases hF1 with
      | cons _ _ hF2 =>
        cases hF2 with
        | cons _ _ hF3 =>
          cases hF3 with
          | cons hDf hFm _ =>
            obtain ⟨DA, Bf, hDA, hBf, _, hEqDf⟩ := den_pi.mp hDf
            have hDAeq : DA = A := den_bvar.mp hDA
            subst hDAeq
            have hBfEq : ∀ x, x ∈ˢ DA → Bf x = B := fun x hx => den_bvar.mp (hBf x hx)
            have hPiEq : piR (regime φ mf.pw) DA Bf = piR (regime φ m6.pw) DA (fun _ => B) := by
              rw [hmf]
              exact piR_congr hBfEq
            rw [hEqDf, hPiEq] at hFm
            exact hFm
  -- Transport `Quot.mk` denotation and `Fits` to `(φ, [.param u])`
  have hK : Denotes M.cval env φ ρ (.const krl.ctor [.param u]) (M.cval quotMkName ψ) := by
    rw [hctor]
    have h1 : Denotes M.cval env φ ρ (.const quotMkName [.param u])
        (M.cval quotMkName (Level.substFn φ cvMk.levelParams [.param u])) :=
      Denotes.const (ci := .ctorInfo cvMk 2 1) hfMk (by simp [ConstantInfo.toConstantVal, hlpMk])
    have hcvEq : M.cval quotMkName (Level.substFn φ cvMk.levelParams [.param u]) =
        M.cval quotMkName ψ :=
      hcv quotMkName (.ctorInfo cvMk 2 1) hfMk _ ψ fun q hq => by
        simp only [ConstantInfo.toConstantVal, hlpMk, List.mem_singleton] at hq
        subst hq
        simp [hlpMk, Level.substFn, Level.eval, hEqU]
    rwa [hcvEq] at h1
  have hysLen : (Ps ++ [Xa]).length = 3 := by simp [hPsLen]
  obtain ⟨σC, RC, hFitK⟩ :=
    fits_quotMk_substLevel M (ρ := ρ) hlpMk hmkr1 hmkr2 htyMk hEqU hFitMk hysLen
  have hpb : piBody 5 cvLift.type =
      .forallE (.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3)) (.bvar 3) m6 := by
    rw [htyLift]; rfl
  have hdom : (Expr.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3) : KExpr).getAppFn =
      Expr.const quotName [.param u] := rfl
  obtain ⟨_, Y, _, hY, hEqY, hFitsRule⟩ :=
    paramsBlindIotaG (nP := 2) (nF := 1) M hι hfLift (List.mem_singleton_self _) hcmp
      (by rw [hctor]; exact hfMk) hrhs (by omega)
      (fun bm hbm => by rw [hbsReg bm hbm]; exact hReg)
      hFitLift rfl hpb hdom hK hFitK (by omega) rfl
  have hDrop : (Ps ++ [Xa]).drop 2 = [Xa] := by
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hArgsEq : [A, R, B, F, H, (Ps ++ [Xa]).foldl app (M.cval quotMkName ψ)].take 5 ++
      (Ps ++ [Xa]).drop 2 = [A, R, B, F, H, Xa] := by
    simp [hDrop]
  rw [hArgsEq] at hY hFitsRule
  -- Body `.app (.bvar 2) (.bvar 0)` in `[A, R, B, F, H, Xa]` denotes `app F Xa`
  have hBodyD : Denotes M.cval env φ (pushAll [A, R, B, F, H, Xa] ρ)
      (.app (.bvar 2) (.bvar 0)) (app F Xa) := by
    have h2 : pushAll [A, R, B, F, H, Xa] ρ 2 = F := by
      have := pushAll_rev [A, R, B, F, H, Xa] ρ 3 (by simp)
      simpa using this
    have h0 : pushAll [A, R, B, F, H, Xa] ρ 0 = Xa := by
      have := pushAll_rev [A, R, B, F, H, Xa] ρ 5 (by simp)
      simpa using this
    exact .app (h2 ▸ .bvar) (h0 ▸ .bvar)
  have hYeq : Y = app F Xa := Denotes_functional hY hBodyD
  -- Extract `Xa ∈ˢ A` from the 6th binder of `hFitsRule`
  have hXaA : Xa ∈ˢ A := by
    have hRF := hFitsRule (.sort .zero)
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, restB⟩⟩⟩⟩⟩⟩
    · simp at hbsLen
    · simp at hbsLen
    · simp at hbsLen
    · simp at hbsLen
    · simp at hbsLen
    · simp at hbsLen
    · cases restB with
      | cons _ _ => simp at hbsLen
      | nil =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq] at hbs5
        simp only [piTele] at hRF
        cases hRF with
        | cons _ _ hR1 =>
          cases hR1 with
          | cons _ _ hR2 =>
            cases hR2 with
            | cons _ _ hR3 =>
              cases hR3 with
              | cons _ _ hR4 =>
                cases hR4 with
                | cons _ _ hR5 =>
                  cases hR5 with
                  | cons hD5 hXaMem _ =>
                    rw [hbs5] at hD5
                    rw [den_bvar.mp hD5] at hXaMem
                    simpa [push] using hXaMem
  exact ⟨hEqY.trans hYeq, hFmem, hXaA⟩

/-- **F8 (`Quot.lift`) grounding (`S1-07`)**: when `IxCC.Src.fire` fires `.quotLift c` on six slots
`[α, r, β, f, h, q]` where `q` forces to a `Quot.mk` value `.con c' lsc ps [a]`, the result
(`apply p k fv (.val a)`) satisfies `RelV` with `Quot.lift`'s denotation in every `Model V env`
with `QuotBasis env`. -/
theorem quotLift_fire_relV (M : Model V env) (hcv : CvalParams M) (hι : IotaLaw M.cval env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {S : CId → Prop}
    {Ok : CId → Levels → Prop}
    {k : Nat} {c : CId} {ls : Levels} {args : List Slot} {v : Value}
    {φ : LevelParam → Nat} {cvLift : ConstantVal .anon} {krl : RecRule .anon}
    {ρ σ : BVarIdx → V} {R : KExpr} {As : List V} {lv : Nat} {ty : Term}
    (hForce : ForceP M p κ lpsOf S Ok k)
    (hApply : ApplyP M p κ lpsOf S Ok k)
    (hQBasis : QuotBasis env)
    (hQDecl : ∀ d, S d → QuotDeclOk p env κ lpsOf d)
    (hStored : ∀ d, S d → ∃ ci, env.find? (κ d) = some ci ∧ ci.toConstantVal.levelParams = lpsOf d)
    (hSc : S c) (hLv : LvAt φ (lpsOf c) ls)
    (hd : p.decl? c = some (.quot .lift lv ty))
    (hfLift : env.find? quotLiftName = some (.recInfo cvLift 5 5 [krl]))
    (hFire : IxCC.Src.fire p (k + 1) (.quotLift c) ls args = .ok v)
    (hRs : RelSlots M p κ lpsOf S Ok args As)
    (hFit : Fits M.cval env φ ρ cvLift.type As σ R)
    (hLast : LastSiteOk (M.cval (κ c) φ) As)
    (hAgree : ∀ c' lsc, S c' → p.isQuotCtor c' = true → (lpsOf c' = [] ∨ Ok c' lsc) →
      lsc = [ls.getD 0 0]) :
    RelV M p κ lpsOf S Ok v (As.foldl app (M.cval (κ c) φ)) := by
  -- Extract `Quot.lift` key and stored shape from `QuotBasis` / `QuotDeclOk`
  obtain ⟨hKeyLift, _, _, _⟩ := hQDecl c hSc .lift lv ty hd
  simp only [quotKindKey] at hKeyLift
  obtain ⟨cvL', u, vP, krl', m1, m2, m3, m4, m5, m6, mr1, mr2, mf, mh1, mh2, mh3, bs,
    hfL', hlpL', _, htyL', hmf, hctor, _, hcmp, hrhs, hbsLen, hbsReg, hbs5⟩ := hQBasis.quotLift
  rw [hfLift] at hfL'
  cases hfL'
  obtain ⟨cvMk, uMk, mk1, mk2, mk3, mkr1, mkr2, hfMk, hlpMk, hmkr1, hmkr2, htyMk⟩ := hQBasis.quotMk
  -- Unfold `fire_quotLift` and invert `RelSlots` on the 6 arguments
  rw [IxCC.Src.fire_quotLift, later_succ] at hFire
  cases hRs with
  | nil => simp at hFire
  | @cons sα _ A _ _ hRs1 =>
    cases hRs1 with
    | nil => simp at hFire
    | @cons sr _ Rval _ _ hRs2 =>
      cases hRs2 with
      | nil => simp at hFire
      | @cons sβ _ B _ _ hRs3 =>
        cases hRs3 with
        | nil => simp at hFire
        | @cons sf _ F _ hsf hRs4 =>
          cases hRs4 with
          | nil => simp at hFire
          | @cons sh _ H _ _ hRs5 =>
            cases hRs5 with
            | nil => simp at hFire
            | @cons sq _ Q _ hsq hRs6 =>
              cases hRs6 with
              | cons _ _ => simp at hFire
              | nil =>
                obtain ⟨qv, hfq, hrest⟩ := Result.bind_eq_ok_iff.mp hFire
                cases qv with
                | con c' lsc ps fs =>
                  cases fs with
                  | nil => simp at hrest
                  | cons a restF =>
                    cases restF with
                    | cons _ _ => simp at hrest
                    | nil =>
                      cases hqc : p.isQuotCtor c' with
                      | false => simp [hqc] at hrest
                      | true =>
                        simp only [hqc, ↓reduceIte] at hrest
                        obtain ⟨fv, hff, happ⟩ := Result.bind_eq_ok_iff.mp hrest
                        have hRelF : RelV M p κ lpsOf S Ok fv F := hForce sf fv F hff hsf
                        have hRelQ : RelV M p κ lpsOf S Ok (.con c' lsc ps [a]) Q :=
                          hForce sq _ Q hfq hsq
                        -- Invert `hRelQ` to get `Q = (Ps ++ [Xa]).foldl app (M.cval quotMkName ψ)`
                        cases hRelQ with
                        | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc hSc' hLvc' hfC' hPsL hFsL _ hFs hFitC' hOkC' =>
                          -- Identify `c'` as `Quot.mk` via `isQuotCtor` and `QuotDeclOk`
                          have hDeclC' : ∃ lv' ty', p.decl? c' = some (.quot .ctor lv' ty') := by
                            unfold Program.isQuotCtor at hqc
                            split at hqc
                            · rename_i lv' ty' hd'; exact ⟨lv', ty', hd'⟩
                            · cases hqc
                          obtain ⟨lv', ty', hdC'⟩ := hDeclC'
                          obtain ⟨hKeyC', _, _, _⟩ := hQDecl c' hSc' .ctor lv' ty' hdC'
                          simp only [quotKindKey] at hKeyC'
                          rw [hKeyC', hfMk] at hfC'
                          cases hfC'
                          cases hFs with
                          | @cons _ _ Xa _ hRelA hFsNil =>
                            cases hFsNil
                            -- Level agreement `φ u = ψ uMk`
                            have hLscEq : lsc = [ls.getD 0 0] := hAgree c' lsc hSc' hqc hOkC'
                            obtain ⟨ciL, hfciL, hlpciL⟩ := hStored c hSc
                            rw [hKeyLift, hfLift] at hfciL; cases hfciL
                            simp only [ConstantInfo.toConstantVal, hlpL'] at hlpciL
                            obtain ⟨ciMk, hfciMk, hlpciMk⟩ := hStored c' hSc'
                            rw [hKeyC', hfMk] at hfciMk; cases hfciMk
                            simp only [ConstantInfo.toConstantVal, hlpMk] at hlpciMk
                            have hEqU : φ u = ψ uMk := by
                              have h1 : φ u = ls.getD 0 0 := hLv 0 u (by rw [← hlpciL]; rfl)
                              have h2 : ψ uMk = lsc.getD 0 0 := hLvc' 0 uMk (by rw [← hlpciMk]; rfl)
                              rw [h1, h2, hLscEq]; rfl
                            -- Extract `regime φ m6.pw ≠ 0` from `LastSiteOk` via `last_regime`
                            have hReg : regime φ m6.pw ≠ 0 := by
                              obtain ⟨vS, AS, BS, hvS, hMemS, _⟩ :=
                                hLast [A, Rval, B, F, H] ((Ps ++ [Xa]).foldl app (M.cval (κ c') ψ)) rfl
                              obtain ⟨TT, hTT, hHmem⟩ := mem_key M hfLift φ ρ
                              have hSplit : [A, Rval, B, F, H, (Ps ++ [Xa]).foldl app (M.cval (κ c') ψ)] =
                                  [A, Rval, B, F, H] ++ [(Ps ++ [Xa]).foldl app (M.cval (κ c') ψ)] := rfl
                              rw [hSplit] at hFit
                              obtain ⟨σ5, R5, hFit5, _⟩ := fits_append hFit
                              have hR5 : R5 = .forallE (.app (.app (.const quotName [.param u]) (.bvar 4)) (.bvar 3))
                                  (.bvar 3) m6 := by
                                rw [fits_piBody hFit5, show [A, Rval, B, F, H].length = 5 from rfl, htyL']
                                rfl
                              rw [hR5] at hFit5
                              rw [hKeyLift] at hMemS
                              exact last_regime hFit5 hTT hHmem hvS hMemS
                            -- Apply `quotLift_mk_model_eq` and `ApplyP`
                            rw [hKeyC'] at hFit ⊢
                            rw [hKeyLift]
                            obtain ⟨hEqApp, hFmem, hXaA⟩ :=
                              quotLift_mk_model_eq M hcv hι hfMk hlpMk hmkr1 hmkr2 htyMk
                                hfLift htyL' hmf hctor hcmp hrhs hbsLen hbsReg hbs5
                                hEqU hReg hPsL hFit hFitC'
                            rw [hEqApp]
                            exact hApply fv (.val a) v F Xa (regime φ m6.pw) A (fun _ => B)
                              happ hRelF (.val hRelA) hReg hFmem hXaA
                | _ => simp at hrest

end QuotSem

/-! ## Part 3: Pin-Independence Theorems (`S1-12`) -/

/-- **Direct kernel-environment verification of base pinned constants (`PinsVerifiedBase`)**:
every pinned constant used by `Nat`, `Bool`, `Eq`, and `.prim` operations has its exact kernel
declaration and type verified directly against `env.find?` — regardless of how `p.known.pins`
was populated (`KernelFront.pinsOfTable` vs `Pins.fixed`). -/
structure PinsVerifiedBase (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Prop where
  natBasis : NatBasis env
  eqBasis : EqBasis env
  natZero : ∀ c, p.known.natZero = some c →
    κ c = natZeroName ∧ ∃ cv, env.find? (κ c) = some (.ctorInfo cv 0 0) ∧
      cv.name = natZeroName ∧ cv.type = natK ∧ cv.levelParams = []
  natSucc : ∀ c, p.known.natSucc = some c →
    κ c = natSuccName ∧ ∃ cv, env.find? (κ c) = some (.ctorInfo cv 0 1) ∧
      cv.name = natSuccName ∧ cv.type = .forallE natK natK bmN ∧ cv.levelParams = []
  boolPin : ∀ (b : Bool) (c : CId), (if b then p.known.boolTrue else p.known.boolFalse) = some c →
    c ∈ Sl ∧ κ c = (if b then boolTrueName else boolFalseName) ∧
      ∃ cv, env.find? (κ c) = some (.ctorInfo cv 0 0) ∧ cv.levelParams = []
  primPins : ∀ c op, c ∈ Sl → p.table.resolveOf c = some (.prim op) →
    κ c = primKey op ∧ ∃ ci, env.find? (κ c) = some ci ∧
      ci.toConstantVal.levelParams = [] ∧ op.arity ≤ kPis ci.toConstantVal.type

/-- **Full pin verification including word towers and bridge theorems (`PinsVerifiedWPP`)**:
extends `PinsVerifiedBase` with `WordFacts`, directly certifying `BridgeStored`, `TowerStored`,
`TowPins`, and `WordStmt` in `env` for every `.word w op thm` entry in `Sl`. -/
structure PinsVerifiedWPP (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Sl : List CId) : Prop where
  base : PinsVerifiedBase p env κ Sl
  words : WordFacts p env κ lpsOf (· ∈ Sl)

/-- Helper: extract `PinsVerifiedBase` from any `CheckSansKS` (shared across `groundCheck`,
`groundCheckW`, `groundCheckWP`, `groundCheckWPP`, `groundCheckStrWPP`, `groundCheckBigNat`). -/
theorem pinsVerifiedBase_of_sansKS {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (h : CheckSansKS p env κ lpsOf ann Sl) :
    PinsVerifiedBase p env κ Sl := by
  have hNat : NatBasis env :=
    natBasis_of (h "natBasis" (natBasisB env) (by simp [checkParts, checkPartsWith]) (by decide))
  have hEq : EqBasis env :=
    eqBasis_of_check (h "eqBasis" (eqBasisB env) (by simp [checkParts, checkPartsWith]) (by decide))
  have hPins := h "pins" (pinsB p env κ Sl) (by simp [checkParts, checkPartsWith]) (by decide)
  simp only [pinsB, Bool.and_eq_true] at hPins
  obtain ⟨⟨⟨hz, hs⟩, hbt⟩, hbf⟩ := hPins
  have hPrim := List.all_eq_true.mp
    (h "prim" (Sl.all (primB p env κ)) (by simp [checkParts, checkPartsWith]) (by decide))
  refine ⟨hNat, hEq, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hk : κ c = natZeroName := by simp only [hc, decide_eq_true_eq] at hz; exact hz
    obtain ⟨cv, hf, hnm, hty, hlp⟩ := hNat.zero
    exact ⟨hk, cv, by rw [hk]; exact hf, hnm, hty, hlp⟩
  · intro c hc
    have hk : κ c = natSuccName := by simp only [hc, decide_eq_true_eq] at hs; exact hs
    obtain ⟨cv, hf, hnm, hty, hlp⟩ := hNat.succ
    exact ⟨hk, cv, by rw [hk]; exact hf, hnm, hty, hlp⟩
  · intro b c hbc
    cases b
    · exact boolPin_of hbf c hbc
    · exact boolPin_of hbt c hbc
  · intro c op hc hr
    obtain ⟨hk, ci, hf, hlp, har⟩ := prim_of (hPrim c hc) op hr
    exact ⟨hk, ci, by rw [hk]; exact hf, hlp, har⟩

/-- **Pin verification from `groundCheck` (`S1-12`)**: once `groundCheck` passes, all base pinned
constants are verified directly against `env.find?`, independent of how `p.known.pins` was
populated. -/
theorem pins_verified_by_groundCheck {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (h : groundCheck p env κ lpsOf ann Sl = true) :
    PinsVerifiedBase p env κ Sl :=
  pinsVerifiedBase_of_sansKS (sansKS_of_sansK (sansK_of_sans (sans_of_check h)))

/-- **Pin verification from `wordB` (`S1-12`)**: once `wordB` passes, every word entry's pins,
tower constructors (`TowerStored`), reducing bridge (`BridgeStored`), and operation theorem
(`WordStmt`) are directly verified against `env.find?` regardless of how `p.known.pins` was
discovered. -/
theorem pins_verified_by_wordCheck {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId}
    (h : wordB p env κ lpsOf Sl = true) :
    WordFacts p env κ lpsOf (· ∈ Sl) :=
  wordFacts_of_check h

/-- **Pin verification from `groundCheckWPP` (`S1-12`)**: once `groundCheckWPP` passes, BOTH
all base pins (`Nat`, `Bool`, `Eq`, `.prim`) AND all word pins/towers/bridges/theorems
(`WordFacts`) are verified directly against `env.find?`, completely independent of the provenance
of `p.known.pins` (`pinsOfTable` vs `Pins.fixed`). -/
theorem pins_verified_by_groundCheckWPP {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (h : groundCheckWPP p env κ lpsOf ann Sl = true) :
    PinsVerifiedWPP p env κ lpsOf Sl := by
  have hwp := groundCheckWP_of_WPP h
  exact ⟨pinsVerifiedBase_of_sansKS (sansKS_of_sansK (sansK_of_checkWP hwp)),
    wordFacts_of_check (word_of_checkWP hwp)⟩

/-- **Exact invariance of `groundCheck` under replacing `p.known.pins` (`S1-12`)**: replacing the
raw pin table `p.known.pins` (e.g. swapping `KernelFront.pinsOfTable` for `Pins.fixed` or any
other `Src.Pins`) while keeping the program's constants, table, and resolved `CId` slots leaves
`groundCheck` literally identical. -/
theorem groundCheck_pins_invariant (p : Program) (pins' : IxCC.Src.Pins)
    (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) :
    groundCheck { p with known := { p.known with pins := pins' } } env κ lpsOf ann Sl =
      groundCheck p env κ lpsOf ann Sl := by
  rfl

/-! ## Axiom Pins (`IxCCGrounding.CsimpQuot`) -/

/-- info: 'IxCC.Grounding.csimpOkB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.csimpOkB_sound

/-- info: 'IxCC.Grounding.csimpOkClosed_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.csimpOkClosed_of_check

/-- info: 'IxCC.Grounding.csimp_cval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.csimp_cval_eq

/-- info: 'IxCC.Grounding.csimp_chain_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.csimp_chain_resolves

/-- info: 'IxCC.Grounding.csimp_evalConst_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.csimp_evalConst_relV

/-- info: 'IxCC.Grounding.quotOkB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.quotOkB_sound

/-- info: 'IxCC.Grounding.quotMk_fire_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.quotMk_fire_relV

/-- info: 'IxCC.Grounding.quotLift_mk_model_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.quotLift_mk_model_eq

/-- info: 'IxCC.Grounding.quotLift_fire_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.quotLift_fire_relV

/-- info: 'IxCC.Grounding.pins_verified_by_groundCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pins_verified_by_groundCheck

/-- info: 'IxCC.Grounding.pins_verified_by_wordCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pins_verified_by_wordCheck

/-- info: 'IxCC.Grounding.pins_verified_by_groundCheckWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pins_verified_by_groundCheckWPP

/-- info: 'IxCC.Grounding.groundCheck_pins_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundCheck_pins_invariant

end IxCC.Grounding
