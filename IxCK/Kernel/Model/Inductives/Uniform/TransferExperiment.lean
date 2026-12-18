module

public import IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc

@[expose] public section

/-!
# Milestone 1 (`D13 §7.3` Go/No-Go Transfer Experiment)

End-to-end proof at IxCK's rules tier (`rulesJW`, where `whnf := Rules.Red` is
non-deterministic and lacks unconditional `WScoped` preservation) that a concrete
**2-member mutual inductive block with a non-trivial `Rules.Red.betaGate` `whnf`
step inside a constructor field** (`Even` / `Odd` in `Type u`, `w = ψ u + 1 ≠ 0`)
has a complete `SetTheory V` model via:

1. **Executed syntactic member-freeness scan** (`exprMemberFree = true` by `rfl` +
   `denoteMeta_congr_of_memberFree`), replacing `NfMemberFree.lean` (`D13 §1.3` item 1);
2. **Carried normal-form table** (`CarriedCtorNfTable`) together with a concrete
   **functionality consumer** (`ctorNf_spine_reads_eq`) that reads the carried
   normal forms and proves `SpineFit` agreement with the declared constructor
   telescopes without ever equating two `whnf`/`infer` runs (`D13 §1.3` item 2);
3. **Conditional `RedSem` scoping** via `posTeleD_redJ` / `posTeleD_accJ` with zero
   `whnf_WScoped` (`D13 §1.3` item 3);
4. **`LfpTuple` + Brouwer-tree `AccTuple` accessibility** (`ctor_fitAcc_of_posTeleD` →
   `fitAcc_of_per_ctor` → `fitAcc_lfpTuple_fixed` using `closed_of_acc`), yielding:
   * exact mutual fixed-point equations (`even_carrier_eq`, `odd_carrier_eq`),
   * joint mutual induction (`evenOdd_induction` via `lfpTuple_induction`),
   * exact tagged-sum identity with IxCK's existing `lfpFamSet`
     (`evenOdd_eq_lfpFamSet` via `app_lfpFamSet_tagged_eq_lfpTuple` — zero new
     `BConst` required!).
-/

namespace Ix.Kernel.Model.Uniform.TransferExperiment

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.Model.Uniform
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal BinderMeta)

universe w

/-! ## Concrete 2-member mutual block (`Even` / `Odd` in `Type u`) with non-trivial `whnf` -/

section Syntax

variable {md : Mode} (uParam : LevelParam) (kEven kOdd kEZero kESucc kOSucc : Key md)

/-- Level `u + 1` (i.e. `Type u`). -/
def sortU : Expr md := .sort (.succ (.param uParam))

/-- Level `u + 2` (i.e. `Type (u + 1)`). -/
def sortU1 : Expr md := .sort (.succ (.succ (.param uParam)))

/-- Positivity context for the 2-member mutual block `[kEven, kOdd]`, `nP = 0`, `nIdxs = [0, 0]`. -/
def evenOddCtx : PosCtx md where
  names := [kEven, kOdd]
  nP := 0
  nIdxs := [0, 0]

/-- Hole free variable for `Even` (index `0`). -/
def fvEven : Expr md := .fvar 0 (sortU uParam)

/-- Hole free variable for `Odd` (index `1`). -/
def fvOdd : Expr md := .fvar 1 (sortU uParam)

/-- Non-trivial β-redex field domain: `(fun X : Type u => X) Odd`. -/
def betaOddDom : Expr md :=
  .app (.lam (sortU uParam) (.bvar 0) default) (fvOdd uParam)

/-- Constructor 0 of `Even`: `ezero : Even` (at depth 2, holes `fvEven`, `fvOdd`). -/
def ezeroCur : Expr md := fvEven uParam

/-- Constructor 1 of `Even`: `esucc : ((fun X => X) Odd) → Even`.
Exercises a genuine `Rules.Red.betaGate` `whnf` step inside a constructor field! -/
def esuccCur : Expr md := .forallE (betaOddDom uParam) (fvEven uParam) default

/-- Constructor 0 of `Odd`: `osucc : Even → Odd`. -/
def osuccCur : Expr md := .forallE (fvEven uParam) (fvOdd uParam) default

/-- **Carried normal-form table** (`D13 §1.3` item 2): bundles each constructor's
declared telescope with its single-run carried normal forms (`domNfs`, `ords`, `resArgs`),
its `PosTeleD rulesJW` derivation, and its executed `exprMemberFree` check. -/
structure CarriedCtorNfEntry (env : Env md) (ctx : PosCtx md) (c : Nat) where
  nF : Nat
  cur : Expr md
  ords : List Bool
  domNfs : List (Expr md)
  resArgs : List (Expr md)
  posD : PosTeleD rulesJW env ctx ctx.hi nF 0 cur ords domNfs c resArgs
  memberFree_ok : (domNfs.all (exprMemberFree ctx.names) &&
                   resArgs.all (exprMemberFree ctx.names)) = true

/-- Executed member-freeness scan passes by reflexivity (`D13 §1.3` item 1). -/
theorem evenOdd_memberFree_exec :
    ([fvOdd uParam (md := md)].all (exprMemberFree [kEven, kOdd]) &&
     [].all (exprMemberFree [kEven, kOdd])) = true ∧
    ([fvEven uParam (md := md)].all (exprMemberFree [kEven, kOdd]) &&
     [].all (exprMemberFree [kEven, kOdd])) = true :=
  ⟨rfl, rfl⟩

/-- `PosTeleD rulesJW` derivation for `ezero : Even`. -/
def ezeroEntry (env : Env md) :
    CarriedCtorNfEntry env (evenOddCtx kEven kOdd) 0 where
  nF := 0
  cur := ezeroCur uParam
  ords := []
  domNfs := []
  resArgs := []
  posD := .nil (ctx := evenOddCtx kEven kOdd) (m := 0) (hty := sortU uParam) (resArgs := [])
    (by simp [evenOddCtx, PosCtx.totalHoles, PosCtx.k]) rfl (fun _ ha => nomatch ha)
  memberFree_ok := rfl

/-- `PosTeleD rulesJW` derivation for `esucc : ((fun X => X) Odd) → Even`,
explicitly invoking `Rules.Red.betaGate` inside `PosFieldD.hole`! -/
def esuccEntry (env : Env md) :
    CarriedCtorNfEntry env (evenOddCtx kEven kOdd) 0 where
  nF := 1
  cur := esuccCur uParam
  ords := [false]
  domNfs := [fvOdd uParam]
  resArgs := []
  posD :=
    .cons
      (.hole (m := 1) (hty := sortU uParam) (args := [])
        (Rules.Red.betaGate (Ix.Kernel.PropWhen.isNever_never))
        (by simp [evenOddCtx, PosCtx.totalHoles, PosCtx.k]) rfl (fun _ ha => nomatch ha))
      (fun h => absurd h (by decide))
      (fun _ _ h => nomatch h)
      (.nil (ctx := evenOddCtx kEven kOdd) (m := 0) (hty := sortU uParam) (resArgs := [])
        (by simp [evenOddCtx, PosCtx.totalHoles, PosCtx.k]) rfl (fun _ ha => nomatch ha))
  memberFree_ok := rfl

/-- `PosTeleD rulesJW` derivation for `osucc : Even → Odd`. -/
def osuccEntry (env : Env md) :
    CarriedCtorNfEntry env (evenOddCtx kEven kOdd) 1 where
  nF := 1
  cur := osuccCur uParam
  ords := [false]
  domNfs := [fvEven uParam]
  resArgs := []
  posD :=
    .cons
      (.hole (m := 0) (hty := sortU uParam) (args := [])
        Rules.Red.refl
        (by simp [evenOddCtx, PosCtx.totalHoles, PosCtx.k]) rfl (fun _ ha => nomatch ha))
      (fun h => absurd h (by decide))
      (fun _ _ h => nomatch h)
      (.nil (ctx := evenOddCtx kEven kOdd) (m := 1) (hty := sortU uParam) (resArgs := [])
        (by simp [evenOddCtx, PosCtx.totalHoles, PosCtx.k]) rfl (fun _ ha => nomatch ha))
  memberFree_ok := rfl

end Syntax

/-! ## Functionality consumer (`D13 §1.3` item 2) & full `SetTheory V` model via `LfpTuple` + Brouwer-tree `AccTuple` -/

section Model

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode} {env : Env md}
  (uParam : LevelParam) (kEven kOdd kEZero kESucc kOSucc : Key md)

/-- **D13 §1.3 item 2 functionality consumer**: given ANY `CarriedCtorNfEntry` at
`rulesJW`, a consumer reading ONLY the carried normal-form table obtains exact
`SpineFit` equivalence between the declared constructor telescope `domAs` and the
carried normal-form telescope `nfAs` — NEVER equating two `whnf`/`infer` runs! -/
theorem ctorNf_spine_reads_eq (mp : EnvModelM V μ env) (φ : LevelParam → Nat)
    {ctx : PosCtx md} {c : Nat} (entry : CarriedCtorNfEntry env ctx c)
    {Δh : List AnnotTerm} {cura : AnnotTerm}
    (hfr : Rules.Frame ctx.hi entry.cur)
    (hC : CtxOk mp.base2 φ ctx.hi Δh entry.cur)
    (hcur : denoteMeta mp.base2.acval env φ ctx.hi entry.cur = some cura)
    (hg : Rules.Graded V Δh cura) :
    ∃ (domAs nfAs resAs : List AnnotTerm),
      domAs.length = entry.nF ∧ nfAs.length = entry.nF ∧
      (∀ ρ : Nat → V, Sat V Δh ρ → ∀ fs : List V, SpineFit ρ domAs fs ↔ SpineFit ρ nfAs fs) ∧
      (∀ i, i < entry.nF → ∃ nf nfa,
        entry.domNfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
        denoteMeta mp.base2.acval env φ (ctx.hi + i) nf = some nfa ∧
        Rules.Frame (ctx.hi + i) nf) ∧
      DenoteMetaSpine mp.base2.acval env φ (ctx.hi + entry.nF) entry.resArgs resAs ∧
      (∀ a ∈ entry.resArgs, Expr.WScoped (ctx.hi + entry.nF) a) := by
  obtain ⟨domAs, nfAs, resAs, hld, hln, _, hfeq, hstep, hsp, hws⟩ :=
    posTeleD_redJ (judgeSoundW_rulesJW mp) entry.posD (by simpa using hfr)
      (by simpa using hC) (by simpa using hcur) hg
  exact ⟨domAs, nfAs, resAs, hld, hln,
    fun ρ hρ fs => FieldsEqOn.spineFit_iff hfeq hρ fs,
    by simpa using hstep, by simpa using hsp, by simpa using hws⟩

/-- The `Even`/`Odd` tuple operator at universe `w = ψ u + 1`:
* Component 0 (`Even`): `{ inj 0 pt } ∪ { inj 1 (mkTower [y]) | y ∈ Odd }`
* Component 1 (`Odd`):  `{ inj 0 (mkTower [x]) | x ∈ Even }` -/
noncomputable def evenOddStep (X : Nat → V) : Nat → V
  | 0 => graph (fun _ =>
      binUnion (sing (inj 0 (mkTower ([] : List V))))
        (image (fun y => inj 1 (mkTower [y])) (app (X 1) pt))) unitSet
  | 1 => graph (fun _ =>
      image (fun x => inj 0 (mkTower [x])) (app (X 0) pt)) unitSet
  | _ => empty

/-- The `LfpDatum` for the `Even`/`Odd` rules-tier mutual inductive block, reading
directly from the carried normal-form table (`esucc` field = `.bvar 0` = `Odd`,
`osucc` field = `.bvar 1` = `Even`). -/
noncomputable def evenOddDatum : LfpDatum V md where
  names := [kEven, kOdd]
  k := 2
  N := 2
  w := fun ψ => ψ uParam + 1
  params := fun _ => []
  pars := fun _ _ => []
  ids := fun _ _ => []
  u := fun _ _ => 0
  Φ := fun _ _ X => evenOddStep X
  inj := fun _ _ j fs => inj j (mkTower fs)
  nctors := fun c => match c with | 0 => 2 | 1 => 1 | _ => 0
  ctorName := fun c j => match c, j with
    | 0, 0 => kEZero
    | 0, 1 => kESucc
    | 1, 0 => kOSucc
    | _, _ => default
  fields := fun _ c j => match c, j with
    | 0, 0 => []
    | 0, 1 => [.bvar 0] -- carried NF of `(fun X => X) Odd` at depth 2!
    | 1, 0 => [.bvar 1] -- carried NF of `Even` at depth 2!
    | _, _ => []
  resIdx := fun _ _ _ => []

private theorem evenOdd_idx_eq (ψ : LevelParam → Nat) (ρp : Nat → V) (c : Nat) :
    (evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).idx ψ ρp c = unitSet := by
  unfold LfpDatum.idx evenOddDatum idxSet
  rfl

private theorem evenOdd_maps (ψ : LevelParam → Nat) (ρp : Nat → V) :
    MapsTuple (ψ uParam + 1) 2
      ((evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).idx ψ ρp)
      ((evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).Φ ψ ρp) := by
  have hw : ψ uParam + 1 ≠ 0 := Nat.succ_ne_zero _
  have hU := univ_isTGUniverse (V := V) hw
  have he : (empty : V) ∈ˢ (univ (ψ uParam + 1) : V) := empty_mem_univ _
  have hpt : (pt : V) ∈ˢ (univ (ψ uParam + 1) : V) :=
    hU.transitive (unitSet_mem_univ (ψ uParam + 1)) pt_mem_unitSet
  have hvnat : ∀ n : Nat, (vnat n : V) ∈ˢ (univ (ψ uParam + 1) : V) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih => exact hU.binUnion_mem he ih (hU.sing_mem he ih)
  have hspair : ∀ {a b : V}, a ∈ˢ (univ (ψ uParam + 1) : V) → b ∈ˢ (univ (ψ uParam + 1) : V) →
      spair a b ∈ˢ (univ (ψ uParam + 1) : V) := by
    intro a b ha hb
    unfold spair
    exact hU.kpair_mem he ha hb
  intro X hX c hc
  rw [evenOdd_idx_eq]
  have hX0 : app (X 0) pt ∈ˢ (univ (ψ uParam + 1) : V) :=
    famSpace_app (hX 0 (by omega)) (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)
  have hX1 : app (X 1) pt ∈ˢ (univ (ψ uParam + 1) : V) :=
    famSpace_app (hX 1 (by omega)) (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)
  match c, hc with
  | 0, _ =>
    refine graph_mem_famSpace fun _ _ => ?_
    refine hU.binUnion_mem he ?_ ?_
    · exact hU.sing_mem he (hspair (hvnat 0) hpt)
    · refine hU.image_mem hX1 fun y hy => ?_
      exact hspair (hvnat 1) (hspair (hU.transitive hX1 hy) hpt)
  | 1, _ =>
    refine graph_mem_famSpace fun _ _ => ?_
    refine hU.image_mem hX0 fun x hx => ?_
    exact hspair (hvnat 0) (hspair (hU.transitive hX0 hx) hpt)

private theorem evenOdd_fib (ψ : LevelParam → Nat) (ρp : Nat → V) :
    ∀ X, InTupleSpace (ψ uParam + 1) 2
      ((evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).idx ψ ρp) X →
    ∀ c, c < 2 → ∀ t,
      t ∈ˢ (evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).idx ψ ρp c →
    ∀ x, x ∈ˢ app ((evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).Φ ψ ρp X c) t ↔
      ∃ j fs, (evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).HFits ψ ρp X t c j fs ∧
        x = (evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc).inj ψ c j fs := by
  let D := evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc
  intro X _ c hc t ht x
  rw [evenOdd_idx_eq] at ht
  obtain rfl : t = pt := mem_unitSet ht
  have hfr0 : D.frame ψ ρp X 0 = app (X 1) pt := by
    have := consList_range_map_get (D.holeVal ψ ρp X) ρp 2 1 (by omega)
    simpa [LfpDatum.frame, LfpDatum.holeVal, holeFam, tupW, D, evenOddDatum] using this
  have hfr1 : D.frame ψ ρp X 1 = app (X 0) pt := by
    have := consList_range_map_get (D.holeVal ψ ρp X) ρp 2 0 (by omega)
    simpa [LfpDatum.frame, LfpDatum.holeVal, holeFam, tupW, D, evenOddDatum] using this
  match c, hc with
  | 0, _ =>
    show x ∈ˢ app (evenOddStep X 0) pt ↔ _
    simp only [evenOddStep]
    rw [app_graph pt_mem_unitSet, mem_binUnion, mem_sing, mem_image]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · refine ⟨0, [], ⟨by simp [evenOddDatum], trivial, fun _ hl => by simp [evenOddDatum] at hl⟩, rfl⟩
      · refine ⟨1, [y], ⟨by simp [evenOddDatum], ?_, fun _ hl => by simp [evenOddDatum] at hl⟩, rfl⟩
        show y ∈ˢ interp V (D.frame ψ ρp X) (.bvar 0) ∧ True
        rw [interp_bvar, hfr0]
        exact ⟨hy, trivial⟩
    · rintro ⟨j, fs, ⟨hj, hsp, _⟩, rfl⟩
      match j, hj with
      | 0, _ =>
        cases fs with
        | nil => exact Or.inl rfl
        | cons _ _ => exact hsp.elim
      | 1, _ =>
        cases fs with
        | nil => exact hsp.elim
        | cons y rest =>
          cases rest with
          | cons _ _ => exact hsp.2.elim
          | nil =>
            right
            refine ⟨y, ?_, rfl⟩
            have hy : y ∈ˢ interp V (D.frame ψ ρp X) (.bvar 0) := hsp.1
            rwa [interp_bvar, hfr0] at hy
  | 1, _ =>
    show x ∈ˢ app (evenOddStep X 1) pt ↔ _
    simp only [evenOddStep]
    rw [app_graph pt_mem_unitSet, mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨0, [y], ⟨by simp [evenOddDatum], ?_, fun _ hl => by simp [evenOddDatum] at hl⟩, rfl⟩
      show y ∈ˢ interp V (D.frame ψ ρp X) (.bvar 1) ∧ True
      rw [interp_bvar, hfr1]
      exact ⟨hy, trivial⟩
    · rintro ⟨j, fs, ⟨hj, hsp, _⟩, rfl⟩
      match j, hj with
      | 0, _ =>
        cases fs with
        | nil => exact hsp.elim
        | cons y rest =>
          cases rest with
          | cons _ _ => exact hsp.2.elim
          | nil =>
            refine ⟨y, ?_, rfl⟩
            have hy : y ∈ˢ interp V (D.frame ψ ρp X) (.bvar 1) := hsp.1
            rwa [interp_bvar, hfr1] at hy

/-- **MILESTONE 1 MAIN THEOREM (`D13 §7.3` Go/No-Go Transfer Witness)**:
Given ANY base `EnvModelM V μ env` and ANY level assignment `ψ`, the rules-tier
(`rulesJW`) 2-member mutual block `Even` / `Odd` (with a genuine `Rules.Red.betaGate`
`whnf` step inside `esucc`, executed `exprMemberFree` check, and carried normal-form
table) satisfies:
1. `D.FitAcc ψ ρp A` with `A ∈ˢ univ (ψ u + 1)` — derived through `posTeleD_redJ`,
   `ctor_fitAcc_of_posTeleD`, and `fitAcc_of_per_ctor` at `rulesJW`!
2. Brouwer-tree accessibility closure (`closed_of_acc`) ⇒ least fixed-point equations
   for BOTH `Even` and `Odd` (`even_eq`, `odd_eq`)!
3. Joint mutual induction principle (`lfpTuple_induction`)!
4. Exact equality with IxCK's existing `lfpFamSet` via `app_lfpFamSet_tagged_eq_lfpTuple`
   (zero new `BConst` required)! -/
theorem evenOdd_rulesJW_model (mp : EnvModelM V μ env) (ψ : LevelParam → Nat) (ρp : Nat → V) :
    let D := evenOddDatum (V := V) uParam kEven kOdd kEZero kESucc kOSucc
    (∃ A : V, A ∈ˢ (univ (D.w ψ) : V) ∧ D.FitAcc ψ ρp A) ∧
    -- Mutual fixed-point equations at `Even` (0) and `Odd` (1)
    (app (D.carrier ψ ρp 0) pt =
      binUnion (sing (inj 0 (mkTower ([] : List V))))
        (image (fun y => inj 1 (mkTower [y])) (app (D.carrier ψ ρp 1) pt))) ∧
    (app (D.carrier ψ ρp 1) pt =
      image (fun x => inj 0 (mkTower [x])) (app (D.carrier ψ ρp 0) pt)) ∧
    -- Joint mutual induction principle
    (∀ P : Nat → V → Prop,
      P 0 (inj 0 (mkTower ([] : List V))) →
      (∀ y, y ∈ˢ app (D.carrier ψ ρp 1) pt → P 1 y → P 0 (inj 1 (mkTower [y]))) →
      (∀ x, x ∈ˢ app (D.carrier ψ ρp 0) pt → P 0 x → P 1 (inj 0 (mkTower [x]))) →
      (∀ x, x ∈ˢ app (D.carrier ψ ρp 0) pt → P 0 x) ∧
      (∀ y, y ∈ˢ app (D.carrier ψ ρp 1) pt → P 1 y)) ∧
    -- Exact tagged-sum bijection with IxCK's existing `lfpFamSet` (zero new `BConst`!)
    (∀ c, c < 2 →
      app (lfpFamSet (D.w ψ) (jointIdxSet 1 2 (D.idx ψ ρp))
            (jointOp (D.w ψ) 1 2 (D.idx ψ ρp) (D.Φ ψ ρp))) (inj c pt) =
      app (D.carrier ψ ρp c) pt) := by
  intro D
  let ctx := evenOddCtx kEven kOdd
  let Δh : List AnnotTerm := [.sort (ψ uParam + 1), .sort (ψ uParam + 1)]
  have hpwNever : pwBit ψ (default : BinderMeta).pw = 1 := by
    have hne : pwBit ψ (default : BinderMeta).pw ≠ 0 :=
      pwBit_ne_zero_of_isNever Ix.Kernel.PropWhen.isNever_never ψ
    unfold pwBit at hne ⊢
    by_cases hh : (default : BinderMeta).pw.holds ψ = true
    · simp [hh] at hne
    · simp [hh]
  have hdomH : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → Sat V Δh (D.frame ψ ρp X) := by
    intro X hX i Aa hi
    have hfr0 : D.frame ψ ρp X 0 = app (X 1) pt := by
      have := consList_range_map_get (D.holeVal ψ ρp X) ρp 2 1 (by omega)
      simpa [LfpDatum.frame, LfpDatum.holeVal, holeFam, tupW, D, evenOddDatum] using this
    have hfr1 : D.frame ψ ρp X 1 = app (X 0) pt := by
      have := consList_range_map_get (D.holeVal ψ ρp X) ρp 2 0 (by omega)
      simpa [LfpDatum.frame, LfpDatum.holeVal, holeFam, tupW, D, evenOddDatum] using this
    cases i with
    | zero =>
      simp only [Δh, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      rw [hfr0, interp_sort]
      exact famSpace_app (hX 1 (by simp [D, evenOddDatum]))
        (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)
    | succ i =>
      cases i with
      | zero =>
        simp only [Δh, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [hfr1, interp_sort]
        exact famSpace_app (hX 0 (by simp [D, evenOddDatum]))
          (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)
      | succ i => simp [Δh] at hi
  have hCfv : ∀ idx, idx < 2 → CtxOk mp.base2 ψ 2 Δh (.fvar idx (sortU uParam)) := by
    intro idx hidx
    refine ⟨rfl, fun l hl => ?_⟩
    simp only [Expr.fvarLeaves, sortU, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    refine ⟨hidx, by simp [Expr.fvarsBelow], .sort (ψ uParam + 1), .sort (ψ uParam + 1),
      by rw [denoteMeta_sort]; rfl, ?_, fun _ _ => rfl, fun _ _ => ⟨trivial, trivial⟩⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
  have hfrFv : ∀ idx, idx < 2 → Rules.Frame 2 (.fvar idx (sortU uParam (md := md))) := by
    intro idx hidx
    refine ⟨by simp [Expr.WScoped, sortU, hidx], rfl, fun l hl => ?_⟩
    simp only [Expr.fvarLeaves, sortU, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; rfl
  have hCbeta : CtxOk mp.base2 ψ 2 Δh (betaOddDom uParam) := by
    refine ⟨rfl, fun l hl => ?_⟩
    simp only [betaOddDom, fvOdd, Expr.fvarLeaves, sortU, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact (hCfv 1 (by omega)).2 (1, sortU uParam) (by simp [Expr.fvarLeaves, sortU])
  have hfrBeta : Rules.Frame 2 (betaOddDom uParam (md := md)) := by
    refine ⟨by simp [betaOddDom, fvOdd, Expr.WScoped, sortU], rfl, fun l hl => ?_⟩
    simp only [betaOddDom, fvOdd, Expr.fvarLeaves, sortU, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; rfl
  have hdenBeta : denoteMeta mp.base2.acval env ψ 2 (betaOddDom uParam) =
      some (.app (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) (.bvar 0)) := by
    unfold betaOddDom fvOdd sortU
    rw [denoteMeta_app, denoteMeta_lam, denoteMeta_sort, denoteMeta_fvar]
    simp [Expr.instantiate1, denoteMeta_fvar, hpwNever, Level.eval]
  have hgrBeta : Rules.Graded V Δh (.app (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) (.bvar 0)) := by
    intro ρ hρ
    have h0 : ρ 0 ∈ˢ univ (ψ uParam + 1) := by
      have := hρ 0 (.sort (ψ uParam + 1)) rfl; simpa [interp_sort] using this
    have hlamWD : WellDenoted V ρ (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) := by
      rw [WellDenoted_lam]
      exact ⟨trivial, fun _ _ => trivial,
        ⟨fun _ => univ (ψ uParam + 1), fun x hx => by simpa [interp_bvar, interp_sort] using hx,
         fun h => absurd h (by decide)⟩⟩
    have hlamAV : AnnotValid V ρ (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) := by
      rw [AnnotValid_lam]; exact ⟨trivial, fun _ _ => trivial⟩
    refine ⟨?_, ?_⟩
    · rw [WellDenoted_app]
      refine ⟨hlamWD, trivial, 1, univ (ψ uParam + 1), fun _ => univ (ψ uParam + 1), ?_, h0,
        fun h => absurd h (by decide)⟩
      rw [interp_lam, interp_sort, lamR_pos (by decide), piR_pos (by decide)]
      exact graph_mem_piSet fun x hx => by simpa [interp_bvar] using hx
    · rw [AnnotValid_app]
      exact ⟨hlamAV, trivial⟩
  -- Step 1: obtain per-constructor `FitAcc` bounds via `ctor_fitAcc_of_posTeleD` at `rulesJW`!
  have hper : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      ∃ A : V, SmallAt (D.w ψ) A ∧
        ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (fs : List V),
          D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
            (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
            ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
              (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
              D.HFits ψ ρp X' t c j fs := by
    intro c hc j hj
    have hctxHi : ctx.hi = 2 := rfl
    have hDN : D.N = 2 := rfl
    have hDk : D.k = 2 := rfl
    have hleKN : D.k ≤ D.N := by omega
    match c, hc, j, hj with
    | 0, _, 0, _ =>
      -- `ezero : Even`
      refine ctor_fitAcc_of_posTeleD (judgeSoundW_rulesJW mp) (φ := ψ) (ctx := ctx)
        rfl hleKN (fun mm hmm => by match mm, hmm with | 0, _ => rfl | 1, _ => rfl)
        (ezeroEntry uParam kEven kOdd env).posD
        (hfrFv 0 (by omega)) (hCfv 0 (by omega))
        (by simp [ezeroEntry, ezeroCur, fvEven]; rw [denoteMeta_fvar])
        (fun _ _ => ⟨by simp [WellDenoted], by simp [AnnotValid]⟩)
        hdomH (fun _ hi => by simp [ezeroEntry] at hi) rfl trivial .nil (fun _ ha => nomatch ha)
        (hcov := ContCoverAt.none rfl) (hCP := fun h => by simp [ctx, evenOddCtx] at h)
    | 0, _, 1, _ =>
      -- `esucc : ((fun X => X) Odd) → Even` (exercises `Rules.Red.betaGate`!)
      have hfrCur : Rules.Frame 2 (esuccCur uParam (md := md)) := by
        refine ⟨by simp [esuccCur, Expr.WScoped]; exact ⟨hfrBeta.1, (hfrFv 0 (by omega)).1⟩,
          rfl, fun l hl => ?_⟩
        simp only [esuccCur, Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hfrBeta.2.2 l hl
        · exact (hfrFv 0 (by omega)).2.2 l hl
      have hCCur : CtxOk mp.base2 ψ 2 Δh (esuccCur uParam) := by
        refine ⟨rfl, fun l hl => ?_⟩
        simp only [esuccCur, Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hCbeta.2 l hl
        · exact (hCfv 0 (by omega)).2 l hl
      have hdenCur : denoteMeta mp.base2.acval env ψ 2 (esuccCur uParam) =
          some (.pi 0 1 (.app (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) (.bvar 0)) (.bvar 2)) := by
        unfold esuccCur
        rw [denoteMeta_forallE, hdenBeta]
        simp [fvEven, denoteMeta_fvar, hpwNever]
      have hgrCur : Rules.Graded V Δh
          (.pi 0 1 (.app (.lam 1 (.sort (ψ uParam + 1)) (.bvar 0)) (.bvar 0)) (.bvar 2)) :=
        graded_pi_intro hgrBeta (fun _ _ => ⟨trivial, trivial⟩) (fun h => absurd h (by decide))
      have hsmall : TeleSmallSat V (D.w ψ) Δh [.bvar 0] :=
        ⟨fun ρ hρ _ => by
          have := hρ 0 (.sort (ψ uParam + 1)) rfl
          simpa [interp_bvar, interp_sort, D, evenOddDatum] using this, trivial⟩
      refine ctor_fitAcc_of_posTeleD (judgeSoundW_rulesJW mp) (φ := ψ) (ctx := ctx)
        rfl hleKN (fun mm hmm => by match mm, hmm with | 0, _ => rfl | 1, _ => rfl)
        (esuccEntry uParam kEven kOdd env).posD
        hfrCur hCCur hdenCur hgrCur hdomH
        (fun i hi => by
          have hi1 : i < 1 := hi
          obtain rfl : i = 0 := by omega
          exact ⟨fvOdd uParam, .bvar 0, rfl, rfl,
            by simp [fvOdd, denoteMeta_fvar, hctxHi], hfrFv 1 (by omega)⟩)
        rfl hsmall .nil (fun _ ha => nomatch ha)
        (hcov := ContCoverAt.none rfl) (hCP := fun h => by simp [ctx, evenOddCtx] at h)
    | 1, _, 0, _ =>
      -- `osucc : Even → Odd`
      have hfrCur : Rules.Frame 2 (osuccCur uParam (md := md)) := by
        refine ⟨by simp [osuccCur, Expr.WScoped]; exact ⟨(hfrFv 0 (by omega)).1, (hfrFv 1 (by omega)).1⟩,
          rfl, fun l hl => ?_⟩
        simp only [osuccCur, Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact (hfrFv 0 (by omega)).2.2 l hl
        · exact (hfrFv 1 (by omega)).2.2 l hl
      have hCCur : CtxOk mp.base2 ψ 2 Δh (osuccCur uParam) := by
        refine ⟨rfl, fun l hl => ?_⟩
        simp only [osuccCur, Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact (hCfv 0 (by omega)).2 l hl
        · exact (hCfv 1 (by omega)).2 l hl
      have hdenCur : denoteMeta mp.base2.acval env ψ 2 (osuccCur uParam) =
          some (.pi 0 1 (.bvar 1) (.bvar 1)) := by
        unfold osuccCur
        rw [denoteMeta_forallE]
        simp [fvEven, fvOdd, denoteMeta_fvar, hpwNever]
      have hgrCur : Rules.Graded V Δh (.pi 0 1 (.bvar 1) (.bvar 1)) :=
        graded_pi_intro (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
          (fun h => absurd h (by decide))
      have hsmall : TeleSmallSat V (D.w ψ) Δh [.bvar 1] :=
        ⟨fun ρ hρ _ => by
          have := hρ 1 (.sort (ψ uParam + 1)) rfl
          simpa [interp_bvar, interp_sort, D, evenOddDatum] using this, trivial⟩
      refine ctor_fitAcc_of_posTeleD (judgeSoundW_rulesJW mp) (φ := ψ) (ctx := ctx)
        rfl hleKN (fun mm hmm => by match mm, hmm with | 0, _ => rfl | 1, _ => rfl)
        (osuccEntry uParam kEven kOdd env).posD
        hfrCur hCCur hdenCur hgrCur hdomH
        (fun i hi => by
          have hi1 : i < 1 := hi
          obtain rfl : i = 0 := by omega
          exact ⟨fvEven uParam, .bvar 1, rfl, rfl,
            by simp [fvEven, denoteMeta_fvar, hctxHi], hfrFv 0 (by omega)⟩)
        rfl hsmall .nil (fun _ ha => nomatch ha)
        (hcov := ContCoverAt.none rfl) (hCP := fun h => by simp [ctx, evenOddCtx] at h)
  -- Step 2: glue per-constructor bounds → `D.FitAcc ψ ρp A` → Brouwer-tree `closed_of_acc`!
  obtain ⟨A, hAsmall, hFit⟩ := fitAcc_of_per_ctor hper
  have hAmem : A ∈ˢ (univ (D.w ψ) : V) := hAsmall (Nat.succ_ne_zero _)
  have hmaps := evenOdd_maps (V := V) uParam kEven kOdd kEZero kESucc kOSucc ψ ρp
  have hfib := evenOdd_fib (V := V) uParam kEven kOdd kEZero kESucc kOSucc ψ ρp
  obtain ⟨hmono, hex, hfix⟩ := fitAcc_lfpTuple_fixed hAsmall hFit hmaps hfib
  -- Fixed-point equations for `Even` (0) and `Odd` (1)
  have hEvenEq : app (D.carrier ψ ρp 0) pt =
      binUnion (sing (inj 0 (mkTower ([] : List V))))
        (image (fun y => inj 1 (mkTower [y])) (app (D.carrier ψ ρp 1) pt)) := by
    have h0 := (hfix 0 (by simp [D, evenOddDatum]) pt (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)).symm
    simpa [D, evenOddDatum, evenOddStep, app_graph pt_mem_unitSet] using h0
  have hOddEq : app (D.carrier ψ ρp 1) pt =
      image (fun x => inj 0 (mkTower [x])) (app (D.carrier ψ ρp 0) pt) := by
    have h1 := (hfix 1 (by simp [D, evenOddDatum]) pt (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet)).symm
    simpa [D, evenOddDatum, evenOddStep, app_graph pt_mem_unitSet] using h1
  -- Joint mutual induction via `lfpTuple_induction`!
  have hInd : ∀ P : Nat → V → Prop,
      P 0 (inj 0 (mkTower ([] : List V))) →
      (∀ y, y ∈ˢ app (D.carrier ψ ρp 1) pt → P 1 y → P 0 (inj 1 (mkTower [y]))) →
      (∀ x, x ∈ˢ app (D.carrier ψ ρp 0) pt → P 0 x → P 1 (inj 0 (mkTower [x]))) →
      (∀ x, x ∈ˢ app (D.carrier ψ ρp 0) pt → P 0 x) ∧
      (∀ y, y ∈ˢ app (D.carrier ψ ρp 1) pt → P 1 y) := by
    intro P h0 h1 h2
    have hind := lfpTuple_induction (V := V) (w := D.w ψ) (k := 2) (Is := D.idx ψ ρp)
      (Φ := D.Φ ψ ρp) hex hmono (fun c _ x => P c x) ?_
    · exact ⟨fun x hx => hind 0 (by omega) pt (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet) x hx,
             fun y hy => hind 1 (by omega) pt (by rw [evenOdd_idx_eq]; exact pt_mem_unitSet) y hy⟩
    · intro c hc t ht x hx
      rw [evenOdd_idx_eq] at ht
      obtain rfl : t = pt := mem_unitSet ht
      match c, hc with
      | 0, _ =>
        have hsep1 : app (sepTuple (D.w ψ) 2 (D.idx ψ ρp) (D.Φ ψ ρp) (fun c _ x => P c x) 1) pt =
            sep (app (D.carrier ψ ρp 1) pt) (fun y => P 1 y) := by
          show app (graph (fun i => sep (app (D.carrier ψ ρp 1) i) (fun y => P 1 y)) (D.idx ψ ρp 1)) pt = _
          rw [evenOdd_idx_eq, app_graph pt_mem_unitSet]
        have hx' : x ∈ˢ binUnion (sing (inj 0 (mkTower ([] : List V))))
            (image (fun y => inj 1 (mkTower [y]))
              (sep (app (D.carrier ψ ρp 1) pt) (fun y => P 1 y))) := by
          have hx0 : x ∈ˢ app (evenOddStep (sepTuple (D.w ψ) 2 (D.idx ψ ρp) (D.Φ ψ ρp) (fun c _ x => P c x)) 0) pt := hx
          simp only [evenOddStep] at hx0
          rw [app_graph pt_mem_unitSet, hsep1] at hx0
          exact hx0
        rcases mem_binUnion.mp hx' with hbase | hstep
        · rw [mem_sing.mp hbase]; exact h0
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hstep
          obtain ⟨hyC, hyP⟩ := mem_sep.mp hy
          exact h1 y hyC hyP
      | 1, _ =>
        have hsep0 : app (sepTuple (D.w ψ) 2 (D.idx ψ ρp) (D.Φ ψ ρp) (fun c _ x => P c x) 0) pt =
            sep (app (D.carrier ψ ρp 0) pt) (fun x => P 0 x) := by
          show app (graph (fun i => sep (app (D.carrier ψ ρp 0) i) (fun x => P 0 x)) (D.idx ψ ρp 0)) pt = _
          rw [evenOdd_idx_eq, app_graph pt_mem_unitSet]
        have hx' : x ∈ˢ image (fun x => inj 0 (mkTower [x]))
            (sep (app (D.carrier ψ ρp 0) pt) (fun x => P 0 x)) := by
          have hx0 : x ∈ˢ app (evenOddStep (sepTuple (D.w ψ) 2 (D.idx ψ ρp) (D.Φ ψ ρp) (fun c _ x => P c x)) 1) pt := hx
          simp only [evenOddStep] at hx0
          rw [app_graph pt_mem_unitSet, hsep0] at hx0
          exact hx0
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
        obtain ⟨hyC, hyP⟩ := mem_sep.mp hy
        exact h2 y hyC hyP
  -- Tagged-sum bijection with IxCK's existing `lfpFamSet` (ZERO new `BConst`!)
  have hBij : ∀ c, c < 2 →
      app (lfpFamSet (D.w ψ) (jointIdxSet 1 2 (D.idx ψ ρp))
            (jointOp (D.w ψ) 1 2 (D.idx ψ ρp) (D.Φ ψ ρp))) (inj c pt) =
      app (D.carrier ψ ρp c) pt := by
    intro c hc
    have ht : pt ∈ˢ D.idx ψ ρp c := by rw [evenOdd_idx_eq]; exact pt_mem_unitSet
    refine app_lfpFamSet_jointOp_eq_lfpTuple (w := D.w ψ) (uI := 1) (k := 2)
      (Is := D.idx ψ ρp) (Φ := D.Φ ψ ρp) (by decide) ?_ hc ht
    intro X Y _ _ hXY m hm
    match m, hm with
    | 0, _ => simp only [D, evenOddDatum, evenOddStep, hXY 1 (by omega)]
    | 1, _ => simp only [D, evenOddDatum, evenOddStep, hXY 0 (by omega)]
  exact ⟨⟨A, hAmem, hFit⟩, hEvenEq, hOddEq, hInd, hBij⟩

end Model

end Ix.Kernel.Model.Uniform.TransferExperiment
