import IxCK.Kernel.Model.StoreArKeepU
import IxCK.Kernel.Model.StoreArNative
import IxCK.Kernel.Model.ThmLevelsU
import IxCK.Kernel.Model.Inductives.BlockRouteStoreInv
import IxCK.Kernel.Model.Inductives.GenRecStage
import IxCK.Kernel.Model.Inductives.PosDerivTie
import IxCK.Kernel.Model.StoreFold
import IxCK.Kernel.Verify.Inductives.GenRuleOpen
import IxVM_A_Refinement.Assembly.StoreArClauses
import IxVM_A_Refinement.Ordinary.UniformEtaExtra
import IxCK.Kernel.Audit.Axioms

/-! # `ThmLevels` and `StoreArR` preservation for the ordinary uniform installer

Establishes `ThmLevels` and `StoreArR` preservation across:
1. Stage 1 (`consBlockInds` from `BlockIndsRunJ rulesJ`),
2. Stage 2 (`consBlockCtors` from `BlockCtorsRunJ rulesJ`),
3. Full `BlockRouteJ rulesJ` (including `consBlockRecsT` via `ClassRuleRun.infer_closed` +
   `leanRecEq_built` and `checkBlockTables` via `arOk_structProjBodies`),
4. `DeclBasisRun`, `DeclRunJ rulesJ (BlockRouteJ rulesJ env)`, `DeclsRunJ`, and
   `DeclRecTwinRunJ rulesJ`. -/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Open Ix.Kernel.LevelRen
open IxVM.Refinement.Typing (constArRB constArR_of_constArRB)

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 80000

/-! ## Section 1: `recLps` permutation helper -/

/-- `recLps large (List.range nl)` is always a permutation of `List.range (recLps large (List.range nl)).length`. -/
theorem recLps_perm_range (large : Bool) (nl : Nat) :
    (Ix.Kernel.Reader.recLps large (List.range nl)).Perm
      (List.range (Ix.Kernel.Reader.recLps large (List.range nl)).length) := by
  cases large with
  | false => simp [Ix.Kernel.Reader.recLps]
  | true =>
    simp only [Ix.Kernel.Reader.recLps, ite_true, List.length_cons, List.length_range, List.range_succ]
    exact (List.perm_append_singleton nl (List.range nl)).symm

private theorem forall₂_length_u {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ (forall₂_length_u h)

private theorem forall₂_mem_left_u {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], .nil, _, hx => nomatch hx
  | _ :: _, y :: _, .cons h htl, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨y', hy', hr⟩ := forall₂_mem_left_u htl hx'
      exact ⟨y', List.mem_cons_of_mem _ hy', hr⟩

/-! ## Section 2: `ThmLevels` across Stage 1, Stage 2, `BlockRouteJ`, and `DeclRecTwinRunJ` -/

theorem thmLevels_consBlockInds {env : Env .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {i : Nat} (h : ThmLevels env) :
    ThmLevels (consBlockInds p₁ isRec cvTas i env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas i
  rw [heq]
  apply ThmLevels.step_noThm h
  intro n ci hf
  unfold Env.find? at hf
  rw [List.find?_append] at hf
  cases h1 : added.find? (·.name == n) with
  | some x =>
    rw [h1] at hf
    obtain rfl := Option.some.inj hf
    obtain ⟨_, _, _, hci⟩ := hmem x (List.mem_of_find?_eq_some h1)
    exact Or.inr (fun _ _ he => by rw [hci] at he; cases he)
  | none =>
    rw [h1] at hf
    exact Or.inl hf

theorem thmLevels_consBlockCtors {env : Env .anon} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} (h : ThmLevels env) :
    ThmLevels (consBlockCtors nP ctorsAs env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockCtors_added nP ctorsAs
  rw [heq]
  apply ThmLevels.step_noThm h
  intro n ci hf
  unfold Env.find? at hf
  rw [List.find?_append] at hf
  cases h1 : added.find? (·.name == n) with
  | some x =>
    rw [h1] at hf
    obtain rfl := Option.some.inj hf
    obtain ⟨_, _, _, _, hci⟩ := hmem x (List.mem_of_find?_eq_some h1)
    exact Or.inr (fun _ _ he => by rw [hci] at he; cases he)
  | none =>
    rw [h1] at hf
    exact Or.inl hf

theorem thmLevels_blockRouteJ {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    {nP : Nat} (h : ThmLevels env) (hroute : BlockRouteJ rulesJ env block nP env₂) :
    ThmLevels env₂ :=
  ThmLevels.step_noThm h (blockRoute_newSat_noThm hroute)

theorem thmLevels_twinRunJ {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    (h : ThmLevels env) (hstep : DeclRecTwinRunJ rulesJ env block env₂) :
    ThmLevels env₂ := by
  obtain ⟨ws, f, _, _, henv, _, _, _, _⟩ := hstep
  rw [henv]
  apply ThmLevels.step_noThm h
  intro n ci hf
  unfold Env.find? at hf
  rw [List.find?_append] at hf
  cases h1 : (twinRecs ws).find? (·.name == n) with
  | some x =>
    rw [h1] at hf
    obtain rfl := Option.some.inj hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h1)
    exact Or.inr (fun _ _ he => nomatch he)
  | none =>
    rw [h1] at hf
    rw [List.find?_append] at hf
    cases h2 : (twinModels ws).find? (·.name == n) with
    | some x =>
      rw [h2] at hf
      obtain rfl := Option.some.inj hf
      obtain ⟨w, _, hmi⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h2)
      unfold TwinRecPart.modelInfo? at hmi
      obtain ⟨⟨_, _, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hmi
      exact Or.inr (fun _ _ he => nomatch he)
    | none =>
      rw [h2] at hf
      exact Or.inl hf

/-! ## Section 3: `StoreArR` across Stage 1 (`consBlockInds`) and Stage 2 (`consBlockCtors`) -/

private theorem arRes_of_checkConstantVal {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (hJ : OpsJudged ops rulesJ) (h : checkConstantVal ops env cv = .ok cvA) :
    ArRes env cvA.type :=
  arRes_of_cvCheck (constantValCheckJ_of_ops hJ.annot hJ.infer hJ.sort h)

private theorem storeArR_consBlockInds_go {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {X : Env .anon},
      StoreArR X →
      (∀ cv ∈ cvTas, X.find? cv.name = none) →
      (cvTas.map (·.name)).Nodup →
      (∀ cv ∈ cvTas, ArRes X cv.type) →
      StoreArR (consBlockInds p₁ isRec cvTas i X)
  | [], _, X, h, _, _, _ => h
  | cv :: rest, i, X, h, hfresh, hnd, hty => by
    simp only [consBlockInds]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfc : X.find? cv.name = none := hfresh cv List.mem_cons_self
    have h' : StoreArR ⟨.indInfo cv (blockCapsAt p₁ i isRec) :: X.consts⟩ :=
      storeArR_cons h hfc
        (ConstArR.of_ind ((hty cv List.mem_cons_self).mono (find?_cons_fresh_ext hfc)))
        (fun ⟨_, _, _, he⟩ => nomatch he)
    refine storeArR_consBlockInds_go h' ?_ hnd.2 ?_
    · intro cv' hcv'
      rw [Env.find?_cons]
      split
      · next heq =>
        exfalso; apply hnd.1
        rw [List.mem_map]; exact ⟨cv', hcv', heq.symm⟩
      · exact hfresh cv' (List.mem_cons_of_mem _ hcv')
    · intro cv' hcv'
      exact (hty cv' (List.mem_cons_of_mem _ hcv')).mono (find?_cons_fresh_ext hfc)

private theorem blockIndsRunJ_formers_arRes
    {env env₁ : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {p₁ : BlockShape .anon}
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁) :
    ∀ cv ∈ cvTas, ArRes env cv.type := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, _, hq, hcvs, _, _, rfl, _⟩ := hInd
  obtain ⟨hlenCvs, hallCvs⟩ := hcvs
  intro cv hcv
  rcases List.mem_cons.mp hcv with rfl | hcv'
  · obtain ⟨_, _, _, _, hccv, _⟩ := hq
    exact arRes_of_cvCheck hccv
  · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hcv'
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
    have hjLt : j < rest.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨q, hq', htele⟩ := hallCvs j rest[j] (List.getElem?_eq_getElem hjLt)
    rw [hj] at hq'; obtain rfl := Option.some.inj hq'
    obtain ⟨_, _, _, _, hccv, _⟩ := htele
    exact arRes_of_cvCheck hccv

theorem storeArR_consBlockInds
    {env env₁ : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {p₁ : BlockShape .anon}
    (h : StoreArR env)
    (hndM : (p₀.members.map (·.cvT.name)).Nodup)
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁) :
    StoreArR env₁ := by
  obtain ⟨rfl, _, hnames, hfresh⟩ := blockIndsRunJ_freshAt hInd
  have hnd : (cvTas.map (·.name)).Nodup := by rw [hnames]; exact hndM
  exact storeArR_consBlockInds_go h (fun cv hcv => (hfresh cv hcv).1) hnd
    (blockIndsRunJ_formers_arRes hInd)

private theorem storeArR_consBlockCtors_go {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {X : Env .anon},
      StoreArR X →
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, X.find? c.1.name = none) →
      ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup →
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, ArRes X c.1.type) →
      StoreArR (consBlockCtors nP ctorsAs X)
  | [], X, h, _, _, _ => h
  | cs :: css, X, h, hfresh, hnd, hty => by
    simp only [consBlockCtors]
    simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
    have hX1 : StoreArR (consSumCtors nP cs X) :=
      storeArR_consSumCtors h (hfresh cs List.mem_cons_self) hnd.1 (hty cs List.mem_cons_self)
    obtain ⟨AC, hAC, hACm⟩ := consSumCtors_added nP cs
    have hfindX1 : ∀ {k : Key .anon} {ci : ConstantInfo .anon},
        X.find? k = some ci → (consSumCtors nP cs X).find? k = some ci := by
      intro k ci hf
      rw [hAC]
      unfold Env.find?
      rw [List.find?_append]
      have hnone : AC.find? (·.name == k) = none := by
        cases h1 : AC.find? (·.name == k) with
        | none => rfl
        | some x =>
          exfalso
          obtain ⟨c, hc, rfl⟩ := hACm x (List.mem_of_find?_eq_some h1)
          have hname : c.1.name = k := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
          have hfn := hfresh cs List.mem_cons_self c hc
          rw [hname, hf] at hfn; cases hfn
      rw [hnone]; exact hf
    refine storeArR_consBlockCtors_go hX1 ?_ hnd.2.1 ?_
    · intro cs' hcs' c hc
      rw [hAC]
      unfold Env.find?
      rw [List.find?_append]
      have hnone : AC.find? (·.name == c.1.name) = none := by
        cases h1 : AC.find? (·.name == c.1.name) with
        | none => rfl
        | some x =>
          exfalso
          obtain ⟨c0, hc0, rfl⟩ := hACm x (List.mem_of_find?_eq_some h1)
          have hname : c0.1.name = c.1.name := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
          have hm1 : c0.1.name ∈ cs.map (·.1.name) := List.mem_map_of_mem hc0
          have hm2 : c.1.name ∈ (css.map (·.map (·.1.name))).flatten :=
            List.mem_flatten.mpr ⟨cs'.map (·.1.name), List.mem_map_of_mem hcs', List.mem_map_of_mem hc⟩
          exact hnd.2.2 c0.1.name hm1 c.1.name hm2 hname
      rw [hnone]
      exact hfresh cs' (List.mem_cons_of_mem _ hcs') c hc
    · intro cs' hcs' c hc
      exact (hty cs' (List.mem_cons_of_mem _ hcs') c hc).mono hfindX1

private theorem blockCtorsRunJ_arRes
    {env : Env .anon} {p : BlockShape .anon} {mcs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (hCtors : BlockCtorsRunJ rulesJ env env p mcs ctorsAs sortsss) :
    ∀ cs ∈ ctorsAs, ∀ c ∈ cs, ArRes env c.1.type := by
  intro cs hcs c hc
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hcs
  have hlen1 : ctorsAs.length = mcs.length := hCtors.1
  have hiLt : i < mcs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; omega
  obtain ⟨ctorsA, sortss, hci, _, hdeclCtors⟩ := hCtors.2.2 i mcs[i] (List.getElem?_eq_getElem hiLt)
  rw [hi] at hci; obtain rfl := Option.some.inj hci
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  have hlen2 : cs.length = mcs[i].1.ctors.length := hdeclCtors.1
  have hjLt : j < mcs[i].1.ctors.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; omega
  obtain ⟨_, sorts, _, hdeclCtor⟩ := hdeclCtors.2.2 j mcs[i].1.ctors[j] c
    (List.getElem?_eq_getElem hjLt) hj
  exact arRes_of_cvCheck hdeclCtor.1

theorem storeArR_consBlockCtors
    {env₁ : Env .anon} {p : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (h : StoreArR env₁)
    (hndAll : ((p.members.map (·.ctors.map (·.1.name))).flatten).Nodup)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (hlen : cvTas.length = p.members.length) :
    StoreArR (consBlockCtors p.nP ctorsAs env₁) := by
  obtain ⟨hnames, hfresh⟩ := blockCtorsRunJ_freshAt hCtors
  have hmapEq : ctorsAs.map (·.map (·.1.name)) = p.members.map (·.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hnames
    simp only [List.map_map, Function.comp_def] at h1
    have h2 : (p.members.zip cvTas).map (fun mc => mc.1.ctors.map (fun c => c.1.name)) =
        p.members.map (fun ms => ms.ctors.map (fun c => c.1.name)) := by
      have hz : (p.members.zip cvTas).map Prod.fst = p.members := List.map_fst_zip (by omega)
      calc (p.members.zip cvTas).map (fun mc => mc.1.ctors.map (fun c => c.1.name))
          = ((p.members.zip cvTas).map Prod.fst).map (fun ms => ms.ctors.map (fun c => c.1.name)) := by
              rw [List.map_map]; rfl
        _ = p.members.map (fun ms => ms.ctors.map (fun c => c.1.name)) := by rw [hz]
    exact h1.trans h2
  refine storeArR_consBlockCtors_go h (fun cs hcs c hc => (hfresh cs hcs c hc).1) ?_
    (blockCtorsRunJ_arRes hCtors)
  rw [hmapEq]; exact hndAll

/-! ## Section 4: `LeanBuilt`, `ClassRuleRun.infer_closed`, and `BlockRouteJ` preserve `StoreArR` -/

private theorem arOk_getAppArgs {env : Env .anon} :
    ∀ {e : Expr .anon}, Expr.arOk env e = true → ∀ a ∈ e.getAppArgs, Expr.arOk env a = true
  | .app f a, h, x, hx => by
    simp only [Expr.arOk, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact arOk_getAppArgs h.1 x hf
    · exact h.2
  | .bvar _, _, _, hx | .fvar .., _, _, hx | .sort _, _, _, hx | .const .., _, _, hx
  | .lam .., _, _, hx | .forallE .., _, _, hx | .letE .., _, _, hx | .lit _, _, _, hx
  | .proj .., _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem arOk_consumeWrapper {find? : Key .anon → Option (ConstantInfo .anon)}
    {env : Env .anon} {e a : Expr .anon}
    (h : consumeWrapper find? e = some a) (ha : Expr.arOk env e = true) :
    Expr.arOk env a = true := by
  unfold consumeWrapper at h
  cases hfn : e.getAppFn with
  | const w us =>
    cases hargs : e.getAppArgs with
    | nil => simp [hfn, hargs] at h
    | cons hd tl =>
      simp only [hfn, hargs] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact arOk_getAppArgs ha hd (hargs ▸ List.mem_cons_self)
      · cases h
  | _ => simp [hfn] at h

private theorem arOk_consumesTo {find? : Key .anon → Option (ConstantInfo .anon)}
    {env : Env .anon} {e a : Expr .anon}
    (h : ConsumesTo find? e a) (ha : Expr.arOk env e = true) :
    Expr.arOk env a = true := by
  induction h with
  | refl => exact ha
  | step h1 _ ih => exact ih (arOk_consumeWrapper h1 ha)

private theorem arOk_leanBuilt {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {env : Env .anon} {g d : Expr .anon}
    (hb : LeanBuilt find? lps g d) (ha : Expr.arOk env g = true) :
    Expr.arOk env d = true := by
  induction hb with
  | bvar _ | sort _ | lit _ => rfl
  | @const n us vs hfa =>
    simp only [Expr.arOk] at ha ⊢
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      rw [hf] at ha
      simp only [beq_iff_eq] at ha ⊢
      exact (forall₂_length_u hfa).symm.trans ha
  | app _ _ ihf iha =>
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨ihf ha.1, iha ha.2⟩
  | lam _ hcon _ _ iht ihb =>
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨iht (arOk_consumesTo hcon ha.1), ihb ha.2⟩
  | forallE _ hcon _ _ iht ihb =>
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨iht (arOk_consumesTo hcon ha.1), ihb ha.2⟩
  | proj _ ihe =>
    simp only [Expr.arOk] at ha ⊢
    exact ihe ha

private theorem arOk_stripPis_dom {env : Env .anon} :
    ∀ {n : Nat} {e dom body : Expr .anon} {pre : List (Expr .anon × BinderMeta)} {bm : BinderMeta},
      Expr.arOk env e = true → e.stripPis n = some (pre, .forallE dom body bm) →
      Expr.arOk env dom = true
  | 0, _, _, _, _, _, ha, hs => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    exact (arOk_bind.mp ha).1
  | n + 1, .forallE _ b _, dom, body, pre, bm, ha, hs => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨_, _⟩, hsp, heq⟩ := hs
    injection heq with _ hrest; subst hrest
    exact arOk_stripPis_dom (arOk_bind.mp ha).2 hsp
  | _ + 1, .bvar _, _, _, _, _, _, hs | _ + 1, .fvar .., _, _, _, _, _, hs
  | _ + 1, .sort _, _, _, _, _, _, hs | _ + 1, .const .., _, _, _, _, _, hs
  | _ + 1, .app .., _, _, _, _, _, hs | _ + 1, .lam .., _, _, _, _, _, hs
  | _ + 1, .letE .., _, _, _, _, _, hs | _ + 1, .lit _, _, _, _, _, _, hs
  | _ + 1, .proj .., _, _, _, _, _, hs => by simp [Expr.stripPis] at hs

private theorem arOk_lowerBVars {env : Env .anon} (n : Nat) :
    ∀ (e : Expr .anon) (k : Nat), Expr.arOk env (e.lowerBVars n k) = Expr.arOk env e
  | .bvar i, k => by simp [Expr.lowerBVars]; split <;> rfl
  | .fvar _ ty, k => by simp [Expr.lowerBVars, Expr.arOk]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars n f k, arOk_lowerBVars n a k]
  | .lam t b _, k => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars n t k, arOk_lowerBVars n b (k + 1)]
  | .forallE t b _, k => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars n t k, arOk_lowerBVars n b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars n t k, arOk_lowerBVars n v k, arOk_lowerBVars n b (k + 1)]
  | .proj _ _ e, k => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars n e k]

private theorem arOk_nestedRuleSyn {env : Env .anon} {resolves : Expr .anon → Bool}
    {lps : List LevelParam} {tyA : Expr .anon} {mI rP cnP : Nat}
    {lvls : List Level} {pins : List (Expr .anon)}
    (ha : Expr.arOk env tyA = true)
    (h : Expr.nestedRuleSyn resolves lps tyA mI rP cnP = some (lvls, pins)) :
    ∀ p ∈ pins, Expr.arOk env p = true := by
  unfold Expr.nestedRuleSyn at h
  split at h; swap; · cases h
  cases hs : tyA.stripPis mI with
  | none => rw [hs] at h; cases h
  | some pr =>
    obtain ⟨fst, snd⟩ := pr
    rw [hs] at h
    cases snd with
    | forallE dom body bm =>
      have hdomAr : Expr.arOk env dom = true := arOk_stripPis_dom ha hs
      cases hfn : dom.getAppFn with
      | const D lv =>
        simp only [hfn] at h
        split at h; swap; · cases h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        intro p hp
        obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hp
        rw [arOk_lowerBVars]
        exact arOk_getAppArgs hdomAr a (List.mem_of_mem_take haMem)
      | _ => simp only [hfn] at h; cases h
    | _ => simp only at h; cases h

private theorem arOk_of_lenExt {env₁ env₂ : Env .anon}
    (hlen : ∀ k ci₁, env₁.find? k = some ci₁ →
      ∃ ci₂, env₂.find? k = some ci₂ ∧
        ci₂.toConstantVal.levelParams.length = ci₁.toConstantVal.levelParams.length) :
    ∀ {e : Expr .anon}, e.constsResolve env₁ = true → Expr.arOk env₁ e = true → Expr.arOk env₂ e = true := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _ _; rfl
  | fvar _ ty ih => intro hr ha; exact ih hr ha
  | const c us =>
    intro hr ha
    simp only [Expr.constsResolve, Option.isSome_iff_exists] at hr
    obtain ⟨ci₁, h1⟩ := hr
    obtain ⟨ci₂, h2, hl⟩ := hlen c ci₁ h1
    simp only [Expr.arOk, h1, h2, beq_iff_eq] at ha ⊢
    exact ha.trans hl.symm
  | app f a ihf iha =>
    intro hr ha
    simp only [Expr.constsResolve, Expr.arOk, Bool.and_eq_true] at hr ha ⊢
    exact ⟨ihf hr.1 ha.1, iha hr.2 ha.2⟩
  | lam t b _ iht ihb =>
    intro hr ha
    simp only [Expr.constsResolve, Expr.arOk, Bool.and_eq_true] at hr ha ⊢
    exact ⟨iht hr.1 ha.1, ihb hr.2 ha.2⟩
  | forallE t b _ iht ihb =>
    intro hr ha
    simp only [Expr.constsResolve, Expr.arOk, Bool.and_eq_true] at hr ha ⊢
    exact ⟨iht hr.1 ha.1, ihb hr.2 ha.2⟩
  | letE t v b _ iht ihv ihb =>
    intro hr ha
    simp only [Expr.constsResolve, Expr.arOk, Bool.and_eq_true] at hr ha ⊢
    exact ⟨⟨iht hr.1.1 ha.1.1, ihv hr.1.2 ha.1.2⟩, ihb hr.2 ha.2⟩
  | proj _ _ e ihe =>
    intro hr ha
    simp only [Expr.constsResolve, Expr.arOk, Bool.and_eq_true] at hr ha ⊢
    exact ihe hr.2 ha

private theorem arRes_checkBlockTables {q : BlockShape .anon} :
    ∀ {l : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level) × Level)}
      {X X₂ : Env .anon},
      StoreArR X →
      (∀ e ∈ l, ∀ c ∈ e.2.1, ArRes X c.1.type) →
      checkBlockTables (m := CheckM .anon) q l X = .ok X₂ →
      StoreArR X₂
  | [], X, X₂, h, _, hrun => by
    simp only [checkBlockTables, pure, Except.pure, Except.ok.injEq] at hrun
    exact hrun ▸ h
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h, hty, hrun => by
    unfold checkBlockTables at hrun
    obtain ⟨X', hX', hrest⟩ := exceptBind_ok hrun
    have hstep : StoreArR X' ∧ ∀ {k : Key .anon} {ci : ConstantInfo .anon},
        X.find? k = some ci → X'.find? k = some ci := by
      cases hcs : ctorsA with
      | nil =>
        simp only [hcs, pure, Except.pure, Except.ok.injEq] at hX'
        exact ⟨hX' ▸ h, fun hf => hX' ▸ hf⟩
      | cons c0 cs0 =>
        cases cs0 with
        | nil =>
          cases hss : sortss with
          | nil =>
            simp only [hcs, hss, pure, Except.pure, Except.ok.injEq] at hX'
            exact ⟨hX' ▸ h, fun hf => hX' ▸ hf⟩
          | cons s0 ss0 =>
            cases ss0 with
            | nil =>
              simp only [hcs, hss] at hX'
              split at hX'
              · obtain ⟨bodies, hb, ⟨-, hall⟩, -, hfreshT, rfl⟩ := checkStructProjTable_inv hX'
                refine ⟨storeArR_cons h hfreshT (ConstArR.of_proj (fun i b hbi => ?_))
                    (fun ⟨_, _, _, he⟩ => nomatch he),
                  find?_cons_fresh_ext hfreshT⟩
                have hmem : b ∈ bodies := Array.mem_of_getElem? hbi
                have hb' := (Array.all_eq_true_iff_forall_mem.mp hall) b hmem
                simp only [Bool.and_eq_true] at hb'
                refine ArRes.mono (find?_cons_fresh_ext hfreshT) ⟨?_, hb'.1.2⟩
                refine arOk_structProjBodies ?_ hb b hmem
                have hmemC := hty (ms, ctorsA, sortss, s) List.mem_cons_self
                exact (hmemC c0 (by simp [hcs])).ar
              · simp only [pure, Except.pure, Except.ok.injEq] at hX'
                exact ⟨hX' ▸ h, fun hf => hX' ▸ hf⟩
            | cons _ _ =>
              simp only [hcs, hss, pure, Except.pure, Except.ok.injEq] at hX'
              exact ⟨hX' ▸ h, fun hf => hX' ▸ hf⟩
        | cons _ _ =>
          simp only [hcs, pure, Except.pure, Except.ok.injEq] at hX'
          exact ⟨hX' ▸ h, fun hf => hX' ▸ hf⟩
    refine arRes_checkBlockTables hstep.1 ?_ hrest
    intro e he c hc
    exact (hty e (List.mem_cons_of_mem _ he) c hc).mono hstep.2

private theorem find?_consBlockRecsBare_spec (p : BlockShape .anon) :
    ∀ (i : Nat) (cvRas : List (ConstantVal .anon × Nat)) (X : Env .anon)
      (k : Key .anon) (ci : ConstantInfo .anon),
      (consBlockRecsBare p i cvRas X).find? k = some ci →
      X.find? k = some ci ∨ ∃ c ∈ cvRas, ci.toConstantVal = c.1 ∧ c.1.name = k
  | _, [], X, k, ci, hf => Or.inl hf
  | i, (cv, nIdx) :: rest, X, k, ci, hf => by
    simp only [consBlockRecsBare] at hf
    rcases find?_consBlockRecsBare_spec p (i + 1) rest _ k ci hf with h1 | ⟨c', hc', hEq, hnm⟩
    · rw [Env.find?_cons] at h1
      split at h1
      · next hbeq =>
        obtain rfl := Option.some.inj h1
        exact Or.inr ⟨(cv, nIdx), List.mem_cons_self, rfl, by
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hbeq⟩
      · exact Or.inl h1
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hEq, hnm⟩

private theorem find?_consBlockRecsT_of_mem {find? : Key .anon → Option (ConstantInfo .anon)}
    {res : Expr .anon → Bool} {p : BlockShape .anon} :
    ∀ (i : Nat) (out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (X : Env .anon),
      (out'.map (·.1.name)).Nodup →
      ∀ (j : Nat) (o : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out'[j]? = some o →
        (consBlockRecsT find? res p i out' X).find? o.1.name =
          some (.recInfo o.1 (p.majorIdxAt (i + j)) (p.rulePrefixAt (i + j))
            (tgtStoredRules find? res o.1 (p.majorIdxAt (i + j)) (p.rulePrefixAt (i + j)) o.2.1 o.2.2))
  | _, [], _, _, _, _, ho => nomatch ho
  | i, o0 :: rest, X, hnd, j, o, ho => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consBlockRecsT]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added find? res p (i + 1) rest
      rw [hAR]
      unfold Env.find?
      rw [List.find?_append]
      have hnone : AR.find? (·.name == o0.1.name) = none := by
        cases h1 : AR.find? (·.name == o0.1.name) with
        | none => rfl
        | some x =>
          exfalso
          obtain ⟨o', ho', _, _, _, rfl⟩ := hARm x (List.mem_of_find?_eq_some h1)
          have hnm : o'.1.name = o0.1.name := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
          exact hnd.1 (List.mem_map.mpr ⟨o', ho', hnm⟩)
      rw [hnone]
      simp [ConstantInfo.name, ConstantInfo.toConstantVal]
    | succ j =>
      simp only [List.getElem?_cons_succ] at ho
      have := find?_consBlockRecsT_of_mem (find? := find?) (res := res) (p := p) (i + 1) rest
        ⟨.recInfo o0.1 (p.majorIdxAt i) (p.rulePrefixAt i)
          (tgtStoredRules find? res o0.1 (p.majorIdxAt i) (p.rulePrefixAt i) o0.2.1 o0.2.2) ::
          X.consts⟩
        hnd.2 j o ho
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

private theorem constsResolve_nestedRuleSyn {env : Env .anon}
    {lps : List LevelParam} {tyA : Expr .anon} {mI rP cnP : Nat}
    {lvls : List Level} {pins : List (Expr .anon)}
    (h : Expr.nestedRuleSyn (·.constsResolve env) lps tyA mI rP cnP = some (lvls, pins)) :
    ∀ p ∈ pins, p.constsResolve env = true := by
  unfold Expr.nestedRuleSyn at h
  split at h; swap; · cases h
  cases hs : tyA.stripPis mI with
  | none => rw [hs] at h; cases h
  | some pr =>
    obtain ⟨fst, snd⟩ := pr
    rw [hs] at h
    cases snd with
    | forallE dom body bm =>
      cases hfn : dom.getAppFn with
      | const D lv =>
        simp only [hfn] at h
        split at h; swap; · cases h
        next hcond =>
          obtain ⟨_, _, _, hall, _⟩ := hcond
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          intro p hp
          have h1 := List.all_eq_true.mp hall p hp
          simp only [Bool.and_eq_true] at h1
          exact h1.1.2
      | _ => simp only [hfn] at h; cases h
    | _ => simp only at h; cases h

private theorem sumRules_mem_spec {find? : Key .anon → Option (ConstantInfo .anon)}
    {recName : Key .anon} {nP mI rP : Nat} {recTy : Expr .anon} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)} {rl : RecRule .anon},
      rl ∈ sumRules find? recName nP mI rP recTy cs rhss →
      rl.rhs ∈ rhss ∧ ∀ lvls pins, rl.fire ≠ .nested lvls pins
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | c :: cs, rhs :: rhss, rl, h => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | htl
    · refine ⟨List.mem_cons_self, fun lvls pins => ?_⟩
      simp only [recRuleBits]
      split <;> simp
    · obtain ⟨hm, hf⟩ := sumRules_mem_spec htl
      exact ⟨List.mem_cons_of_mem _ hm, hf⟩

private theorem mem_consBlockInds_consts {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {X : Env .anon} {cv : ConstantVal .anon},
      cv ∈ cvTas → ∃ caps, ConstantInfo.indInfo cv caps ∈ (consBlockInds p₁ isRec cvTas i X).consts
  | [], _, _, _, h => nomatch h
  | cv0 :: rest, i, X, cv, h => by
    simp only [consBlockInds]
    rcases List.mem_cons.mp h with rfl | htl
    · obtain ⟨A, hA, _⟩ := consBlockInds_added p₁ isRec rest (i + 1)
      rw [hA]
      exact ⟨blockCapsAt p₁ i isRec, List.mem_append_right _ List.mem_cons_self⟩
    · exact mem_consBlockInds_consts htl

private theorem mem_consSumCtors_consts {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {X : Env .anon} {c : ConstantVal .anon × Nat},
      c ∈ cs → ConstantInfo.ctorInfo c.1 nP c.2 ∈ (consSumCtors nP cs X).consts
  | [], _, _, h => nomatch h
  | c0 :: rest, X, c, h => by
    simp only [consSumCtors]
    rcases List.mem_cons.mp h with rfl | htl
    · obtain ⟨A, hA, _⟩ := consSumCtors_added nP rest
      rw [hA]
      exact List.mem_append_right _ List.mem_cons_self
    · exact mem_consSumCtors_consts htl

private theorem mem_consBlockCtors_consts {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {X : Env .anon}
      {cs : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat},
      cs ∈ ctorsAs → c ∈ cs → ConstantInfo.ctorInfo c.1 nP c.2 ∈ (consBlockCtors nP ctorsAs X).consts
  | [], _, _, _, h, _ => nomatch h
  | cs0 :: rest, X, cs, c, hcs, hc => by
    simp only [consBlockCtors]
    rcases List.mem_cons.mp hcs with rfl | htl
    · obtain ⟨A, hA, _⟩ := consBlockCtors_added nP rest
      rw [hA]
      exact List.mem_append_right _ (mem_consSumCtors_consts hc)
    · exact mem_consBlockCtors_consts htl hc

/-- **A `BlockRouteJ rulesJ` installation preserves `StoreArR`.** -/
theorem storeArR_blockRouteJ {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    {nP : Nat} (hS : StoreInv env) (h : StoreArR env)
    (hroute : BlockRouteJ rulesJ env block nP env₂) :
    StoreArR env₂ := by
  obtain ⟨p₀, parts, hndC₀, hndM₀, ops, hJ, eqLvl, heqLvl, rootFuel, seedFuel, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes,
    rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, hctx, hcls, hPos, hst,
    _, _, hRec, hSt, _, hTbl, _⟩ := hroute
  have hndM : (p₀.members.map (·.cvT.name)).Nodup := hndM₀
  have hAr1 : StoreArR env₁ := storeArR_consBlockInds h hndM hInd
  have hpMem : p.members = p₀.members := by
    obtain ⟨_, ⟨_, _, hp1⟩, _, _⟩ := blockIndsRunJ_freshAt hInd
    rw [hp, BlockParts.complete_members, hp1, BlockShape.withSorts_members]
  have hndC : ((p.members.map (·.ctors.map (·.1.name))).flatten).Nodup := by
    rw [hpMem]
    have h1 : (p₀.allCtors.map (·.1.name)) =
        (p₀.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def]
    rwa [← h1]
  have hlenCv : cvTas.length = p.members.length := by
    obtain ⟨_, ⟨_, _, hp1⟩, hnames, _⟩ := blockIndsRunJ_freshAt hInd
    have h1 := congrArg List.length hnames
    simp only [List.length_map] at h1
    rw [hp, BlockParts.complete_members, hp1, BlockShape.withSorts_members]
    exact h1
  let envC := consBlockCtors p.nP ctorsAs env₁
  have hArC : StoreArR envC := storeArR_consBlockCtors hAr1 hndC hCtors hlenCv
  have hS1 : StoreInv env₁ := by
    obtain ⟨henv₁, _, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
    obtain ⟨hlenCv0, _, hnP₁, -, hform⟩ := front_blockIndsRunJ_formers hInd
    have hndT : (cvTas.map (·.name)).Nodup := by rw [hnT]; exact hndM
    rw [henv₁]
    refine front_storeInv_consBlockInds hS hndT (fun cv hcv => (hfT cv hcv).1) ?_
    intro cv hcv
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcv
    have hjl : j < p₀.members.length := by
      rw [← hlenCv0]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨cvT, cvTa, s, hj', -, -, -, hcc, bs, hstrip⟩ :=
      hform j p₀.members[j] (List.getElem?_eq_getElem hjl)
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    obtain ⟨g1, g2, g3, g4⟩ := front_constantValCheckJ_typeWF (judgeFrames_rulesJ env) hcc
    refine ⟨g1, g2, g3, g4, ?_⟩
    rw [hnP₁]
    exact stripPis_isSome_of_le (Nat.le_add_right _ _) (by rw [hstrip]; rfl)
  have hInvC : StoreInv envC :=
    (blockRoute_storeInv_ctors judgeFrames_rulesJ hS hndC₀ hndM₀ hInd hp hCtors).1
  have hwf1 : EnvWF env₁ := hS1.wf
  have hwfC : EnvWF envC := hInvC.wf
  have hExt1C : ∀ {k : Key .anon} {ci : ConstantInfo .anon},
      env₁.find? k = some ci → envC.find? k = some ci := by
    intro k ci hf
    obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p.nP ctorsAs
    obtain ⟨_, hfrC⟩ := blockCtorsRunJ_freshAt hCtors
    rw [show envC = ⟨AC ++ env₁.consts⟩ from hAC env₁]
    unfold Env.find?
    rw [List.find?_append]
    have hnone : AC.find? (·.name == k) = none := by
      cases h1 : AC.find? (·.name == k) with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨cs, hcs, c, hc, rfl⟩ := hACm x (List.mem_of_find?_eq_some h1)
        have hnm : c.1.name = k := by
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
        have hfr := (hfrC cs hcs c hc).1
        rw [hnm, hf] at hfr; cases hfr
    rw [hnone]; exact hf
  have hheads : ∀ c ∈ ctorsAs.flatten, env₁.find? c.1.name = none ∧ ∀ C,
      (ctorEntry C (.ctorInfo c.1 p.nP c.2)).isSome = true →
      C ∈ p.toBlockShape.memberNames := by
    intro c hc
    obtain ⟨cs, hcs, hcc⟩ := List.mem_flatten.mp hc
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hcs
    have hmLt : m < (p.members.zip cvTas).length := by
      have := hCtors.1; have := (List.getElem?_eq_some_iff.mp hm).1; omega
    obtain ⟨ctorsA, sortss, hci, _, hdeclCtors⟩ := hCtors.2.2 m _ (List.getElem?_eq_getElem hmLt)
    rw [hm] at hci; obtain rfl := Option.some.inj hci
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcc
    have hjLt : j < (p.members.zip cvTas)[m].1.ctors.length := by
      have := hdeclCtors.1; have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨hnF, sorts, _, hdeclCtor⟩ := hdeclCtors.2.2 j _ c (List.getElem?_eq_getElem hjLt) hj
    refine ⟨((blockCtorsRunJ_freshAt hCtors).2 cs hcs c hcc).1, fun C hC => ?_⟩
    obtain ⟨cbs, cbody, hsp, hresOk⟩ := hdeclCtor.2.1
    rw [← hnF] at hsp
    have hfn : cbody.getAppFn = .const (p.members.zip cvTas)[m].1.cvT.name
        (p.toBlockShape.lps.map .param) := by
      unfold structCtorResidOk at hresOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hresOk
      exact hresOk.1.1
    have hCeq := ctorEntry_head rfl hsp hfn hC
    rw [hCeq]
    have hmP : m < p.members.length := by simp at hmLt; omega
    have hzip1 : (p.members.zip cvTas)[m].1 = p.members[m] := by simp
    rw [hzip1]
    exact List.mem_map.mpr ⟨p.members[m], List.getElem_mem hmP, rfl⟩
  have hagC : ClassEnvAgree p.toBlockShape (mkFEnv env₁) (mkFEnv envC) := by
    unfold ClassEnvAgree
    intro I cv caps hI hf
    rw [mkFEnv_find?] at hf
    have hne : ∀ ctorsA ∈ ctorsAs, I ∉ ctorsA.map (·.1.name) := by
      intro ctorsA hcA hmem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
      have := ((blockCtorsRunJ_freshAt hCtors).2 ctorsA hcA c hc).1
      rw [hf] at this; exact nomatch this
    have hfC : envC.find? I = some (.indInfo cv caps) := by
      rw [consBlockCtors_find?_of_ne hne]; exact hf
    refine ⟨by rw [mkFEnv_find?, mkFEnv_find?, hfC, hf], ?_⟩
    rw [targetCtorsOf_mkFEnv, targetCtorsOf_mkFEnv]
    exact nestContainer_consBlockCtors hheads hI hfC
  obtain ⟨R⟩ := genRecRun_ofAt heqLvl hagC
    (by rw [show (mkFEnv env₁).find? = env₁.find? from funext (mkFEnv_find? env₁)]; exact hctx)
    hcls hst (checkBlockRec_gen hRec).1
  have hT_sc : ∀ cv ∈ cvTas, ScB 0 cv.type := by
    intro cv hcv
    obtain ⟨henv₁, _, _, _⟩ := blockIndsRunJ_freshAt hInd
    obtain ⟨caps, hmem1⟩ := mem_consBlockInds_consts (p₁ := p₁) (isRec := isRec) (i := 0) (X := env) hcv
    rw [← henv₁] at hmem1
    have hw := hwf1 _ hmem1
    exact ScB.of_closed hw.1 hw.2.2.2.1 0
  have hct_sc : ∀ ctorsA ∈ ctorsAs, ∀ c ∈ ctorsA, ScB 0 c.1.type := by
    intro ctorsA hA cA hcA
    have hmemC : ConstantInfo.ctorInfo cA.1 p.nP cA.2 ∈ envC.consts :=
      mem_consBlockCtors_consts hA hcA
    have hw := hwfC _ hmemC
    exact ScB.of_closed hw.1 hw.2.2.2.1 0
  let O : RulesOps .anon := ⟨ops, hJ⟩
  have hwW : ∀ d e w, O.ops.whnf env₁ d e = .ok w → Expr.WScoped d e → Expr.WScoped d w :=
    fun _ _ _ hw he => Rules.Red.wscoped hwf1 (O.judged.whnf _ _ _ _ hw) he
  have hwB : ∀ d e w, O.ops.whnf env₁ d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true :=
    fun _ _ _ hw he => Rules.Red.looseBVars hwf1 (O.judged.whnf _ _ _ _ hw) he
  have haW : ∀ d e e', O.ops.annotate env₁ d e = .ok e' → Expr.WScoped d e → Expr.WScoped d e' :=
    fun _ _ _ ha hw => annot_wscoped (O.judged.annot _ _ _ _ ha) hw
  have hpos := checkBlockPositivityAt_nfScopedO hwf1 hwW hwB hT_sc hct_sc hPos
  have hTlen : p.toBlockShape.memberNames.length ≤ cvTas.length := by
    simp only [BlockShape.memberNames, List.length_map]; omega
  have hg : ClassGenScoped R.g :=
    genScoped_of_run_of R hwf1 hwfC hT_sc hTlen hct_sc hpos hwW hwB haW
  obtain ⟨RS⟩ := recStage_of_gen_ops (O := O) R hg (StoreClosed.of_envWF hwfC)
  let envR := consBlockRecsT envC.find? (·.constsResolve envC) p.toBlockShape 0 out' envC
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added envC.find? (·.constsResolve envC) p.toBlockShape 0 out'
  obtain ⟨_, _, _, -, -, hl2, hnamesOut, hacc⟩ := hSt.inv
  have hrecEnt := rec_entry hRec hSt
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  have hfst := rec_classRecsRulesOk_fst R.hrules
  have hndOut : (out.map (·.1.name)).Nodup := by
    have hndR : (p.toBlockShape.recs.map (·.cvR.name)).Nodup := (targetRecPins_inv R.pins).nodup
    have hcvNames : R.cvGs.map (·.name) = p.toBlockShape.recs.map (·.cvR.name) := by
      apply List.ext_getElem (by simp [hlenG])
      intro j hj1 hj2
      simp only [List.getElem_map]
      have hjR : j < p.toBlockShape.recs.length := by simpa using hj2
      have hjG : j < R.cvGs.length := by simpa using hj1
      obtain ⟨c, cvG, _, hG, ⟨T⟩⟩ := hallG j _ (List.getElem?_eq_getElem hjR)
      have hGeq : R.cvGs[j]'hjG = cvG :=
        Option.some.inj ((List.getElem?_eq_getElem hjG).symm.trans hG)
      rw [hGeq]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcv⟩ := classConstOk_inv T.hcv
      simpa using congrArg ConstantVal.name hcv
    have houtNames : out.map (·.1.name) = R.cvGs.map (·.name) := by
      have e1 : out.map (·.1.name) = (out.map (·.1)).map (·.name) := by rw [List.map_map]; rfl
      have hfst2 : out.map (·.1) = R.cvGs := by
        rw [hfst]
        refine List.map_fst_zip ?_
        have hlenC : p.toBlockShape.recs.length ≤ R.rd.recCls.length := by
          rcases Nat.eq_zero_or_pos p.toBlockShape.recs.length with h0 | hpos
          · omega
          · obtain ⟨c, -, hc, -⟩ := hallG (p.toBlockShape.recs.length - 1) _
              (List.getElem?_eq_getElem (by omega))
            have := (List.getElem?_eq_some_iff.mp hc).1; omega
        omega
      rw [e1, hfst2]
    rw [houtNames, hcvNames]; exact hndR
  have hndOut' : (out'.map (·.1.name)).Nodup := by rwa [hnamesOut]
  have hkeepCR : ∀ {k : Key .anon} {ci : ConstantInfo .anon},
      envC.find? k = some ci → envR.find? k = some ci := by
    intro k ci hf
    rw [show envR = ⟨AR ++ envC.consts⟩ from hAR envC]
    unfold Env.find?
    rw [List.find?_append]
    have hnone : AR.find? (·.name == k) = none := by
      cases h1 : AR.find? (·.name == k) with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨o, ho, _, _, _, rfl⟩ := hARm x (List.mem_of_find?_eq_some h1)
        have hnm : o.1.name = k := by
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
        have hfr := (hrecEnt o ho).1
        rw [hnm, hf] at hfr; cases hfr
    rw [hnone]; exact hf
  have hArR : StoreArR envR := by
    let bareEnv := consBlockRecsBare p.toBlockShape 0 ((tgtRs out).map fun r => (r.1, r.2.2.1)) envC
    have hbare_len : ∀ k ci₁, bareEnv.find? k = some ci₁ →
        ∃ ci₂, envR.find? k = some ci₂ ∧
          ci₂.toConstantVal.levelParams.length = ci₁.toConstantVal.levelParams.length := by
      intro k ci₁ hf1
      rcases find?_consBlockRecsBare_spec p.toBlockShape 0 _ envC k ci₁ hf1 with
        hold | ⟨c', hc', hcvEq, hnm⟩
      · exact ⟨ci₁, hkeepCR hold, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
        obtain ⟨j, hj⟩ := List.getElem?_of_mem ho
        obtain ⟨s, x, _, hx, _, hxn, hxl, _, _, _⟩ := hacc j o hj
        have hfindX := find?_consBlockRecsT_of_mem (find? := envC.find?) (res := (·.constsResolve envC))
          (p := p.toBlockShape) 0 out' envC hndOut' j x hx
        rw [hxn] at hfindX
        rw [← hnm]
        refine ⟨_, hfindX, ?_⟩
        rw [hcvEq]
        simp [ConstantInfo.toConstantVal, hxl]
    refine StoreArR.step hArC hkeepCR ?_ ?_
    · intro k ci hfR hnoneC
      rw [show envR = ⟨AR ++ envC.consts⟩ from hAR envC] at hfR
      unfold Env.find? at hfR
      rw [List.find?_append] at hfR
      cases h1 : AR.find? (·.name == k) with
      | none =>
        rw [h1] at hfR
        change envC.find? k = some ci at hfR
        rw [hnoneC] at hfR; cases hfR
      | some x =>
        rw [h1] at hfR
        obtain rfl := Option.some.inj hfR
        obtain ⟨o', ho', mI, rP, rules, rfl⟩ := hARm x (List.mem_of_find?_eq_some h1)
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ho'
        have hiLt : i < out.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; omega
        obtain ⟨g, hg⟩ : ∃ g, out[i]? = some g := ⟨out[i], List.getElem?_eq_getElem hiLt⟩
        obtain ⟨s, x', _, hx', hA, hxn, hxl, hxM, _, _⟩ := hacc i g hg
        rw [hi] at hx'
        obtain rfl := Option.some.inj hx'
        have hfindAt := find?_consBlockRecsT_of_mem (find? := envC.find?) (res := (·.constsResolve envC))
          (p := p.toBlockShape) 0 out' envC hndOut' i o' hi
        have hnmO : o'.1.name = k := by
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some h1
        have hciEq : ConstantInfo.recInfo o'.1 mI rP rules =
            ConstantInfo.recInfo o'.1 (p.toBlockShape.majorIdxAt (0 + i))
              (p.toBlockShape.rulePrefixAt (0 + i))
              (tgtStoredRules envC.find? (·.constsResolve envC) o'.1
                (p.toBlockShape.majorIdxAt (0 + i)) (p.toBlockShape.rulePrefixAt (0 + i))
                o'.2.1 o'.2.2) := by
          have hfEq : envR.find? k = some (.recInfo o'.1 mI rP rules) := by
            rw [show envR = ⟨AR ++ envC.consts⟩ from hAR envC]
            unfold Env.find?; rw [List.find?_append, h1]; rfl
          rw [← hnmO] at hfEq
          exact Option.some.inj (hfEq.symm.trans hfindAt)
        obtain ⟨_, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hciEq
        have hiR : i < p.toBlockShape.recs.length := by
          have h1 := RS.len
          simp only [tgtRs, List.length_map] at h1; omega
        obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i _ (List.getElem?_eq_getElem hiR)
        obtain ⟨rhss, hoi, _⟩ := hallO i cvG c hG hc
        rw [hg] at hoi
        obtain rfl := Option.some.inj hoi
        obtain ⟨-, -, -, sh, l, -, -, hl, -⟩ := hA
        obtain ⟨hbT, hbR⟩ := leanRecEq_built hl
        have hcvInf : ∃ st, Infer envC .full 0 cvG.type st := by
          obtain ⟨_, _, _, _, _, _, _, _, st, _, hinf, _, hcvEq⟩ := classConstOk_inv T.hcv
          exact ⟨st, (congrArg ConstantVal.type hcvEq).symm ▸ hJ.infer envC 0 _ st hinf⟩
        have hcvFv : cvG.type.hasFvar = false := by
          obtain ⟨_, _, _, _, _, hfv, _, _, _, _, _, _, hcvEq⟩ := classConstOk_inv T.hcv
          exact (congrArg ConstantVal.type hcvEq).symm ▸ hfv
        have hcvArC : Expr.arOk envC cvG.type = true := by
          obtain ⟨st, hinf⟩ := hcvInf
          have hl : ∀ l ∈ cvG.type.fvarLeaves, Expr.arOk envC l.2 = true := by
            intro l hl; rw [fvarLeaves_nil_of_hasFvar hcvFv] at hl; exact nomatch hl
          exact infer_full_arOk hinf rfl hl
        have hoTyArC : Expr.arOk envC o'.1.type = true := arOk_leanBuilt hbT hcvArC
        have hoTyResC : o'.1.type.constsResolve envC = true := (hrecEnt o' ho').2.2.1.2.2.1
        have hoTyArR : ArRes envR o'.1.type := (ArRes.mk hoTyArC hoTyResC).mono hkeepCR
        refine {
          type := hoTyArR
          defn := fun _ _ _ he => nomatch he
          thm := fun _ _ he => nomatch he
          proj := fun _ he => nomatch he
          rhs := fun _ _ _ _ he rl hrl => ?_
        }
        obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj he
        have hrlMem : rl.rhs ∈ o'.2.2 ∧
            ∀ lvls pins, rl.fire = .nested lvls pins →
              Expr.nestedRuleSyn (·.constsResolve envC) o'.1.levelParams o'.1.type
                (p.toBlockShape.majorIdxAt (0 + i)) (p.toBlockShape.rulePrefixAt (0 + i)) o'.2.1.nPc =
                some (lvls, pins) := by
          unfold tgtStoredRules at hrl
          cases hm : o'.2.1.member with
          | some m =>
            rw [hm] at hrl
            obtain ⟨hrhsM, hnoNest⟩ := sumRules_mem_spec hrl
            exact ⟨hrhsM, fun lvls pins hfr => nomatch hnoNest lvls pins hfr⟩
          | none =>
            rw [hm] at hrl
            obtain ⟨rl0, hrl0, rfl⟩ := List.mem_map.mp hrl
            obtain ⟨hrhsM, _⟩ := sumRules_mem_spec hrl0
            refine ⟨hrhsM, fun lvls pins hfr => ?_⟩
            unfold auxRuleFireR at hfr
            cases hns : Expr.nestedRuleSyn (·.constsResolve envC) o'.1.levelParams o'.1.type
                (p.toBlockShape.majorIdxAt (0 + i)) (p.toBlockShape.rulePrefixAt (0 + i)) o'.2.1.nPc with
            | none => rw [hns] at hfr; cases hfr
            | some lp =>
              obtain ⟨l1, l2⟩ := lp
              rw [hns] at hfr
              obtain ⟨rfl, rfl⟩ := RecRuleFire.nested.inj hfr
              rfl
        constructor
        · have hrhsMem := hrlMem.1
          obtain ⟨rG, hrG, hb⟩ := rec_forall₂_mem_right hbR rl.rhs hrhsMem
          obtain ⟨jj, hjj⟩ := List.getElem?_of_mem hrG
          have hti : (tgtRs out)[i]? = some (cvG, rhss, (R.g.cls.getD c default).nIdx, (R.g.cls.getD c default).ctors) := by
            simp only [tgtRs, List.getElem?_map, hg, Option.map_some]
            rfl
          obtain ⟨_, _, hRO⟩ := RS.ruleOut i _ jj rG hti hjj
          obtain ⟨tR, hinfRG⟩ := hRO.htyR
          have hrGArBare : Expr.arOk bareEnv rG = true := by
            have hl : ∀ l ∈ rG.fvarLeaves, Expr.arOk bareEnv l.2 = true := by
              intro l hl; rw [fvarLeaves_nil_of_hasFvar hRO.hfv] at hl; exact nomatch hl
            exact infer_full_arOk hinfRG rfl hl
          have hrGArR : Expr.arOk envR rG = true := arOk_of_lenExt hbare_len hRO.hres hrGArBare
          have hrhsArR : Expr.arOk envR rl.rhs = true := arOk_leanBuilt hb hrGArR
          have hrhsResR : rl.rhs.constsResolve envR = true := by
            refine (hrecEnt o' ho').2.2.2 rl.rhs hrhsMem |>.2.2.1 envR fun n hn => ?_
            rcases hn with hmem | hold
            · obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp hmem
              obtain ⟨j0, hj0⟩ := List.getElem?_of_mem ho0
              rw [find?_consBlockRecsT_of_mem 0 out' envC hndOut' j0 o0 hj0]
              rfl
            · obtain ⟨ci0, hci0⟩ := Option.isSome_iff_exists.mp hold
              rw [hkeepCR hci0]; rfl
          exact ⟨hrhsArR, hrhsResR⟩
        · intro lvls pins hfr pin hpin
          have hns := hrlMem.2 lvls pins hfr
          have harPinC : Expr.arOk envC pin = true := arOk_nestedRuleSyn hoTyArC hns pin hpin
          have hresPinC : pin.constsResolve envC = true := constsResolve_nestedRuleSyn hns pin hpin
          exact (ArRes.mk harPinC hresPinC).mono hkeepCR
    · intro c₀ hst hnoneC hcb
      exfalso
      unfold natOpStored at hst
      rw [show envR = ⟨AR ++ envC.consts⟩ from hAR envC] at hst
      unfold Env.find? at hst
      rw [List.find?_append] at hst
      cases h1 : AR.find? (·.name == c₀) with
      | none =>
        rw [h1] at hst
        have hnoneC' : envC.consts.find? (·.name == c₀) = none := hnoneC
        rw [hnoneC'] at hst; cases hst
      | some x =>
        rw [h1] at hst
        obtain ⟨_, _, _, _, _, rfl⟩ := hARm x (List.mem_of_find?_eq_some h1)
        simp at hst
  refine arRes_checkBlockTables hArR ?_ hTbl
  intro e he c hc
  have he1 := List.of_mem_zip he
  have he2 := List.of_mem_zip he1.2
  exact (blockCtorsRunJ_arRes hCtors e.2.1 he2.1 c hc).mono (fun hf => hkeepCR (hExt1C hf))

/-! ## Section 5: `StoreArR` across `DeclBasisRun`, `DeclRunJ`, `DeclsRunJ`, and `DeclRecTwinRunJ` -/

private def basisBaseList : BasisKind → List (ConstantInfo .anon)
  | .quotK => eqA :: BasisKind.quotK.declsA
  | k => k.declsA

private theorem basisBaseList_arOk (kind : BasisKind) :
    ∀ c ∈ (kind.declsA (md := .anon)), constArRB ⟨basisBaseList kind⟩ c = true := by
  cases kind <;> decide

private theorem basisDeclsA_noCmp (kind : BasisKind) :
    ∀ c ∈ (kind.declsA (md := .anon)), c.name ≠ natBeqName ∧ c.name ≠ natBleName := by
  cases kind <;> decide

private theorem basisInstallRun_ext :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      BasisInstallRun env ds env₂ →
      (∀ {k : Key .anon} {ci : ConstantInfo .anon}, env.find? k = some ci → env₂.find? k = some ci) ∧
      (∀ ci ∈ ds, env₂.find? ci.name = some ci) ∧
      (∀ {k : Key .anon} {ci : ConstantInfo .anon}, env₂.find? k = some ci →
        env.find? k = some ci ∨ ci ∈ ds)
  | _, _, [], h => by
    subst h
    refine ⟨fun hf => hf, (fun _ hc => nomatch hc), fun hf => Or.inl hf⟩
  | env, _, ci :: rest, ⟨hfr, hrest⟩ => by
    have hfr' : env.find? ci.name = none := Option.isNone_iff_eq_none.mp hfr
    obtain ⟨hextR, hmemR, hcasesR⟩ := basisInstallRun_ext hrest
    refine ⟨fun hf => hextR (find?_cons_fresh_ext hfr' hf), fun c hc => ?_, fun hf => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hmem
      · exact hextR (Env.find?_cons_self c env)
      · exact hmemR c hmem
    · rcases hcasesR hf with h1 | h2
      · rw [Env.find?_cons] at h1
        split at h1
        · obtain rfl := Option.some.inj h1; exact Or.inr List.mem_cons_self
        · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem storeArR_basis {env env₂ : Env .anon} {kind : BasisKind}
    (h : StoreArR env) (hrun : DeclBasisRun env kind env₂) : StoreArR env₂ := by
  obtain ⟨heqReq, hinst⟩ := hrun
  obtain ⟨hext, hmem, hcases⟩ := basisInstallRun_ext hinst
  have hfindBase : ∀ {k : Key .anon} {ci : ConstantInfo .anon},
      (⟨basisBaseList kind⟩ : Env .anon).find? k = some ci → env₂.find? k = some ci := by
    intro k ci hf
    cases kind with
    | quotK =>
      simp only [basisBaseList, Env.find?, List.find?_cons] at hf
      split at hf
      · next hbeq =>
        obtain rfl := Option.some.inj hf
        have hk : k = eqName := by
          simpa [eqA, eqRaw, ConstantInfo.name, ConstantInfo.toConstantVal] using (beq_iff_eq.mp hbeq).symm
        rw [hk]
        exact hext (heqReq rfl)
      · have hci := List.mem_of_find?_eq_some hf
        have hnm : ci.name = k := by simpa using List.find?_some hf
        rw [← hnm]; exact hmem ci hci
    | eqK | natK | punitK | emptyK | falseK =>
      simp only [basisBaseList] at hf
      have hci := List.mem_of_find?_eq_some hf
      have hnm : ci.name = k := by simpa using List.find?_some hf
      rw [← hnm]; exact hmem ci hci
  refine StoreArR.step h hext ?_ ?_
  · intro k ci hf hnone
    rcases hcases hf with hold | hnew
    · rw [hnone] at hold; cases hold
    · exact (constArR_of_constArRB (basisBaseList_arOk kind ci hnew)).mono hfindBase
  · intro c hst hnone hcb
    exfalso
    unfold natOpStored at hst
    cases hf : env₂.find? c with
    | none => rw [hf] at hst; cases hst
    | some ci =>
      rw [hf] at hst
      rcases hcases hf with hold | hnew
      · rw [hnone] at hold; cases hold
      · have hnm : ci.name = c := by simpa using List.find?_some hf
        have ⟨h1, h2⟩ := basisDeclsA_noCmp kind ci hnew
        rcases hcb with rfl | rfl
        · exact h1 hnm
        · exact h2 hnm

/-- **Every declaration step over the uniform route preserves `StoreArR`.** -/
theorem storeArR_declRunJU {env env₂ : Env .anon} {d : Declaration .anon}
    (hS : StoreInv env) (h : StoreArR env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    StoreArR env₂ := by
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvf, rfl⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    exact storeArR_cons h hfr
      (ConstArR.of_thm ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfr))
        ((arRes_of_valueFront hvf).mono (find?_cons_fresh_ext hfr)))
      (fun ⟨_, _, _, he⟩ => nomatch he)
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, -⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    exact storeArR_cons h hfr
      (ConstArR.of_defn ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfr))
        ((arRes_of_valueFront hvf).mono (find?_cons_fresh_ext hfr)))
      (fun _ hcb => boolLvPinned_of_natOpGuard (hnat (natOpNames_contains_cmp hcb)).1 hcb)
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    exact storeArR_cons h hfr
      (ConstArR.of_axiom ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfr)))
      (fun ⟨_, _, _, he⟩ => nomatch he)
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · have hfr := Option.isNone_iff_eq_none.mp hcv.1
      exact storeArR_cons h hfr
        (ConstArR.of_axiom ((arRes_of_cvRun hcv).mono (find?_cons_fresh_ext hfr)))
        (fun ⟨_, _, _, he⟩ => nomatch he)
    · exact h
  | basisDecl kind => exact storeArR_basis h hrun
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact storeArR_basis h hrun
    · exact storeArR_blockRouteJ hS h hrun
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact storeArR_basis h hrun
    · subst hrun; exact h

theorem storeArR_declsRunJU {env env' : Env .anon} {ds : List (Declaration .anon)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env') :
    StoreInv env → StoreArR env → StoreArR env' := by
  induction hds with
  | nil => exact fun _ h => h
  | cons hd _ ih =>
    intro hS h
    have hS' : StoreInv _ :=
      storeInv_declRunJ judgeFrames_rulesJ
        (fun hroute => storeInv_blockRouteJ judgeFrames_rulesJ hS hroute) hS hd
    exact ih hS' (storeArR_declRunJU hS h hd)

private theorem wrapT_arOk_u {find? : Key .anon → Option (ConstantInfo .anon)} {env : Env .anon}
    {g d : Expr .anon} (h : WrapT find? g d) (hd : d.hasFvar = false)
    (hg : Expr.arOk env g = true) : Expr.arOk env d = true := by
  have hP : ∀ f x : Expr .anon,
      (fun e : Expr .anon => Expr.arOk env e = true) (.app f x) →
      (fun e : Expr .anon => Expr.arOk env e = true) f ∧
      (fun e : Expr .anon => Expr.arOk env e = true) x := by
    intro f x h; simp only [Expr.arOk, Bool.and_eq_true] at h; exact h
  induction h with
  | bvar | lit => exact hg
  | sort => rfl
  | const hus =>
    simp only [Expr.arOk] at hg ⊢
    rw [← forall₂_length_u hus]; exact hg
  | fvar => simp [Expr.hasFvar] at hd
  | app _ _ ihf iha =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hd
    simp only [Expr.arOk, Bool.and_eq_true] at hg ⊢
    exact ⟨ihf hd.1 hg.1, iha hd.2 hg.2⟩
  | lam _ hs _ _ ihw ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hd
    simp only [Expr.arOk, Bool.and_eq_true] at hg ⊢
    exact ⟨ihw hd.1 (hs.of (P := fun e : Expr .anon => Expr.arOk env e = true) hP hg.1),
      ihb hd.2 hg.2⟩
  | forallE _ hs _ _ ihw ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hd
    simp only [Expr.arOk, Bool.and_eq_true] at hg ⊢
    exact ⟨ihw hd.1 (hs.of (P := fun e : Expr .anon => Expr.arOk env e = true) hP hg.1),
      ihb hd.2 hg.2⟩
  | proj _ ih =>
    simp only [Expr.hasFvar] at hd
    simp only [Expr.arOk] at hg ⊢
    exact ih hd hg

private theorem arRes_renameConsts_u {env : Env .anon} {f : Key .anon → Key .anon}
    (hf : ∀ k ci, env.find? k = some ci → ∃ ci', env.find? (f k) = some ci' ∧
      ci'.toConstantVal.levelParams.length = ci.toConstantVal.levelParams.length) :
    ∀ {e : Expr .anon}, Expr.arOk env e = true → e.constsResolve env = true →
      Expr.arOk env (e.renameConsts f) = true ∧ (e.renameConsts f).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ | sort _ => intro _ _; exact ⟨rfl, rfl⟩
  | lit _ => intro ha hr; exact ⟨ha, hr⟩
  | const c us =>
    intro ha hr
    simp only [Expr.constsResolve, Option.isSome_iff_exists] at hr
    obtain ⟨ci, hci⟩ := hr
    obtain ⟨ci', hci', hlen⟩ := hf c ci hci
    simp only [Expr.arOk, hci] at ha
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, hci', hlen,
      Option.isSome_some, and_true]
    exact ha
  | fvar _ ty ih => intro ha hr; exact ih ha hr
  | app a b iha ihb =>
    intro ha hr
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, Bool.and_eq_true] at ha hr ⊢
    obtain ⟨h1, h2⟩ := iha ha.1 hr.1
    obtain ⟨h3, h4⟩ := ihb ha.2 hr.2
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  | lam ty b _ iht ihb =>
    intro ha hr
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, Bool.and_eq_true] at ha hr ⊢
    obtain ⟨h1, h2⟩ := iht ha.1 hr.1
    obtain ⟨h3, h4⟩ := ihb ha.2 hr.2
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  | forallE ty b _ iht ihb =>
    intro ha hr
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, Bool.and_eq_true] at ha hr ⊢
    obtain ⟨h1, h2⟩ := iht ha.1 hr.1
    obtain ⟨h3, h4⟩ := ihb ha.2 hr.2
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  | letE ty v b _ iht ihv ihb =>
    intro ha hr
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, Bool.and_eq_true] at ha hr ⊢
    obtain ⟨h1, h2⟩ := iht ha.1.1 hr.1.1
    obtain ⟨h3, h4⟩ := ihv ha.1.2 hr.1.2
    obtain ⟨h5, h6⟩ := ihb ha.2 hr.2
    exact ⟨⟨⟨h1, h3⟩, h5⟩, ⟨h2, h4⟩, h6⟩
  | proj _ _ e ih =>
    intro ha hr
    simp only [Expr.renameConsts, Expr.arOk, Expr.constsResolve, Bool.and_eq_true] at ha hr ⊢
    obtain ⟨h1, h2⟩ := ih ha hr.2
    exact ⟨h1, hr.1, h2⟩

private theorem arOk_liftLooseBVars_u (env : Env .anon) :
    ∀ (e : Expr .anon) (n c : Nat), Expr.arOk env (e.liftLooseBVars n c) = Expr.arOk env e
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, n, c => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars_u env f n c, arOk_liftLooseBVars_u env a n c]
  | .lam t b _, n, c => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars_u env t n c, arOk_liftLooseBVars_u env b n (c + 1)]
  | .forallE t b _, n, c => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars_u env t n c, arOk_liftLooseBVars_u env b n (c + 1)]
  | .letE t v b _, n, c => by
    simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars_u env t n c,
      arOk_liftLooseBVars_u env v n c, arOk_liftLooseBVars_u env b n (c + 1)]
  | .proj _ _ e, n, c => arOk_liftLooseBVars_u env e n c

private theorem arOk_of_stripPis_u {env : Env .anon} :
    ∀ (n : Nat) {e rest : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis n = some (bs, rest) → Expr.arOk env e = true → Expr.arOk env rest = true
  | 0, _, _, _, hs, ha => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs; exact ha
  | n + 1, _, _, _, hs, ha => by
    obtain ⟨_, _, _, _, rfl, hs0⟩ := stripPis_succ_inv hs
    simp only [Expr.arOk, Bool.and_eq_true] at ha
    exact arOk_of_stripPis_u n hs0 ha.2

private theorem arOk_of_stripLams_u {env : Env .anon} :
    ∀ (n : Nat) {e rest : Expr .anon},
      stripLams n e = some rest → Expr.arOk env e = true → Expr.arOk env rest = true
  | 0, _, _, hs, ha => by simp only [stripLams, Option.some.injEq] at hs; subst hs; exact ha
  | n + 1, .lam _ _ _, _, hs, ha => by
    simp only [stripLams] at hs
    simp only [Expr.arOk, Bool.and_eq_true] at ha
    exact arOk_of_stripLams_u n hs ha.2
  | _ + 1, .bvar _, _, hs, _ | _ + 1, .fvar _ _, _, hs, _ | _ + 1, .sort _, _, hs, _
  | _ + 1, .const _ _, _, hs, _ | _ + 1, .app _ _, _, hs, _ | _ + 1, .forallE _ _ _, _, hs, _
  | _ + 1, .letE _ _ _ _, _, hs, _ | _ + 1, .lit _, _, hs, _ | _ + 1, .proj _ _ _, _, hs, _ => by
    simp [stripLams] at hs

private theorem hasFvar_of_lamDomAlong_u {n : Nat} {l p r : Expr .anon}
    (h : LamDomAlong n l p r) (hl : l.hasFvar = false) : r.hasFvar = false := by
  induction h with
  | zero => exact hl
  | succ _ _ ih => simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hl; exact ih hl.2

private theorem arOk_of_lamDomAlong_u {env : Env .anon} {n : Nat} {l p r : Expr .anon}
    (h : LamDomAlong n l p r) (hl : l.hasFvar = false)
    (hp : Expr.arOk env p = true) (hr : Expr.arOk env r = true) : Expr.arOk env l = true := by
  induction h with
  | zero => exact hr
  | succ hdom _ ih =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hl
    simp only [Expr.arOk, Bool.and_eq_true] at hp ⊢
    exact ⟨wrapT_arOk_u hdom.symm_empty hl.1 hp.1, ih hl.2 hp.2 hr⟩

private theorem arOk_of_twinRuleMatch_u {find? : Key .anon → Option (ConstantInfo .anon)}
    {env : Env .anon} {f : Key .anon → Key .anon}
    {tyW' rhsC rhsW' : Expr .anon} (h : TwinRuleMatch find? f tyW' rhsC rhsW')
    (hfvW : rhsW'.hasFvar = false) (hty : Expr.arOk env tyW' = true)
    (hrc : Expr.arOk env (rhsC.renameConsts f) = true) : Expr.arOk env rhsW' = true := by
  obtain ⟨-, nPre, nf, afterW, sbW, sbC, hLam1, hMid, hSC, hBase⟩ := h
  have hfvAfter : afterW.hasFvar = false := hasFvar_of_lamDomAlong_u hLam1 hfvW
  have harSbC : Expr.arOk env sbC = true := arOk_of_stripLams_u (nPre + nf) hSC hrc
  have harAfter : Expr.arOk env afterW = true := by
    rcases hMid with ⟨rfl, rfl⟩ | ⟨iMin, bs, mdomW, restW, mmW, -, hStripP, hLam2⟩
    · exact wrapT_arOk_u hBase hfvAfter harSbC
    · have hfvSbW : sbW.hasFvar = false := hasFvar_of_lamDomAlong_u hLam2 hfvAfter
      have harSbW : Expr.arOk env sbW = true := wrapT_arOk_u hBase hfvSbW harSbC
      have harMdom : Expr.arOk env mdomW = true := by
        have h1 := arOk_of_stripPis_u iMin hStripP hty
        simp only [Expr.arOk, Bool.and_eq_true] at h1; exact h1.1
      have harLift : Expr.arOk env (mdomW.liftLooseBVars (nPre - iMin) 0) = true := by
        rw [arOk_liftLooseBVars_u]; exact harMdom
      exact arOk_of_lamDomAlong_u hLam2 hfvAfter harLift harSbW
  exact arOk_of_lamDomAlong_u hLam1 hfvW hty harAfter

private theorem find_isSome_append_u {rest : List (ConstantInfo .anon)} {n : Key .anon}
    (h : (Env.find? ⟨rest⟩ n).isSome = true) (cs : List (ConstantInfo .anon)) :
    (Env.find? ⟨cs ++ rest⟩ n).isSome = true := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    change (Env.find? ⟨c :: (cs ++ rest)⟩ n).isSome = true
    rw [Env.find?_cons]
    split
    · rfl
    · exact ih

private theorem exists_mem_zip_right_u {α β : Type} :
    ∀ {xs : List α} {ys : List β} {y : β}, xs.length = ys.length → y ∈ ys →
      ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hy => nomatch hy
  | x :: xs, y' :: ys, y, hl, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨x', hx'⟩ := exists_mem_zip_right_u (Nat.succ.inj hl) hy'
      exact ⟨x', List.mem_cons_of_mem _ hx'⟩

/-- **A `DeclRecTwinRunJ rulesJ` twin recursor step preserves `StoreArR`.** -/
theorem storeArR_twinRunJ {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    (hA : StoreArR env) (hrun : DeclRecTwinRunJ rulesJ env block env₂) :
    StoreArR env₂ := by
  have hext : EnvExt env env₂ := declRecTwinRunJ_envExt hrun
  obtain ⟨ws, f, -, -, henv, hnd, hfr, hfk, hall⟩ := hrun
  have henv' : env₂ = ⟨(twinRecs ws ++ twinModels ws) ++ env.consts⟩ := by
    rw [henv]; exact congrArg Env.mk (List.append_assoc _ _ _).symm
  have hlpW : ∀ w ∈ ws, w.cvW'.levelParams = w.cvW.levelParams := by
    intro w hw
    obtain ⟨-, -, -, -, -, -, type, stype, lv, -, -, -, -, -, h⟩ := (hall w hw).1.inv
    rw [h]
  have hfindRec : ∀ w ∈ ws,
      env₂.find? w.cvW.name = some (.recInfo w.cvW' w.mI w.rP w.rulesW') := by
    intro w hw
    have hm : ConstantInfo.recInfo w.cvW' w.mI w.rP w.rulesW' ∈ twinRecs ws ++ twinModels ws :=
      List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have h := find?_mem_of_nodup (rest := env.consts) hnd hm
    rw [henv', ← (hall w hw).1.name_eq]
    exact h
  refine hA.step hext.find ?_ ?_
  · intro n ci hf hn
    rw [henv'] at hf
    rcases find?_append_inv hf with hold | ⟨hmem, -⟩
    · rw [hn] at hold; cases hold
    rcases List.mem_append.mp hmem with hrec | hmod
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hrec
      have hcv := (hall w hw).1
      have hcC : ConstArR env (.recInfo w.cvC w.mI w.rP w.rulesC) := hA.const (hall w hw).2.2.1
      have hTyW'₂ : ArRes env₂ w.cvW'.type := (arRes_of_cvCheck hcv).mono hext.find
      refine { type := hTyW'₂, defn := fun _ _ _ he => (nomatch he), thm := fun _ _ he => (nomatch he),
               rhs := ?_, proj := fun _ he => nomatch he }
      intro cv mI rP rules he rl hrl
      cases he
      obtain ⟨rW, hz⟩ := exists_mem_zip_right_u (hall w hw).2.2.2.2.2.2.1 hrl
      obtain ⟨rC, hrC, hJ⟩ := forall₂_mem_left_u (hall w hw).2.2.2.2.2.2.2 hz
      obtain ⟨-, -, hlbW, hfvW, hannR, -, hresSelf, hlf, -, -, -, hfire, -, -, -, -, -, rhsG,
        -, hwW, hgen⟩ := hJ
      have hfvR : rl.rhs.hasFvar = false :=
        ((judgeFrames_rulesJ _).annot_syntax hannR hfvW hlbW).1
      have hrC' := hcC.rhs _ _ _ _ rfl rC hrC
      have hren : ∀ k ci, env₂.find? k = some ci → ∃ ci', env₂.find? (f k) = some ci' ∧
          ci'.toConstantVal.levelParams.length = ci.toConstantVal.levelParams.length := by
        intro k ci hci
        rcases hfk k with he | ⟨w', hw', rfl, hfe⟩
        · exact ⟨ci, by rw [he]; exact hci, rfl⟩
        · have h1 := hext.find (hall w' hw').2.2.1
          rw [h1] at hci; cases hci
          refine ⟨.recInfo w'.cvW' w'.mI w'.rP w'.rulesW', by rw [hfe]; exact hfindRec w' hw', ?_⟩
          show w'.cvW'.levelParams.length = w'.cvC.levelParams.length
          rw [hlpW w' hw', (hall w' hw').2.2.2.1]
      have harW : Expr.arOk env₂ rl.rhs = true := by
        rcases hgen with rfl | ⟨hfvG, -, hresG, -, rty, hinfG⟩ | hMatch
        · have hG₂ := hrC'.1.mono hext.find
          obtain ⟨harR, -⟩ := arRes_renameConsts_u hren hG₂.1 hG₂.2
          exact wrapT_arOk_u (WrapRel.toWrapT hwW hlf) hfvR harR
        · have hGAr : Expr.arOk env rhsG = true := by
            have hl : ∀ l ∈ rhsG.fvarLeaves, Expr.arOk env l.2 = true := by
              intro l hl; rw [fvarLeaves_nil_of_hasFvar hfvG] at hl; exact nomatch hl
            exact infer_full_arOk hinfG rfl hl
          have hG₂ := (ArRes.mk hGAr hresG).mono hext.find
          obtain ⟨harR, -⟩ := arRes_renameConsts_u hren hG₂.1 hG₂.2
          exact wrapT_arOk_u (WrapRel.toWrapT hwW hlf) hfvR harR
        · have hC₂ := hrC'.1.mono hext.find
          obtain ⟨harRenC, -⟩ := arRes_renameConsts_u hren hC₂.1 hC₂.2
          exact arOk_of_twinRuleMatch_u hMatch hfvR hTyW'₂.1 harRenC
      refine ⟨⟨harW, ?_⟩, ?_⟩
      · refine Expr.constsResolve_of_find (fun n hn => ?_) hresSelf
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
        rcases find?_append_inv (cs := twinProv ws) hci with hold | ⟨hm, hname⟩
        · rw [henv]
          have hold' : (Env.find? ⟨twinModels ws ++ env.consts⟩ n).isSome = true := by
            simp only [Option.isSome_iff_exists]; exact ⟨ci, hold⟩
          exact find_isSome_append_u hold' (twinRecs ws)
        · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hm
          rw [← hname]
          show (env₂.find? w'.cvW'.name).isSome = true
          rw [(hall w' hw').1.name_eq, hfindRec w' hw']; rfl
      · intro lvls pins hnest p hp
        have hfire' : rl.fire = rC.fire := hfire
        exact (hrC'.2 lvls pins (hfire'.symm.trans hnest) p hp).mono hext.find
    · obtain ⟨w, hw, hmi⟩ := List.mem_filterMap.mp hmod
      unfold TwinRecPart.modelInfo? at hmi
      obtain ⟨⟨cvm, mval, hint⟩, hmod', rfl⟩ := Option.map_eq_some_iff.mp hmi
      have hm := (hall w hw).2.2.2.2.1
      simp only [hmod'] at hm
      have hc : ConstArR env (.defnInfo cvm mval hint) := hA.const hm
      exact
        { type := hc.type.mono hext.find
          defn := fun cv v h he => by cases he; exact (hc.defn _ _ _ rfl).mono hext.find
          thm := fun _ _ he => nomatch he
          rhs := fun _ _ _ _ he => nomatch he
          proj := fun _ he => nomatch he }
  · intro c hst hn hcb
    exfalso
    unfold natOpStored at hst
    cases hfc : env₂.find? c with
    | none => rw [hfc] at hst; cases hst
    | some ci =>
      rw [hfc] at hst
      rw [henv'] at hfc
      rcases find?_append_inv hfc with hold | ⟨hmem, hname⟩
      · rw [hn] at hold; cases hold
      rcases List.mem_append.mp hmem with hrec | hmod
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hrec; simp at hst
      · obtain ⟨w, -, hmi⟩ := List.mem_filterMap.mp hmod
        unfold TwinRecPart.modelInfo? at hmi
        obtain ⟨⟨cvm, mval, hint⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hmi
        rcases hcb with rfl | rfl <;> cases hname

#guard_kernel_axioms IxVM_A.Ordinary.storeArR_blockRouteJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storeArR_declRunJU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storeArR_twinRunJ [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
