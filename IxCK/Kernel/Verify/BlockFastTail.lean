module

public import IxCK.Kernel.Verify.BlockFastBase
public import IxCK.Kernel.Checker.BlockFastTail
import all IxCK.Kernel.Verify.NativeFast

public section

/-!
# The uniform installer's first-order copy: the stored recursors, the rule cons, the tables,
# the installed-former check

Each first-order function of `IxCK/Kernel/Checker/BlockFastTail.lean` equals the function it
copies, a lookup `indexedFind? trie 0` standing for `env.find?` and `constsResolveIdx trie 0`
for `(·.constsResolve env)` wherever `EnvAgree trie 0 env`.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-! ## Projection tables -/

theorem hasLooseBVarFO_eq : ∀ (e : Expr md) (i : Nat),
    hasLooseBVarFO i e = e.hasLooseBVarB i := by
  intro e
  induction e with
  | bvar j =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.bvar j : Expr md).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      exact natBeq_eq_beq i j
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    simp [Expr.bvarBound, Nat.ble_eq_true_of_le (Nat.zero_le i)]
  | app f a ihf iha =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.app f a).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      rw [ihf i, iha i]
  | lam ty body m iht ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.lam ty body m).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      rw [iht i, ihb (i + 1)]
  | forallE ty body m iht ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.forallE ty body m).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      rw [iht i, ihb (i + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.letE ty val body lmeta).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      rw [iht i, ihv i, ihb (i + 1)]
  | proj s k sub ihs =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.proj s k sub).bvarBound ≤ i
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hle), ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h)), ite_eq_right hle]
      dsimp only
      rw [ihs i]

theorem structUsedLaterFO_eq (cty : Expr md) (nP j : Nat) :
    structUsedLaterFO cty nP j = structUsedLater cty nP j := by
  unfold structUsedLaterFO structUsedLater
  rw [stripPisFO_eq]
  cases cty.stripPis (nP + j + 1) with
  | none => rfl
  | some p => exact hasLooseBVarFO_eq p.2 0

theorem structProjGuardFold_eq (cty : Expr md) (nP : Nat) (sorts : List Level)
    (base : Level) :
    ∀ k : Nat,
      structProjGuardFold cty nP sorts base k =
        (List.range k).foldl
          (fun acc j => if structUsedLater cty nP j then .max acc (sorts.getD j .zero) else acc)
          base
  | 0 => rfl
  | j + 1 => by
    simp only [structProjGuardFold, structUsedLaterFO_eq, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, structProjGuardFold_eq cty nP sorts base j]

theorem structProjGuardsAcc_eq (cty : Expr md) (nP : Nat) (sorts : List Level) :
    ∀ (n : Nat) (acc : List Level),
      structProjGuardsAcc cty nP sorts n acc =
        ((List.range n).map fun i =>
          (List.range i).foldl
            (fun a j => if structUsedLater cty nP j then .max a (sorts.getD j .zero) else a)
            (sorts.getD i .zero)) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    simp only [structProjGuardsAcc, structProjGuardsAcc_eq cty nP sorts i,
      structProjGuardFold_eq, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append]

theorem structProjGuardsFO_eq (cty : Expr md) (nP nF : Nat) (sorts : List Level) :
    structProjGuardsFO cty nP nF sorts = structProjGuards cty nP nF sorts := by
  simp only [structProjGuardsFO, structProjGuards, structProjGuardsAcc_eq, List.append_nil]

theorem instPisAtLiftFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtLiftFO as e = Expr.instPisAtLift as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE _ body _ =>
      simp only [instPisAtLiftFO, Expr.instPisAtLift, instantiate1LiftFO_eq]
      exact instPisAtLiftFO_eq as (body.instantiate1Lift a)
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

theorem structProjBodiesGoFO_eq (T : Key md) :
    ∀ (k i : Nat) (e : Expr md),
      structProjBodiesGoFO T k i e = structProjBodiesGo T k i e
  | 0, _, _ => rfl
  | k + 1, i, .forallE fdom body _ => by
    simp only [structProjBodiesGoFO, structProjBodiesGo, instantiate1LiftFO_eq,
      structProjBodiesGoFO_eq T k (i + 1)]
    cases structProjBodiesGo T k (i + 1) (body.instantiate1Lift (structProjArgP T i)) <;> rfl
  | _ + 1, _, .bvar _ | _ + 1, _, .fvar _ _ | _ + 1, _, .sort _ | _ + 1, _, .const _ _
  | _ + 1, _, .app _ _ | _ + 1, _, .lam _ _ _ | _ + 1, _, .letE _ _ _ _ | _ + 1, _, .lit _
  | _ + 1, _, .proj _ _ _ => rfl

theorem structProjBodiesFO_eq (T : Key md) (nP nF : Nat) (cty : Expr md) :
    structProjBodiesFO T nP nF cty = structProjBodies T nP nF cty := by
  unfold structProjBodiesFO structProjBodies structProjPs
  rw [instPisAtLiftFO_eq]
  have hps : (mkBVarDescAcc (md := md) (nP + 1) nP []) =
      (List.range nP).map (fun k => Expr.bvar (nP - k)) := by
    simp only [mkBVarDescAcc_eq, List.append_nil, Nat.add_sub_cancel]
  rw [hps]
  cases Expr.instPisAtLift ((List.range nP).map fun k => Expr.bvar (nP - k)) cty with
  | none => rfl
  | some r =>
    simp only [structProjBodiesGoFO_eq]
    cases structProjBodiesGo T nF 0 r <;> rfl

theorem allProjBodyOkIdx_eq (lps : List LevelParam) {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (nP : Nat) :
    ∀ bs : List (Expr md),
      allProjBodyOkIdx lps trie nP bs =
        bs.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
          b.constsResolve env && b.looseBVarsBounded (nP + 1))
  | [] => rfl
  | b :: rest => by
    simp only [allProjBodyOkIdx, List.all_cons, hasFvarFO_eq, looseBVarsBoundedFO_eq,
      exprAllLevelParamsDefinedFO_eq,
      constsResolveIdx_eq hag, allProjBodyOkIdx_eq lps hag nP rest, Bool.and_assoc]

theorem allProjFnFreeIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (T : Key md) :
    ∀ n : Nat,
      allProjFnFreeIdx trie T n = (List.range n).all (fun j => (env.find? (projFnName T j)).isNone)
  | 0 => rfl
  | n + 1 => by
    simp only [allProjFnFreeIdx, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, allProjFnFreeIdx_eq hag T n, hag]

theorem checkStructProjTableFast_eq (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    checkStructProjTableFast T C lps nP nF resSort guards off cvCa env =
      (checkStructProjTable T C lps nP nF resSort guards off cvCa env : SilentM md (Env md)) := by
  have hag := mkTrieOfEnv_agree env
  unfold checkStructProjTableFast checkStructProjTable
  simp only [silentM_unwrapOr_eq, structProjBodiesFO_eq]
  rw [silentM_bind_eq]
  cases structProjBodies T nP nF cvCa.type with
  | none => rfl
  | some bodies =>
    dsimp only
    rw [natBeq_eq_beq, allProjBodyOkIdx_eq lps hag nP, Array.all_toList, allProjFnFreeIdx_eq hag, hag]
    by_cases h1 : bodies.size = nF ∧ bodies.all (fun b => !b.hasFvar &&
        b.allLevelParamsDefined lps && b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true
    · have hb1 : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
          b.allLevelParamsDefined lps && b.constsResolve env &&
          b.looseBVarsBounded (nP + 1))) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
      rw [ite_eq_right (by simp [hb1]), ite_eq_left h1]
      simp only [silentM_pure_eq, silentM_throw_eq]
      cases (List.range nF).all (fun j => (env.find? (projFnName T j)).isNone) with
      | false => rfl
      | true => cases env.find? (projTableName T) <;> rfl
    · have hb1 : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
          b.allLevelParamsDefined lps && b.constsResolve env &&
          b.looseBVarsBounded (nP + 1))) = false := by
        cases h : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
            b.allLevelParamsDefined lps && b.constsResolve env &&
            b.looseBVarsBounded (nP + 1))) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact absurd h h1
      rw [ite_eq_left (by simp [hb1]), ite_eq_right h1]; rfl


/-! ## The block's records -/

theorem blockSplitRecsFO_eq : ∀ cs : List (ConstantInfo md), blockSplitRecsFO cs = blockSplitRecs cs
  | [] => rfl
  | ci :: rest => by
    cases ci with
    | recInfo cvR mI rP rules =>
      simp only [blockSplitRecsFO, blockSplitRecs, blockSplitRecsFO_eq rest]
      cases blockSplitRecs rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ => rfl

theorem blockSplitCtorsFO_eq :
    ∀ cs : List (ConstantInfo md), blockSplitCtorsFO cs = blockSplitCtors cs
  | [] => rfl
  | ci :: rest => by
    cases ci with
    | ctorInfo cvC nP nF =>
      simp only [blockSplitCtorsFO, blockSplitCtors, blockSplitCtorsFO_eq rest]
      cases blockSplitCtors rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [blockSplitCtorsFO, blockSplitCtors, blockSplitRecsFO_eq]
      split <;> simp_all

theorem blockSplitFO_eq : ∀ cs : List (ConstantInfo md), blockSplitFO cs = blockSplit cs
  | [] => rfl
  | ci :: rest => by
    cases ci with
    | indInfo cvT _ =>
      simp only [blockSplitFO, blockSplit, blockSplitFO_eq rest]
      cases blockSplit rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [blockSplitFO, blockSplit, blockSplitCtorsFO_eq]
      split <;> simp_all

theorem blockLpsFO_eq (p : BlockShape md) : blockLpsFO p.members = p.lps := by
  unfold BlockShape.lps
  cases p.members <;> rfl

/-! ## The stored recursors -/

theorem ruleRhsLenEqFO_eq :
    ∀ (rs : List (RecRule md)) (es : List (Expr md)), ruleRhsLenEqFO rs es = (rs.length == es.length)
  | [], [] => rfl
  | _ :: rs, _ :: es => by simp only [ruleRhsLenEqFO, ruleRhsLenEqFO_eq rs es, List.length_cons]; simp
  | [], _ :: _ => by simp [ruleRhsLenEqFO]
  | _ :: _, [] => by simp [ruleRhsLenEqFO]

theorem ruleCtorLenEqFO_eq :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)),
      ruleCtorLenEqFO rs cs = (rs.length == cs.length)
  | [], [] => rfl
  | _ :: rs, _ :: cs => by simp only [ruleCtorLenEqFO, ruleCtorLenEqFO_eq rs cs, List.length_cons]; simp
  | [], _ :: _ => by simp [ruleCtorLenEqFO]
  | _ :: _, [] => by simp [ruleCtorLenEqFO]

theorem ruleFieldsMatchFO_eq :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)),
      ruleFieldsMatchFO rs cs = (rs.zip cs).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)
  | r :: rs, c :: cs => by
    simp only [ruleFieldsMatchFO, ruleFieldsMatchFO_eq rs cs, List.zip_cons_cons, List.all_cons, keyEqFO_eq,
      natBeq_eq_beq]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem ruleRhssFO_eq : ∀ rs : List (RecRule md), ruleRhssFO rs = rs.map (·.rhs)
  | [] => rfl
  | r :: rs => by simp only [ruleRhssFO, List.map_cons, ruleRhssFO_eq rs]

theorem findFun_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env) :
    indexedFind? trie 0 = env.find? := funext hag

theorem resolveFun_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env) :
    constsResolveIdx trie 0 = (·.constsResolve env) := funext (constsResolveIdx_eq hag)

theorem kShapeCtorsFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (rP nPc : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      kShapeCtorsFO trie rP nPc cs = cs.all fun c => !recRuleKOf env.find? c.1.name || rP == nPc + 2
  | [] => rfl
  | c :: cs => by
    simp only [kShapeCtorsFO, kShapeCtorsFO_eq hag rP nPc cs, List.all_cons, natBeq_eq_beq,
      findFun_eq hag]

theorem kShapeOkFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (rP : Nat) (M : TargetMajor md) : kShapeOkFO trie rP M = kShapeOk env.find? rP M := by
  simp only [kShapeOkFO, kShapeOk, kShapeCtorsFO_eq hag]

theorem nestedPinsShapeFO_eq (rP : Nat) (lps : List LevelParam) :
    ∀ pins : List (Expr md), nestedPinsShapeFO rP lps pins =
      pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP && true && p.allLevelParamsDefined lps)
  | [] => rfl
  | p :: rest => by
    simp only [nestedPinsShapeFO, List.all_cons, hasFvarFO_eq, looseBVarsBoundedFO_eq,
      exprAllLevelParamsDefinedFO_eq, nestedPinsShapeFO_eq rP lps rest, Bool.and_true]

theorem nestedRuleSynFO_eq (trie : Option (FinalTrie md)) (resolves : Expr md → Bool)
    (lps : List LevelParam) (ty : Expr md) (mI rP nPc : Nat)
    (pins : ∀ ps : List (Expr md), nestedPinsFO trie rP lps ps =
      ps.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
        resolves p && p.allLevelParamsDefined lps)) :
    nestedRuleSynFO trie lps ty mI rP nPc = Expr.nestedRuleSyn resolves lps ty mI rP nPc := by
  unfold nestedRuleSynFO Expr.nestedRuleSyn
  rw [stripPisFO_eq]
  split
  · cases ty.stripPis mI with
    | none => rfl
    | some pair =>
      obtain ⟨_, body⟩ := pair
      cases body with
      | forallE dom _ _ =>
        dsimp only
        cases dom.getAppFn with
        | const _ lvls =>
          simp only [Expr.getAppArgsFast_eq, Ix.Kernel.mapLowerBVars_eq,
            Ix.Kernel.mapLiftLooseBVars_eq, Ix.Kernel.mkBVarDesc_eq, pins,
            levelListAllParamsDefinedFO_eq, natBeq_eq_beq, exprListEqFO_eq,
            Bool.and_eq_true, beq_iff_eq, and_assoc]
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
  · rfl

theorem auxMajorReadFO_eq (p : BlockShape md) (i nPc : Nat) (lps : List LevelParam)
    (ty : Expr md) : auxMajorReadFO p i nPc lps ty = auxMajorRead p i nPc lps ty :=
  nestedRuleSynFO_eq none (fun _ => true) lps ty _ _ _ (nestedPinsShapeFO_eq _ lps)

theorem auxMajorEqFO_eq : ∀ a b : Option (List Level × List (Expr md)),
    auxMajorEqFO a b = (a == b)
  | none, none | none, some _ | some _, none => rfl
  | some (xs, ps), some (ys, qs) => by
    simp only [auxMajorEqFO, levelListEqFO_eq, exprListEqFO_eq]
    rfl

theorem auxRuleFireIdx_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (cv : ConstantVal md) (mI rP nPc : Nat) :
    auxRuleFireIdx trie cv mI rP nPc = auxRuleFireR (·.constsResolve env) cv mI rP nPc := by
  unfold auxRuleFireIdx auxRuleFireR
  rw [nestedRuleSynFO_eq (some trie) (·.constsResolve env) _ _ _ _ _
    (Ix.Kernel.allNestedPinsOkIdx_eq hag _ _)]
  rcases Expr.nestedRuleSyn _ _ _ _ _ _ with _ | ⟨_, _⟩ <;> rfl

theorem markAuxRulesFO_eq (fire : RecRuleFire md) :
    ∀ rs : List (RecRule md),
      markAuxRulesFO fire rs = rs.map fun rl => { rl with fire, k := false }
  | [] => rfl
  | rl :: rs => by rw [markAuxRulesFO, List.map_cons, markAuxRulesFO_eq fire rs]

theorem tgtStoredRulesIdx_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (rhss : List (Expr md)) :
    tgtStoredRulesIdx trie cv mI rP M rhss =
      tgtStoredRules env.find? (·.constsResolve env) cv mI rP M rhss := by
  simp only [tgtStoredRulesIdx, tgtStoredRules, Ix.Kernel.sumRulesIdx_eq hag,
    markAuxRulesFO_eq, auxRuleFireIdx_eq hag]
  cases M.member <;> rfl

theorem checkStoredRecFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) (rd : ClassRead md) (lets : Bool) (i : Nat)
    (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen : ConstantVal md × TargetMajor md × List (Expr md)) :
    checkStoredRecFO trie p rd lets i stored gen = checkStoredRec env.find? p rd lets i stored gen := by
  rcases stored with ⟨cvS, _, _, rulesS⟩
  rcases gen with ⟨cvG, M, rhssG⟩
  unfold checkStoredRecFO checkStoredRec
  simp only [keyEqFO_eq, natListEqFO_eq, ruleRhsLenEqFO_eq, ruleCtorLenEqFO_eq,
    ruleFieldsMatchFO_eq, ruleRhssFO_eq, kShapeOkFO_eq hag, findFun_eq hag,
    auxMajorEqFO_eq, auxMajorReadFO_eq]
  cases (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
        (rulesS.zip M.ctors).all fun x => x.fst.ctor == x.snd.fst.name && x.fst.nfields == x.snd.snd) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases kShapeOk env.find? (p.rulePrefixAt i) M with
      | false => rfl
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases storedRecShape p rd i M with
      | none => rfl
      | some sh =>
        dsimp only
        generalize Semantics.leanRecEq env.find? cvG.levelParams { sh with lets } cvG.type rhssG
          cvS.type (rulesS.map (·.rhs)) = res
        rcases res with (_ | _ | _) | ⟨ty, rhss⟩
        · rfl
        · rfl
        · rfl
        · dsimp only
          cases M.member.isNone <;>
          cases (auxMajorRead p i M.nPc cvG.levelParams ty ==
              auxMajorRead p i M.nPc cvG.levelParams cvG.type) <;>
          cases lets <;>
          cases (M.member.isSome && checkStoredLets env.find? p rd M.ctors cvS.type
              (rulesS.map (·.rhs))) <;> rfl

theorem checkStoredRecsFromFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) (rd : ClassRead md) (lets : Bool) :
    ∀ (i : Nat) (ss : List (ConstantVal md × Nat × Nat × List (RecRule md)))
      (gs : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))),
      checkStoredRecsFromFO trie p rd lets i ss gs = checkStoredRecsFrom env.find? p rd lets i ss gs
  | _, [], [] => rfl
  | i, s :: ss, g :: gs => by
    unfold checkStoredRecsFromFO checkStoredRecsFrom
    rw [silentM_bind_eq, checkStoredRecFO_eq hag]
    cases checkStoredRec (m := SilentM md) env.find? p rd lets i s g with
    | error u => cases u; rfl
    | ok x =>
      dsimp only
      rw [silentM_bind_eq, checkStoredRecsFromFO_eq hag p rd lets (i + 1) ss gs]
      cases checkStoredRecsFrom (m := SilentM md) env.find? p rd lets (i + 1) ss gs with
      | error u => cases u; rfl
      | ok _ => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl

theorem checkStoredRecsFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) (rd : ClassRead md) (block : List (ConstantInfo md))
    (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    checkStoredRecsFO trie p rd block out = checkStoredRecs env.find? p rd block out := by
  unfold checkStoredRecsFO checkStoredRecs
  rw [blockSplitFO_eq]
  rcases blockSplit block with _ | ⟨_, _, rs⟩
  · rfl
  · exact checkStoredRecsFromFO_eq hag p rd (blockHasLet p) 0 rs out

/-! ## The generated rules -/

theorem rulesFireFO_eq : ∀ rs : List (RecRule md), rulesFireFO rs = rs.all (·.fire != .inert)
  | [] => rfl
  | r :: rs => by
    simp only [rulesFireFO, recRuleFireIsInertFO_eq, rulesFireFO_eq rs, List.all_cons, bne]

theorem checkTgtRulesFireFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) :
    ∀ (i : Nat) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))),
      checkTgtRulesFireFO trie p i out = checkTgtRulesFire env.find? (·.constsResolve env) p i out
  | _, [] => rfl
  | i, (cv, M, rhss) :: rest => by
    unfold checkTgtRulesFireFO checkTgtRulesFire
    rw [rulesFireFO_eq, tgtStoredRulesIdx_eq hag]
    cases ((tgtStoredRules env.find? (·.constsResolve env) cv (p.majorIdxAt i) (p.rulePrefixAt i)
        M rhss).all (·.fire != .inert)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact checkTgtRulesFireFO_eq hag p (i + 1) rest

theorem consBlockRecsTFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) :
    ∀ (i : Nat) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (e : Env md),
      consBlockRecsTFO trie p i out e = consBlockRecsT env.find? (·.constsResolve env) p i out e
  | _, [], _ => rfl
  | i, (cv, M, rhss) :: rest, e => by
    unfold consBlockRecsTFO consBlockRecsT
    rw [tgtStoredRulesIdx_eq hag]
    exact consBlockRecsTFO_eq hag p (i + 1) rest _

/-! ## The projection tables -/

theorem checkBlockTablesFO_eq (p : BlockShape md) :
    ∀ (xs : List ((MemberShape md) × List ((ConstantVal md) × Nat) × List (List Level) × Level))
      (env : Env md),
      checkBlockTablesFO p.lps p.nP xs env = checkBlockTables p xs env
  | [], _ => rfl
  | (ms, ctorsA, sortss, s) :: rest, env => by
    unfold checkBlockTablesFO checkBlockTables
    rcases ctorsA with _ | ⟨cA, _ | ⟨_, _⟩⟩ <;> rcases sortss with _ | ⟨sorts, _ | ⟨_, _⟩⟩ <;>
      simp only [silentM_pure_bind] <;> try exact checkBlockTablesFO_eq p rest env
    simp only [natBeq_eq_beq, structProjGuardsFO_eq, checkStructProjTableFast_eq]
    cases (ms.nIdx == 0) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, silentM_pure_bind]; exact checkBlockTablesFO_eq p rest env
    | true =>
      simp only [↓reduceIte]
      rw [silentM_bind_eq]
      cases (checkStructProjTable ms.cvT.name cA.1.name p.lps p.nP cA.2 s
          (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 env : SilentM md (Env md)) with
      | error u => cases u; rfl
      | ok env' => exact checkBlockTablesFO_eq p rest env'

/-! ## The installed formers -/

theorem ctorTypesOfFO_eq : ∀ cs : List (ConstantVal md × Nat), ctorTypesOfFO cs = cs.map (·.1.type)
  | [] => rfl
  | c :: rest => by simp only [ctorTypesOfFO, List.map_cons, ctorTypesOfFO_eq rest]

theorem ctorTypesFO_eq (p : BlockShape md) : ctorTypesFO p.members = p.allCtors.map (·.1.type) := by
  unfold BlockShape.allCtors
  induction p.members with
  | nil => rfl
  | cons m rest ih =>
    simp only [ctorTypesFO, ctorTypesOfFO_eq, ih, List.map_cons, List.flatten_cons, List.map_append]

theorem memberNamesFO_eq (p : BlockShape md) : memberNamesFO p.members = p.memberNames := by
  unfold BlockShape.memberNames
  induction p.members with
  | nil => rfl
  | cons m rest ih => simp only [memberNamesFO, ih, List.map_cons]

theorem headFieldsFO_eq (cs : List (ConstantVal md × Nat)) :
    headFieldsFO cs = (cs.head?.map (·.2)).getD 0 := by
  cases cs <;> rfl

theorem headTypeFO_eq (cs : List (ConstantVal md × Nat)) :
    headTypeFO cs = (cs.head?.map (·.1.type)).getD (.sort .zero) := by
  cases cs <;> rfl

attribute [local simp] silentM_pure_bind silentM_throw_bind silentM_throw_eq in
theorem gateInstalledFO_eq {trie' : FinalTrie md} {env' : Env md} (hag : EnvAgree trie' 0 env')
    (ops : CheckerOps md (SilentM md)) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) :
    gateInstalledFO q.p.toBlockShape trie' = gateInstalled ops block q env' := by
  unfold gateInstalledFO gateInstalled
  simp only [memberNamesFO_eq, ctorTypesFO_eq, headTypeFO_eq]
  cases hm : q.p.members with
  | nil => simp only [List.head?_nil]; rfl
  | cons ms0 rest =>
    simp only [List.head?_cons]
    generalize (ms0 :: rest) = l
    induction l with
    | nil => rfl
    | cons ms l ih =>
      simp only [List.forM, gateInstalledMembersFO, hag, headFieldsFO_eq]
      rcases env'.find? ms.cvT.name with _ | ci
      · rfl
      cases ci with
      | indInfo _ caps =>
        dsimp only
        (repeat' split) <;> simp_all
      | _ => rfl

end Ix.Kernel.BlockFast
