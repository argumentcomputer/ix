module

public import IxCK.Kernel.Checker.BlockFastRules
public import IxCK.Kernel.Verify.BlockFastRec
public import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Verify.CheckerF

public section

/-!
# The generated rules' first-order copy equals the rule stage

`classRecsRulesOkFO_eq`: `classRecsRulesOkFO` at the constructors' environment's trie and the
rule-less recursors' trie built from it equals `classRecsRulesOk` at the fast operations, the plain
walkers, `mkFEnv env₂` and `classFeR … (mkFEnv env₂)`.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

theorem bareRecsFO_eq (Ms : List (TargetMajor md)) : ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
    bareRecsFO Ms cvs cs = (cvs.zip cs).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)
  | cv :: cvs, c :: cs => by rw [bareRecsFO, bareRecsFO_eq Ms cvs cs, List.zip_cons_cons, List.map_cons]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem consBareRecsTrieFO_eq (p : BlockShape md) : ∀ (m : Nat) (l : List (ConstantVal md × Nat))
    (env : Env md), consBareRecsTrieFO p m l (mkTrieOfEnv env) = mkTrieOfEnv (consBlockRecsBare p m l env)
  | _, [], _ => rfl
  | m, (cvRa, _) :: rest, env => by
    rw [consBareRecsTrieFO, consBlockRecsBare, ← consBareRecsTrieFO_eq p (m + 1) rest]
    rfl

theorem typeSortPWLocalFO_eq (T : Expr md) :
    typeSortPWLocalFO T = typeSortPW (fun _ => none) T := by
  have hhead : ∀ (e : Expr md) (n : Nat), headTypePWLocalFO e n = headTypePW (fun _ => none) e n := by
    intro e n
    cases e <;> rfl
  cases T with
  | app f a => exact hhead f.getAppFn (f.numArgs + 1)
  | fvar i ty => exact hhead (.fvar i ty) 0
  | _ => rfl

theorem classRuleDatumOkFO_eq (natOps : Bool) (env : Env md) (pw : PropWhen) (rP : Nat)
    (rest ty : Expr md) :
    classRuleDatumOkFO natOps (mkTrieOfEnv env) pw rP rest ty =
      classRuleDatumOk (fastOpsSilentNat natOps fastCheckFuel false) env pw rP rest ty := by
  unfold classRuleDatumOkFO classRuleDatumOk
  split
  · rfl
  rcases rest.lamPw with _ | pwI
  · dsimp only
    rw [typeSortPWLocalFO_eq]
    split
    · rfl
    rw [fo_inferType natOps, silentM_bind_eq]
    rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) rP ty with u | tt
    · cases u; rfl
    dsimp only
    rw [fo_ensureSort natOps, silentM_bind_eq]
    rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) rP tt with u | v
    · cases u; rfl
    dsimp only
    split <;> rfl
  · dsimp only
    split <;> rfl

theorem ruleDomsResolveFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env) :
    ∀ rbs : List (Expr md × BinderMeta),
      ruleDomsResolveFO trie rbs = rbs.all fun b => StructWalkers.plain.resolve (mkFEnv env) b.1
  | [] => rfl
  | b :: rest => by
    rw [ruleDomsResolveFO, ruleDomsResolveFO_eq hag rest, List.all_cons, constsResolveIdx_eq hag]
    simp only [StructWalkers.plain, constsResolveF_eq]

theorem ruleDomsPwFO_eq (pw : PropWhen) : ∀ rbs : List (Expr md × BinderMeta),
    ruleDomsPwFO pw rbs = rbs.all fun b => b.2.pw == pw
  | [] => rfl
  | b :: rest => by rw [ruleDomsPwFO, pwEqFO_eq, ruleDomsPwFO_eq pw rest, List.all_cons]

theorem classRuleOkFO_eq (natOps : Bool) (envT envR : Env md) (cvR : ConstantVal md)
    (pw : PropWhen) (rP n : Nat) (gen : Expr md) :
    classRuleOkFO natOps (mkTrieOfEnv envT) (mkTrieOfEnv envR) cvR pw rP n gen =
      classRuleOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
        (mkFEnv envR) cvR pw rP n gen := by
  unfold classRuleOkFO classRuleOk
  simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
    constsResolveIdx_eq (mkTrieOfEnv_agree envR), stripLamsFO_eq,
    ruleDomsResolveFO_eq (mkTrieOfEnv_agree envT), ruleDomsPwFO_eq, StructWalkers.plain,
    constsResolveF_eq, mkFEnv_env]
  cases gen.looseBVarsBounded 0 && !gen.hasFvar
  · rfl
  cases gen.allLevelParamsDefined cvR.levelParams
  · rfl
  cases gen.constsResolve envR
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [unwrapOr_bind_silent]
  rcases openLamsAtFvars rP gen 0 with _ | ⟨fvs, rest⟩
  · rfl
  dsimp only
  rw [fo_inferType natOps, silentM_bind_eq]
  rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) rP rest with u | ty
  · cases u; rfl
  dsimp only
  rw [classRuleDatumOkFO_eq, silentM_bind_eq]
  rcases classRuleDatumOk (fastOpsSilentNat natOps fastCheckFuel false) envR pw rP rest ty
    with u | _
  · cases u; rfl
  dsimp only
  rw [unwrapOr_bind_silent]
  rcases gen.stripLams n with _ | ⟨rbs, _⟩
  · rfl
  dsimp only
  cases rbs.all fun b => b.1.constsResolve envT
  · rfl
  cases rbs.all fun b => b.2.pw == pw
  · rfl
  rfl

theorem classRulesOkFO_eq (natOps : Bool) (envT envR : Env md) (g : ClassGen md)
    (recCls : List Nat) (cvGs : List (ConstantVal md)) (cvR : ConstantVal md) (pw : PropWhen)
    (c : Nat) : ∀ xs : List (ClassCtor md),
    classRulesOkFO natOps (mkTrieOfEnv envT) (mkTrieOfEnv envR) g recCls cvGs cvR pw c xs =
      classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
        (mkFEnv envR) g (classRecOf recCls cvGs) cvR pw c xs
  | [] => rfl
  | x :: xs => by
    rw [classRulesOkFO, classRulesOk, classGenRuleFO_eq, levelParamsToLevels_eq,
      unwrapOr_bind_silent]
    rcases classGenRule g (classRecOf recCls cvGs) (cvR.levelParams.map Level.param) c x
      with _ | gen
    · rfl
    dsimp only
    rw [classRuleOkFO_eq, silentM_bind_eq]
    rcases classRuleOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
      (mkFEnv envR) cvR pw (g.nP + g.slots.length + x.nF) (g.nP + g.slots.length + x.nF) gen
      with u | r
    · cases u; rfl
    dsimp only
    rw [classRulesOkFO_eq natOps envT envR g recCls cvGs cvR pw c xs, silentM_bind_eq]
    rcases classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
      (mkFEnv envR) g (classRecOf recCls cvGs) cvR pw c xs with u | _
    · cases u; rfl
    · rfl

theorem classRecsRulesOkFO_eq' (natOps : Bool) (envT envR : Env md) (g : ClassGen md)
    (recCls : List Nat) (cvGs : List (ConstantVal md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
    classRecsRulesOkFO natOps (mkTrieOfEnv envT) (mkTrieOfEnv envR) g recCls cvGs pw cvs cs =
      classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
        (mkFEnv envR) g (classRecOf recCls cvGs) pw cvs cs
  | cvG :: cvs, c :: cs => by
    rw [classRecsRulesOkFO, classRecsRulesOk, classRulesOkFO_eq, silentM_bind_eq]
    rcases classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
      (mkFEnv envR) g (classRecOf recCls cvGs) cvG pw c (g.ctors.getD c []) with u | rhss
    · cases u; rfl
    dsimp only
    rw [classRecsRulesOkFO_eq' natOps envT envR g recCls cvGs pw cvs cs, silentM_bind_eq]
    rcases classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
      (mkFEnv envR) g (classRecOf recCls cvGs) pw cvs cs with u | _
    · cases u; rfl
    · rfl
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl

/-- The rule stage at the constructors' environment `env₂` and the rule-less recursors' trie
built from its trie. -/
theorem classRecsRulesOkFO_eq (natOps : Bool) (env₂ : Env md) (p : BlockShape md)
    (Ms : List (TargetMajor md)) (g : ClassGen md) (recCls : List Nat)
    (cvGs : List (ConstantVal md)) (pw : PropWhen) (cvs : List (ConstantVal md)) (cs : List Nat) :
    classRecsRulesOkFO natOps (mkTrieOfEnv env₂)
        (consBareRecsTrieFO p 0 (bareRecsFO Ms cvGs recCls) (mkTrieOfEnv env₂)) g recCls cvGs pw
        cvs cs =
      classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv env₂)
        (classFeR p Ms cvGs recCls (mkFEnv env₂)) g (classRecOf recCls cvGs) pw cvs cs := by
  rw [consBareRecsTrieFO_eq, classRecsRulesOkFO_eq', classFeR, consBlockRecsBareF_mkFEnv,
    bareRecsFO_eq]

end Ix.Kernel.BlockFast
