module

public import IxCK.Kernel.Checker.Indexed
public import IxCK.Kernel.Verify.CoreFast
public import IxCK.Kernel.Verify.CoreFinal

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Exact equivalence of first-order `checkNativeFast` & `checkModeledFO`

Proves:
* `checkNativeFast_eq`:
  `checkNativeFast env p₀ = checkNative (fastOpsSilent fastCheckFuel false) env p₀`
* `checkModeledFO_eq`:
  `checkModeledFO env block = checkModeledFast (fastOpsSilent fastCheckFuel false) env block`

Together with `Verify/InductivesFast.lean` (`checkNative_fast_rulesJ`,
`checkModeledFast_rulesJ`), this discharges full semantic soundness for the
closure-free, first-order `SilentM` inductive checkers in `TrieCheck` and `Indexed`.
-/

namespace Ix.Kernel

/-! ## `SilentM` monad reduction helpers -/

private theorem silentM_bind_eq {α β : Type} (x : SilentM md α) (f : α → SilentM md β) :
    (x >>= f) = match x with | .error () => .error () | .ok a => f a := by
  cases x with
  | error u => cases u; rfl
  | ok a => rfl

private theorem silentM_bind_ok {α β : Type} (a : α) (f : α → SilentM md β) :
    ((SilentM.ok a : SilentM md α) >>= f) = f a := rfl

private theorem silentM_bind_err {α β : Type} (f : α → SilentM md β) :
    ((SilentM.error () : SilentM md α) >>= f) = .error () := rfl

private theorem silentM_unwrapOr_eq {α : Type} (o : Option α) (err : CheckError md) :
    (unwrapOr o err : SilentM md α) = match o with | none => .error () | some a => .ok a := by
  cases o <;> rfl

private theorem silentM_throw_eq {α : Type} (err : CheckError md) :
    (throw err : SilentM md α) = .error () := rfl

private theorem silentM_pure_eq {α : Type} (a : α) :
    (pure a : SilentM md α) = .ok a := rfl

private theorem silentM_throw_bind {α β : Type} (err : CheckError md) (f : α → SilentM md β) :
    ((throw err : SilentM md α) >>= f) = .error () := rfl

private theorem silentM_pure_bind {α β : Type} (a : α) (f : α → SilentM md β) :
    ((pure a : SilentM md α) >>= f) = f a := rfl

private theorem unwrapOr_bind_silent {α β : Type} (o : Option α) (err : CheckError md)
    (f : α → SilentM md β) :
    ((unwrapOr o err : SilentM md α) >>= f) = match o with | none => .error () | some a => f a := by
  cases o <;> rfl

private theorem liftOptSilent_bind {α β : Type} (o : Option α) (f : α → SilentM md β) :
    (liftOptSilent (md := md) o >>= f) = match o with | none => .error () | some a => f a := by
  cases o <;> rfl

private theorem ite_not_bool {α : Sort _} (c : Bool) (a b : α) :
    (if (!c) = true then a else b) = (if c = true then b else a) := by
  cases c <;> rfl

private theorem fo_annotate (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).annotate env d e =
      annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false d e :=
  (annotateFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel false d e).symm

private theorem fo_inferType (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).inferType env d e =
      inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (inferFinal_eq_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_isDefEq (natOps : Bool) (env : Env md) (d : Nat) (a b : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).isDefEq env d a b =
      isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d a b :=
  (isDefEqFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d a b).symm

private theorem fo_ensureSort (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).ensureSort env d e =
      ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (ensureSortFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_whnf (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).whnf env d e =
      whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (whnfFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_leqLevel (natOps : Bool) (l r : Level) :
    (fastOpsSilentNat (md := md) natOps fastCheckFuel false).leqLevel l r =
      liftOptSilent (Level.leqPure fastCheckFuel l r) := rfl

/-! ## First-order helper equalities -/

private theorem levelParamsToLevels_eq :
    ∀ lps : List LevelParam, levelParamsToLevels lps = lps.map Level.param
  | [] => rfl
  | p :: rest => by simp only [levelParamsToLevels, List.map_cons, levelParamsToLevels_eq rest]

private theorem mapFvarTypeD_eq :
    ∀ es : List (Expr md), mapFvarTypeD es = es.map Expr.fvarTypeD
  | [] => rfl
  | e :: rest => by simp only [mapFvarTypeD, List.map_cons, mapFvarTypeD_eq rest]

private theorem mapCtorNames_eq :
    ∀ cs : List (ConstantVal md × Nat), mapCtorNames cs = cs.map (·.1.name)
  | [] => rfl
  | c :: rest => by simp only [mapCtorNames, List.map_cons, mapCtorNames_eq rest]

private theorem mapConstNames_eq :
    ∀ bs : List (ConstantInfo md), mapConstNames bs = bs.map (·.name)
  | [] => rfl
  | ci :: rest => by simp only [mapConstNames, List.map_cons, mapConstNames_eq rest]

private theorem filterRecs_eq :
    ∀ bs : List (ConstantInfo md),
      filterRecs bs = bs.filter (fun ci => match ci with | .recInfo _ _ _ _ => true | _ => false)
  | [] => rfl
  | ci :: rest => by cases ci <;> simp [filterRecs, filterRecs_eq rest]

private theorem filterNonRecs_eq :
    ∀ bs : List (ConstantInfo md),
      filterNonRecs bs = bs.filter (fun ci => match ci with | .recInfo _ _ _ _ => false | _ => true)
  | [] => rfl
  | ci :: rest => by cases ci <;> simp [filterNonRecs, filterNonRecs_eq rest]

private theorem filterRecs_eq_of (p : ConstantInfo md → Bool)
    (hp : ∀ ci, p ci = match ci with | .recInfo _ _ _ _ => true | _ => false) :
    ∀ bs : List (ConstantInfo md), filterRecs bs = bs.filter p
  | [] => rfl
  | ci :: rest => by
    have h := hp ci
    cases ci <;> simp [filterRecs, h, filterRecs_eq_of p hp rest]

private theorem filterNonRecs_eq_of (p : ConstantInfo md → Bool)
    (hp : ∀ ci, p ci = match ci with | .recInfo _ _ _ _ => false | _ => true) :
    ∀ bs : List (ConstantInfo md), filterNonRecs bs = bs.filter p
  | [] => rfl
  | ci :: rest => by
    have h := hp ci
    cases ci <;> simp [filterNonRecs, h, filterNonRecs_eq_of p hp rest]

private theorem allIsRecInfo_eq :
    ∀ bs : List (ConstantInfo md), allIsRecInfo bs = bs.all ConstantInfo.isRecInfo
  | [] => rfl
  | ci :: rest => by simp only [allIsRecInfo, List.all_cons, allIsRecInfo_eq rest]

private theorem recsFormSuffixFO_eq :
    ∀ bs : List (ConstantInfo md), recsFormSuffixFO bs = recsFormSuffix bs
  | [] => rfl
  | ci :: rest => by
    simp only [recsFormSuffixFO, recsFormSuffix, allIsRecInfo_eq, recsFormSuffixFO_eq rest]

private theorem zipParamBinders_eq :
    ∀ (xs : List (Expr md)) (bs : List (Expr md × BinderMeta)),
      zipParamBinders xs bs = List.zipWith (fun x b => (x.fvarTypeD, b.2)) xs bs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, b :: bs => by
    simp only [zipParamBinders, List.zipWith_cons_cons, zipParamBinders_eq xs bs]

private theorem mapLiftLooseBVars_eq (amount cutoff : Nat) :
    ∀ es : List (Expr md),
      mapLiftLooseBVars amount cutoff es = es.map (Expr.liftLooseBVars amount cutoff)
  | [] => rfl
  | e :: rest => by
    simp only [mapLiftLooseBVars, List.map_cons, liftLooseBVarsFO_eq,
      mapLiftLooseBVars_eq amount cutoff rest]

private theorem mapLowerBVars_eq (amount cutoff : Nat) :
    ∀ es : List (Expr md),
      mapLowerBVars amount cutoff es = es.map (Expr.lowerBVars amount cutoff)
  | [] => rfl
  | e :: rest => by
    simp only [mapLowerBVars, List.map_cons, mapLowerBVars_eq amount cutoff rest]

private theorem mapStructIdxAt_eq (nF o i l m : Nat) :
    ∀ es : List (Expr md),
      mapStructIdxAt nF o i l m es = es.map (structIdxAt nF o i l m)
  | [] => rfl
  | e :: rest => by
    simp only [mapStructIdxAt, List.map_cons, mapStructIdxAt_eq nF o i l m rest]

private theorem mkBVarDescAcc_eq (top : Nat) :
    ∀ (n : Nat) (acc : List (Expr md)),
      mkBVarDescAcc top n acc = ((List.range n).map fun k => Expr.bvar (top - 1 - k)) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [mkBVarDescAcc, mkBVarDescAcc_eq top n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem mkBVarDesc_eq (n : Nat) :
    (mkBVarDesc (md := md) n) = (List.range n).map (fun k => Expr.bvar (n - 1 - k)) := by
  simp only [mkBVarDesc, mkBVarDescAcc_eq, List.append_nil]

private theorem hasLooseBVarFO_eq : ∀ (e : Expr md) (i : Nat),
    hasLooseBVarFO i e = e.hasLooseBVarB i := by
  intro e
  induction e with
  | bvar j =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.bvar j : Expr md).bvarBound ≤ i
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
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
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
      dsimp only
      rw [ihf i, iha i]
  | lam ty body m iht ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.lam ty body m).bvarBound ≤ i
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
      dsimp only
      rw [iht i, ihb (i + 1)]
  | forallE ty body m iht ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.forallE ty body m).bvarBound ≤ i
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
      dsimp only
      rw [iht i, ihb (i + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.letE ty val body lmeta).bvarBound ≤ i
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
      dsimp only
      rw [iht i, ihv i, ihb (i + 1)]
  | proj s k sub ihs =>
    intro i
    unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq]
    by_cases hle : (Expr.proj s k sub).bvarBound ≤ i
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
    · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]
      dsimp only
      rw [ihs i]

private theorem structUsedLaterFO_eq (cty : Expr md) (nP j : Nat) :
    structUsedLaterFO cty nP j = structUsedLater cty nP j := by
  unfold structUsedLaterFO structUsedLater
  rw [stripPisFO_eq]
  cases cty.stripPis (nP + j + 1) with
  | none => rfl
  | some p => exact hasLooseBVarFO_eq p.2 0

private theorem structFieldTeleOfFO_eq (cty : Expr md) (nP nF i : Nat) :
    structFieldTeleOfFO cty nP nF i = structFieldTeleOf cty nP nF i := by
  unfold structFieldTeleOfFO structFieldTeleOf
  rw [stripPisFO_eq]
  cases cty.stripPis (nP + nF) <;> rfl

private theorem structFieldIdxOfFO_eq (cty : Expr md) (nP nF i : Nat) :
    structFieldIdxOfFO cty nP nF i = structFieldIdxOf cty nP nF i := by
  unfold structFieldIdxOfFO structFieldIdxOf
  rw [stripPisFO_eq]
  cases cty.stripPis (nP + nF) with
  | none => rfl
  | some p => simp only [Expr.getAppArgsFast_eq]

private theorem ctorTeleOkFO_eq (ty : Expr md) (k : Nat) :
    ctorTeleOkFO ty k = Expr.ctorTeleOk ty k := by
  unfold ctorTeleOkFO Expr.ctorTeleOk
  rw [stripPisFO_eq]
  cases ty.stripPis k with
  | none => rfl
  | some p => rcases p with ⟨_, body⟩; dsimp only; cases body.getAppFn <;> rfl

private theorem instPisAtLiftFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtLiftFO as e = Expr.instPisAtLift as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE _ body _ =>
      simp only [instPisAtLiftFO, Expr.instPisAtLift, instantiate1LiftFO_eq]
      exact instPisAtLiftFO_eq as (body.instantiate1Lift a)
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem openPisAtFvarsFO_eq :
    ∀ (n : Nat) (e : Expr md) (i : Nat), openPisAtFvarsFO n e i = openPisAtFvars n e i
  | 0, _, _ => rfl
  | n + 1, e, i => by
    cases e with
    | forallE dom body _ =>
      simp only [openPisAtFvarsFO, openPisAtFvars, instantiate1FO_eq, openPisAtFvarsFO_eq n]
      cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem isEqHeadFO_eq (e : Expr md) : isEqHeadFO e = isEqHead e := by
  cases e with
  | const c us =>
    cases us with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => simp only [isEqHeadFO, isEqHead, keyEqFO_eq]
      | cons _ _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem eqHeadLevelFO_eq (e : Expr md) : eqHeadLevelFO e = eqHeadLevel e := by
  cases e with
  | const _ us =>
    cases us with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem nativeCounts?FO_eq (nPd : Nat) (cvT : ConstantVal md)
    (cs : List (ConstantVal md × Nat × Nat)) (mI rP : Nat) :
    nativeCounts?FO nPd cvT cs mI rP = nativeCounts? nPd cvT cs mI rP := by
  unfold nativeCounts?FO nativeCounts?
  cases cvT.type.piBinders with
  | mk bs body =>
    cases body <;> simp only [natBeq_eq_beq]

private theorem nativeRecLpsOkFO_eq (p : InductiveShape md) :
    nativeRecLpsOkFO p = nativeRecLpsOk p := by
  unfold nativeRecLpsOkFO nativeRecLpsOk
  cases p.large <;> simp only [natListEqFO_eq]

private theorem ctorNamesFO_eq :
    ∀ cs : List (ConstantVal md × Nat), ctorNamesFO cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [ctorNamesFO, List.map_cons, ctorNamesFO_eq rest]

private theorem nativeCapsAtFO_eq (p : InductiveShape md) (isRec : Bool) :
    nativeCapsAtFO p isRec = nativeCapsAt p isRec := by
  unfold nativeCapsAtFO nativeCapsAt
  cases p.ctors with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | nil => simp only [natBeq_eq_beq]
    | cons c₂ rest₂ => simp only [ctorNamesFO_eq]

private theorem allFvarTypeDResolveIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ xs : List (Expr md),
      allFvarTypeDResolveIdx trie xs = xs.all (fun x => x.fvarTypeD.constsResolve env)
  | [] => rfl
  | x :: rest => by
    simp only [allFvarTypeDResolveIdx, List.all_cons, constsResolveIdx_eq hag,
      allFvarTypeDResolveIdx_eq hag rest]

private theorem allExprResolveIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ es : List (Expr md),
      allExprResolveIdx trie es = es.all (fun e => e.constsResolve env)
  | [] => rfl
  | e :: rest => by
    simp only [allExprResolveIdx, List.all_cons, constsResolveIdx_eq hag,
      allExprResolveIdx_eq hag rest]

private theorem allProjBodyOkIdx_eq (lps : List LevelParam) {trie : FinalTrie md} {env : Env md}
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

private theorem allProjFnFreeIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (T : Key md) :
    ∀ n : Nat,
      allProjFnFreeIdx trie T n = (List.range n).all (fun j => (env.find? (projFnName T j)).isNone)
  | 0 => rfl
  | n + 1 => by
    simp only [allProjFnFreeIdx, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, allProjFnFreeIdx_eq hag T n, hag]

private theorem recRulePlainFO_eq (recTy : Expr md) (mI rP cnP : Nat) (cjLps : List LevelParam) :
    recRulePlainFO recTy mI rP cnP cjLps = Expr.recRulePlain recTy mI rP cnP cjLps := by
  unfold recRulePlainFO Expr.recRulePlain
  rw [stripPisFO_eq]
  cases recTy.stripPis mI with
  | none => simp
  | some p =>
    rcases p with ⟨_, body⟩
    dsimp only
    cases body with
    | forallE dom _ _ =>
      dsimp only
      rw [Expr.getAppArgsFast_eq, mkBVarDescAcc_eq, List.append_nil, exprListEqFO_eq]
      cases dom.getAppFn with
      | const _ ls =>
        dsimp only
        have hlv : levelListEqFO ls (levelParamsToLevels cjLps) =
            decide (ls = cjLps.map Level.param) := by
          rw [levelListEqFO_eq, levelParamsToLevels_eq, Bool.eq_iff_iff, beq_iff_eq,
            decide_eq_true_eq]
        rw [hlv]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem structPsAtFO_eq (o nP : Nat) :
    (structPsAtFO (md := md) o nP) = structPsAt o nP := by
  simp only [structPsAtFO, structPsAt, mkBVarDescAcc_eq, List.append_nil]

private theorem structCtorSpineAtFO_eq (C : Key md) (lps : List LevelParam) (o nP nF : Nat) :
    structCtorSpineAtFO C lps o nP nF = structCtorSpineAt C lps o nP nF := by
  simp only [structCtorSpineAtFO, structCtorSpineAt, levelParamsToLevels_eq,
    structPsAtFO_eq, mkBVarDesc_eq]

private theorem structFamIFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx e o : Nat) :
    structFamIFO T lps nP nIdx e o = structFamI T lps nP nIdx e o := by
  simp only [structFamIFO, structFamI, levelParamsToLevels_eq, structPsAtFO_eq]

private theorem structCtorResidOkFO_eq (T : Key md) (lps : List LevelParam)
    (nP o nIdx : Nat) (cbody : Expr md) :
    structCtorResidOkFO T lps nP o nIdx cbody = structCtorResidOk T lps nP o nIdx cbody := by
  simp only [structCtorResidOkFO, structCtorResidOk, Expr.getAppArgsFast_eq,
    exprEqFO_eq, natBeq_eq_beq, exprListEqFO_eq, levelParamsToLevels_eq, structPsAtFO_eq]

private theorem replacePisPwFO_eq (pw : PropWhen) :
    ∀ (k : Nat) (e b : Expr md), replacePisPwFO pw k e b = Expr.replacePisPw pw k e b
  | 0, _, _ => rfl
  | k + 1, .forallE ty rest _, b => by
    simp only [replacePisPwFO, Expr.replacePisPw, replacePisPwFO_eq pw k rest b]
    cases Expr.replacePisPw pw k rest b <;> rfl
  | _ + 1, .bvar _, _ | _ + 1, .fvar _ _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .app _ _, _ | _ + 1, .lam _ _ _, _ | _ + 1, .letE _ _ _ _, _ | _ + 1, .lit _, _
  | _ + 1, .proj _ _ _, _ => rfl

private theorem pisToLamsPwFO_eq (pw : PropWhen) :
    ∀ (k : Nat) (e b : Expr md), pisToLamsPwFO pw k e b = Expr.pisToLamsPw pw k e b
  | 0, _, _ => rfl
  | k + 1, .forallE ty rest _, b => by
    simp only [pisToLamsPwFO, Expr.pisToLamsPw, pisToLamsPwFO_eq pw k rest b]
    cases Expr.pisToLamsPw pw k rest b <;> rfl
  | _ + 1, .bvar _, _ | _ + 1, .fvar _ _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .app _ _, _ | _ + 1, .lam _ _ _, _ | _ + 1, .letE _ _ _ _, _ | _ + 1, .lit _, _
  | _ + 1, .proj _ _ _, _ => rfl

private theorem structMotiveTyIFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ℓ : Level) (itele : Expr md) :
    structMotiveTyIFO T lps nP nIdx ℓ itele = structMotiveTyI T lps nP nIdx ℓ itele := by
  simp only [structMotiveTyIFO, structMotiveTyI, replacePisPwFO_eq, structFamIFO_eq]

private theorem structRecPrefixAtFO_eq (nP n nF e : Nat) :
    (structRecPrefixAtFO (md := md) nP n nF e) = structRecPrefixAt nP n nF e := by
  simp only [structRecPrefixAtFO, structRecPrefixAt, structPsAtFO_eq,
    mkBVarDescAcc_eq, List.append_nil]

private theorem structProjGuardFold_eq (cty : Expr md) (nP : Nat) (sorts : List Level)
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

private theorem structProjGuardsAcc_eq (cty : Expr md) (nP : Nat) (sorts : List Level) :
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

private theorem structProjGuardsFO_eq (cty : Expr md) (nP nF : Nat) (sorts : List Level) :
    structProjGuardsFO cty nP nF sorts = structProjGuards cty nP nF sorts := by
  simp only [structProjGuardsFO, structProjGuards, structProjGuardsAcc_eq, List.append_nil]

private theorem structProjBodiesGoFO_eq (T : Key md) :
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

private theorem structProjBodiesFO_eq (T : Key md) (nP nF : Nat) (cty : Expr md) :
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

private theorem allNoMentionsConst_eq (T : Key md) :
    ∀ es : List (Expr md),
      allNoMentionsConst T es = es.all (fun a => !a.mentionsConst T)
  | [] => rfl
  | a :: rest => by
    simp only [allNoMentionsConst, exprMentionsConstFO_eq, List.all_cons,
      allNoMentionsConst_eq T rest]

private theorem recFamOkFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat)
    (e : Expr md) :
    recFamOkFO T lps nP nIdx o e = recFamOk T lps nP nIdx o e := by
  simp only [recFamOkFO, recFamOk, Expr.getAppArgsFast_eq, exprEqFO_eq, natBeq_eq_beq,
    exprListEqFO_eq, levelParamsToLevels_eq, structPsAtFO_eq, allNoMentionsConst_eq]

private theorem recPositivityFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) :
    ∀ (e : Expr md) (k : Nat),
      recPositivityFO T lps nP nIdx o e k = recPositivity T lps nP nIdx o e k
  | .forallE dom body _, k => by
    simp only [recPositivityFO, recPositivity, exprMentionsConstFO_eq,
      recPositivityFO_eq T lps nP nIdx o body (k + 1)]
  | .bvar _, k | .fvar _ _, k | .sort _, k | .const _ _, k | .app _ _, k | .lam _ _ _, k
  | .letE _ _ _ _, k | .lit _, k | .proj _ _ _, k => by
    simp only [recPositivityFO, recPositivityLeafFO, recPositivity, exprMentionsConstFO_eq,
      exprEqFO_eq, natBeq_eq_beq, exprListEqFO_eq, keyEqFO_eq, levelParamsToLevels_eq,
      Expr.getAppArgsFast_eq, structPsAtFO_eq, recFamOkFO_eq]
    cases Expr.getAppFn _ <;> rfl

private theorem recFieldKindFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat)
    (dom : Expr md) :
    recFieldKindFO T lps nP nIdx o dom = recFieldKind T lps nP nIdx o dom := by
  simp only [recFieldKindFO, recFieldKind, exprMentionsConstFO_eq, recPositivityFO_eq]

private theorem recCtorKindsAcc_eq (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (cbs : List (Expr md × BinderMeta)) :
    ∀ (n : Nat) (acc : List RecFieldKind),
      recCtorKindsAcc T lps nP nIdx cty cbs n acc =
        ((List.range n).map fun i =>
          match recFieldKind T lps nP nIdx i (cbs.getD (nP + i) default).1 with
          | .recursive => if structUsedLater cty nP i then .unsupported else .recursive
          | .reflexive => if structUsedLater cty nP i then .unsupported else .reflexive
          | k => k) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    simp only [recCtorKindsAcc, recCtorKindsAcc_eq T lps nP nIdx cty cbs i,
      recFieldKindFO_eq, structUsedLaterFO_eq, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append]
    cases recFieldKind T lps nP nIdx i (cbs.getD (nP + i) default).1 <;> rfl

private theorem negateKindList_eq :
    ∀ ks : List RecFieldKind, negateKindList ks = ks.map (fun _ => .negative)
  | [] => rfl
  | _ :: rest => by simp only [negateKindList, List.map_cons, negateKindList_eq rest]

private theorem recCtorKindsFO_eq (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (c : ConstantVal md × Nat) :
    recCtorKindsFO T lps nP nIdx c = recCtorKinds T lps nP nIdx c := by
  unfold recCtorKindsFO recCtorKinds
  rw [stripPisFO_eq]
  cases c.1.type.stripPis (nP + c.2) with
  | none => rfl
  | some p =>
    simp only [recCtorKindsAcc_eq, List.append_nil, allNoMentionsConst_eq,
      Expr.getAppArgsFast_eq, negateKindList_eq] <;> rfl

private theorem recIdxOfAcc_eq (ks : List RecFieldKind) :
    ∀ (n : Nat) (acc : List Nat),
      recIdxOfAcc ks n acc =
        ((List.range n).filter fun i =>
          ks.getD i .ordinary == .recursive || ks.getD i .ordinary == .reflexive) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    simp only [recIdxOfAcc, recIdxOfAcc_eq ks i, List.range_succ, List.filter_append,
      List.filter_cons, List.filter_nil]
    cases ks.getD i .ordinary <;> simp [List.append_assoc]

private theorem recIdxOfFO_eq (ks : List RecFieldKind) :
    recIdxOfFO ks = recIdxOf ks := by
  simp only [recIdxOfFO, recIdxOf, recIdxOfAcc_eq, List.append_nil]

private theorem mentionsFvarFO_eq (q : Nat) :
    ∀ e : Expr md, mentionsFvarFO q e = e.mentionsFvar q
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by
    first
    | rfl
    | (unfold Expr.mentionsFvar Expr.fvarLeaves; rfl)
    | simp [mentionsFvarFO, Expr.mentionsFvar, Expr.fvarLeaves]
  | .fvar idx ty => by
    simp only [mentionsFvarFO, natBeq_eq_beq, Expr.mentionsFvar_fvar, mentionsFvarFO_eq q ty]
  | .app f a => by
    simp only [mentionsFvarFO, Expr.mentionsFvar_app, mentionsFvarFO_eq q f, mentionsFvarFO_eq q a]
  | .lam ty b _ => by
    simp only [mentionsFvarFO, Expr.mentionsFvar_lam, mentionsFvarFO_eq q ty, mentionsFvarFO_eq q b]
  | .forallE ty b _ => by
    simp only [mentionsFvarFO, Expr.mentionsFvar_forallE, mentionsFvarFO_eq q ty,
      mentionsFvarFO_eq q b]
  | .letE t v b _ => by
    simp only [mentionsFvarFO, Expr.mentionsFvar_letE, mentionsFvarFO_eq q t,
      mentionsFvarFO_eq q v, mentionsFvarFO_eq q b]
  | .proj _ _ e => by
    simp only [mentionsFvarFO, Expr.mentionsFvar_proj, mentionsFvarFO_eq q e]

private theorem anyFvarTypeDMentionsFvar_eq (q : Nat) :
    ∀ ys : List (Expr md),
      anyFvarTypeDMentionsFvar q ys = ys.any (fun y => y.fvarTypeD.mentionsFvar q)
  | [] => rfl
  | y :: rest => by
    simp only [anyFvarTypeDMentionsFvar, List.any_cons, mentionsFvarFO_eq,
      anyFvarTypeDMentionsFvar_eq q rest]

private theorem constsResolveShallowIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (e : Expr md) :
    constsResolveShallowIdx trie e = e.constsResolveShallow env := by
  simp only [constsResolveShallowIdx, Expr.constsResolveShallow, constsResolveIdx_eq hag]

private theorem allExprResolveShallowIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ es : List (Expr md),
      allExprResolveShallowIdx trie es = es.all (fun e => e.constsResolveShallow env)
  | [] => rfl
  | e :: rest => by
    simp only [allExprResolveShallowIdx, List.all_cons, constsResolveShallowIdx_eq hag,
      allExprResolveShallowIdx_eq hag rest]

private theorem allFvarTypeDResolveShallowIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ as : List (Expr md),
      allFvarTypeDResolveShallowIdx trie as = as.all (fun a => a.fvarTypeD.constsResolveShallow env)
  | [] => rfl
  | a :: rest => by
    simp only [allFvarTypeDResolveShallowIdx, List.all_cons, constsResolveShallowIdx_eq hag,
      allFvarTypeDResolveShallowIdx_eq hag rest]

private theorem nativeOpenedFieldsOkIdx_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (fvsP xFvs : List (Expr md)) (xrest : Expr md) (ks : List RecFieldKind) :
    ∀ n : Nat,
      nativeOpenedFieldsOkIdx trie₀ T lps nP nIdx fvsP xFvs xrest ks n =
        (List.range n).all fun i =>
          match xFvs[i]?, ks.getD i .ordinary with
          | some x, .ordinary => x.fvarTypeD.constsResolveShallow env₀
          | some x, .recursive =>
            x.fvarTypeD.getAppFn == Expr.const T (lps.map .param) &&
            x.fvarTypeD.getAppArgs.take nP == fvsP &&
            x.fvarTypeD.getAppArgs.length == nP + nIdx &&
            (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₀) &&
            !(xFvs.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
            !xrest.mentionsFvar (nP + i)
          | some x, .reflexive =>
            match openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
            | some (afvs, body) =>
              afvs.length != 0 &&
              afvs.all (fun a => a.fvarTypeD.constsResolveShallow env₀) &&
              body.getAppFn == Expr.const T (lps.map .param) &&
              body.getAppArgs.take nP == fvsP &&
              body.getAppArgs.length == nP + nIdx &&
              (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₀) &&
              !(xFvs.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
              !xrest.mentionsFvar (nP + i)
            | none => false
          | _, _ => false
  | 0 => rfl
  | i + 1 => by
    simp only [nativeOpenedFieldsOkIdx, List.range_succ, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, nativeOpenedFieldsOkIdx_eq hag₀ T lps nP nIdx fvsP xFvs xrest ks i,
      constsResolveShallowIdx_eq hag₀, Expr.getAppArgsFast_eq, levelParamsToLevels_eq,
      allExprResolveShallowIdx_eq hag₀, allFvarTypeDResolveShallowIdx_eq hag₀,
      anyFvarTypeDMentionsFvar_eq, mentionsFvarFO_eq, openPisAtFvarsFO_eq,
      exprEqFO_eq, exprListEqFO_eq, natBeq_eq_beq]
    cases xFvs[i]? with
    | none => rfl
    | some x =>
      cases ks.getD i .ordinary with
      | ordinary | recursive | negative | unsupported => rfl
      | reflexive =>
        dsimp only
        cases openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
        | none => rfl
        | some q =>
          rcases q with ⟨_, _⟩
          dsimp only
          simp only [bne, Bool.and_assoc]

private theorem nativeOpenedOkIdx_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (nF : Nat) (ks : List RecFieldKind) :
    nativeOpenedOkIdx trie₀ T lps nP nIdx cty nF ks =
      nativeOpenedOk env₀ T lps nP nIdx cty nF ks := by
  unfold nativeOpenedOkIdx nativeOpenedOk
  simp only [openPisAtFvarsFO_eq, Expr.getAppArgsFast_eq, allExprResolveShallowIdx_eq hag₀,
    nativeOpenedFieldsOkIdx_eq hag₀]
  cases openPisAtFvars nP cty 0 with
  | none => rfl
  | some p =>
    rcases p with ⟨_, rest⟩
    dsimp only
    cases openPisAtFvars nF rest nP with
    | none => rfl
    | some q => rcases q with ⟨_, _⟩; rfl

private theorem nativeFieldsOkAtIdx_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) :
    ∀ n : Nat,
      nativeFieldsOkAtIdx trie₀ T lps nP nIdx ctorsA kinds n =
        (List.range n).all fun j =>
          match ctorsA[j]?, kinds[j]? with
          | some cA, some ks =>
            ks.length == cA.2 && nativeOpenedOk env₀ T lps nP nIdx cA.1.type cA.2 ks
          | _, _ => false
  | 0 => rfl
  | j + 1 => by
    simp only [nativeFieldsOkAtIdx, List.range_succ, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, nativeFieldsOkAtIdx_eq hag₀ T lps nP nIdx ctorsA kinds j,
      nativeOpenedOkIdx_eq hag₀, natBeq_eq_beq]
    cases ctorsA[j]? with
    | none => rfl
    | some cA => cases kinds[j]? <;> rfl

private theorem nativeFieldsOkIdx_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) :
    nativeFieldsOkIdx trie₀ T lps nP nIdx ctorsA kinds =
      nativeFieldsOk env₀ T lps nP nIdx ctorsA kinds := by
  simp only [nativeFieldsOkIdx, nativeFieldsOk, natBeq_eq_beq, nativeFieldsOkAtIdx_eq hag₀]
  congr 1

private theorem kindListIsRec_eq :
    ∀ ks : List RecFieldKind,
      kindListIsRec ks = ks.any (fun k => k == .recursive || k == .reflexive)
  | [] => rfl
  | k :: rest => by
    cases k <;> simp [kindListIsRec, kindListIsRec_eq rest]

private theorem nativeIsRecFO_eq :
    ∀ kss : List (List RecFieldKind), nativeIsRecFO kss = nativeIsRec kss
  | [] => rfl
  | ks :: rest => by
    simp only [nativeIsRecFO, nativeIsRec, List.any_cons, kindListIsRec_eq, nativeIsRecFO_eq rest]

private theorem nativeCapsFO_eq (p : NativeParts md) :
    nativeCapsFO p = nativeCaps p := by
  simp only [nativeCapsFO, nativeCaps, nativeCapsAtFO_eq, nativeIsRecFO_eq]

private theorem bindersAnyMentionsConst_eq (T : Key md) :
    ∀ bs : List (Expr md × BinderMeta),
      bindersAnyMentionsConst T bs = bs.any (fun b => b.1.mentionsConst T)
  | [] => rfl
  | b :: rest => by
    simp only [bindersAnyMentionsConst, exprMentionsConstFO_eq, List.any_cons,
      bindersAnyMentionsConst_eq T rest]

private theorem nativeRawRecFO_eq (p : NativeParts md) :
    nativeRawRecFO p = nativeRawRec p := by
  unfold nativeRawRecFO nativeRawRec
  cases p.ctors with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      simp only [stripPisFO_eq, bindersAnyMentionsConst_eq]
      cases c.1.type.stripPis (p.nP + c.2) <;> rfl

private theorem nativeRecPinOkAtFO_eq (rules : List (RecRule md))
    (cs : List (ConstantVal md × Nat × Nat)) :
    ∀ n : Nat,
      nativeRecPinOkAtFO rules cs n =
        (List.range n).all fun j =>
          match rules[j]?, cs[j]? with
          | some rule, some (cvC, _, nF) => rule.ctor == cvC.name && rule.nfields == nF
          | _, _ => false
  | 0 => rfl
  | j + 1 => by
    simp only [nativeRecPinOkAtFO, List.range_succ, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, nativeRecPinOkAtFO_eq rules cs j, keyEqFO_eq, natBeq_eq_beq]
    cases rules[j]? with
    | none => rfl
    | some rule => cases cs[j]? <;> rfl

private theorem sumSplitFO_eq :
    ∀ bs : List (ConstantInfo md), sumSplitFO bs = sumSplit bs
  | [] => rfl
  | [.recInfo _ _ _ _] => rfl
  | .recInfo _ _ _ _ :: _ :: _ => rfl
  | .ctorInfo _ _ _ :: rest => by
    unfold sumSplitFO sumSplit
    rw [sumSplitFO_eq rest]
    cases sumSplit rest <;> rfl
  | .axiomInfo _ :: _ | .defnInfo _ _ _ :: _ | .thmInfo _ _ :: _ | .indInfo _ _ :: _
  | .projInfo _ :: _ => rfl

private theorem nativeRecPinOkFO_eq (p : InductiveShape md) (block : List (ConstantInfo md)) :
    nativeRecPinOkFO p block = nativeRecPinOk p block := by
  unfold nativeRecPinOkFO nativeRecPinOk
  cases block with
  | nil => rfl
  | cons ci rest =>
    cases ci with
    | indInfo _ _ =>
      simp only [sumSplitFO_eq, natBeq_eq_beq, nativeRecPinOkAtFO_eq]
      cases sumSplit rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem allShapeCtorsOk_eq (nP : Nat) (lps : List LevelParam) :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      allShapeCtorsOk nP lps cs =
        cs.all (fun c => c.2.1 == nP && c.1.levelParams == lps &&
          reservedBasisNames.contains c.1.name == false)
  | [] => rfl
  | c :: rest => by
    simp only [allShapeCtorsOk, natBeq_eq_beq, natListEqFO_eq, keyListContainsFO_eq,
      List.all_cons, allShapeCtorsOk_eq nP lps rest, Bool.and_assoc]
    cases reservedBasisNames.contains c.1.name <;> rfl

private theorem mapShapeCtors_eq :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      mapShapeCtors cs = cs.map (fun c => (c.1, c.2.2))
  | [] => rfl
  | c :: rest => by simp only [mapShapeCtors, List.map_cons, mapShapeCtors_eq rest]

private theorem mapRuleRhss_eq :
    ∀ rs : List (RecRule md), mapRuleRhss rs = rs.map (·.rhs)
  | [] => rfl
  | r :: rest => by simp only [mapRuleRhss, List.map_cons, mapRuleRhss_eq rest]

private theorem nativeShape?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    nativeShape?FO nPd block = nativeShape? nPd block := by
  unfold nativeShape?FO nativeShape?
  cases block with
  | nil => rfl
  | cons ci rest =>
    cases ci with
    | indInfo cvT _ =>
      simp only [sumSplitFO_eq, nativeCounts?FO_eq, keyListContainsFO_eq, allShapeCtorsOk_eq,
        stripPisFO_eq, levelIsZeroFO_eq, mapShapeCtors_eq, mapRuleRhss_eq, natListEqFO_eq,
        natListContainsFO_eq]
      cases sumSplit rest with
      | none => rfl
      | some q =>
        rcases q with ⟨cs, cvR, mI, rP, rules⟩
        dsimp only
        cases nativeCounts? nPd cvT cs mI rP with
        | none => rfl
        | some p =>
          rcases p with ⟨nP, nIdx⟩
          dsimp only
          have h1 : (!reservedBasisNames.contains cvT.name) =
              (reservedBasisNames.contains cvT.name == false) := by
            cases reservedBasisNames.contains cvT.name <;> rfl
          have h2 : (!reservedBasisNames.contains cvR.name) =
              (reservedBasisNames.contains cvR.name == false) := by
            cases reservedBasisNames.contains cvR.name <;> rfl
          rw [h1, h2]
          cases cvT.type.stripPis (nP + nIdx) with
          | none => rfl
          | some r => rcases r with ⟨_, body⟩; cases body <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

theorem nativeParts?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    nativeParts?FO nPd block = nativeParts? nPd block := by
  unfold nativeParts?FO nativeParts?
  rw [nativeShape?FO_eq]
  cases nativeShape? nPd block with
  | none => rfl
  | some p => simp only [Option.map, nativeRecPinOkFO_eq]

private theorem mapRecCtorKinds_eq (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      mapRecCtorKinds T lps nP nIdx cs = cs.mapM (recCtorKinds T lps nP nIdx)
  | [] => rfl
  | c :: rest => by
    simp only [mapRecCtorKinds, List.mapM_cons, recCtorKindsFO_eq]
    cases h1 : recCtorKinds T lps nP nIdx c with
    | none => rfl
    | some ks =>
      simp only [bind, Option.bind, mapRecCtorKinds_eq T lps nP nIdx rest]
      cases rest.mapM (recCtorKinds T lps nP nIdx) <;> rfl

private theorem kindListAnyNeg_eq :
    ∀ ks : List RecFieldKind, kindListAnyNeg ks = ks.any (· == .negative)
  | [] => rfl
  | k :: rest => by cases k <;> simp [kindListAnyNeg, kindListAnyNeg_eq rest]

private theorem kindsAnyNeg_eq :
    ∀ kss : List (List RecFieldKind), kindsAnyNeg kss = kss.any (fun ks => ks.any (· == .negative))
  | [] => rfl
  | ks :: rest => by
    simp only [kindsAnyNeg, List.any_cons, kindListAnyNeg_eq, kindsAnyNeg_eq rest]

private theorem kindListAnyUnsup_eq :
    ∀ ks : List RecFieldKind, kindListAnyUnsup ks = ks.any (· == .unsupported)
  | [] => rfl
  | k :: rest => by cases k <;> simp [kindListAnyUnsup, kindListAnyUnsup_eq rest]

private theorem kindsAnyUnsup_eq :
    ∀ kss : List (List RecFieldKind),
      kindsAnyUnsup kss = kss.any (fun ks => ks.any (· == .unsupported))
  | [] => rfl
  | ks :: rest => by
    simp only [kindsAnyUnsup, List.any_cons, kindListAnyUnsup_eq, kindsAnyUnsup_eq rest]

private theorem allRecRulePlain_eq (recTy : Expr md) (mI rP nP : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      allRecRulePlain recTy mI rP nP cs =
        cs.all (fun c => Expr.recRulePlain recTy mI rP nP c.1.levelParams)
  | [] => rfl
  | c :: rest => by
    simp only [allRecRulePlain, List.all_cons, recRulePlainFO_eq,
      allRecRulePlain_eq recTy mI rP nP rest]

private theorem nativeCtors4FO_eq :
    ∀ (cs : List (ConstantVal md × Nat)) (kss : List (List RecFieldKind)),
      nativeCtors4FO cs kss = nativeCtors4 cs kss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, ks :: kss => by
    simp only [nativeCtors4FO, nativeCtors4, List.zipWith_cons_cons, recIdxOfFO_eq]
    exact congrArg _ (nativeCtors4FO_eq cs kss)

private theorem recRuleKOfIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (ctor : Key md) :
    recRuleKOfIdx trie ctor = recRuleKOf env.find? ctor := by
  unfold recRuleKOfIdx recRuleKOf
  rw [hag ctor]
  cases env.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        rw [hag T]
        cases env.find? T with
        | none => rfl
        | some ciT => cases ciT <;> simp only [natBeq_eq_beq]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem recRuleEtaOfIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (recName ctor : Key md) :
    recRuleEtaOfIdx trie recName ctor = recRuleEtaOf env.find? recName ctor := by
  unfold recRuleEtaOfIdx recRuleEtaOf
  rw [hag ctor]
  cases env.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        rw [hag T]
        cases env.find? T with
        | none => rfl
        | some ciT => cases ciT <;> simp only [optKeyEqFO_eq, keyIsProjFnShapeFO_eq, natListEqFO_eq]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem recRuleBitsIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (recName : Key md) (rl : RecRule md) :
    recRuleBitsIdx trie recName rl = recRuleBits env.find? recName rl := by
  simp only [recRuleBitsIdx, recRuleBits, recRuleKOfIdx_eq hag, recRuleEtaOfIdx_eq hag]

private theorem sumRulesIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRulesIdx trie recName nP mI rP recTy cs rhss =
        sumRules env.find? recName nP mI rP recTy cs rhss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, rhs :: rhss => by
    simp only [sumRulesIdx, sumRules, recRuleBitsIdx_eq hag, recRulePlainFO_eq,
      sumRulesIdx_eq hag recName nP mI rP recTy cs rhss]

private theorem findCVIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (n : Key md) :
    findCVIdx trie n = env.findCV? n := by
  unfold findCVIdx Env.findCV?
  rw [hag n]
  cases env.find? n <;> rfl

private theorem renameConstsBlock_eq (blockNames : List (Key md)) :
    ∀ e : Expr md,
      renameConstsBlock blockNames e =
        e.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const _ _ => by simp only [renameConstsBlock, Expr.renameConsts, renameKeyBlock, keyListContainsFO_eq]
  | .fvar _ ty => congrArg _ (renameConstsBlock_eq blockNames ty)
  | .app a b => by
    simp only [renameConstsBlock, Expr.renameConsts,
      renameConstsBlock_eq blockNames a, renameConstsBlock_eq blockNames b]
  | .lam t b _ => by
    simp only [renameConstsBlock, Expr.renameConsts,
      renameConstsBlock_eq blockNames t, renameConstsBlock_eq blockNames b]
  | .forallE t b _ => by
    simp only [renameConstsBlock, Expr.renameConsts,
      renameConstsBlock_eq blockNames t, renameConstsBlock_eq blockNames b]
  | .letE t v b _ => by
    simp only [renameConstsBlock, Expr.renameConsts,
      renameConstsBlock_eq blockNames t, renameConstsBlock_eq blockNames v,
      renameConstsBlock_eq blockNames b]
  | .proj _ _ e => congrArg _ (renameConstsBlock_eq blockNames e)

private theorem mapInstSpineBlock_eq (blockNames : List (Key md)) (vals : List (Expr md)) (top : Nat) :
    ∀ pins : List (Expr md),
      mapInstSpineBlock blockNames vals top pins =
        pins.map (fun p => Expr.instSpine vals top
          (p.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)))
  | [] => rfl
  | p :: rest => by
    simp only [mapInstSpineBlock, List.map_cons, instSpineFO_eq, renameConstsBlock_eq,
      mapInstSpineBlock_eq blockNames vals top rest]

private theorem mapInstSpinePlain_eq (vals : List (Expr md)) (top : Nat) :
    ∀ pins : List (Expr md),
      mapInstSpinePlain vals top pins = pins.map (fun p => Expr.instSpine vals top p)
  | [] => rfl
  | p :: rest => by
    simp only [mapInstSpinePlain, List.map_cons, instSpineFO_eq,
      mapInstSpinePlain_eq vals top rest]

/-! ## First-order `NativeParts` generator equalities -/

private theorem structTeleAtAcc_eq (nF o i l : Nat) (pw : PropWhen)
    (tele : List (Expr md × BinderMeta)) :
    ∀ (k : Nat) (acc : List (Expr md × BinderMeta)),
      structTeleAtAcc nF o i l pw tele k acc =
        ((List.range k).map fun j =>
          let b := tele.getD j default
          (structIdxAt nF o i l j b.1, ({ pw := pw } : BinderMeta))) ++ acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [structTeleAtAcc, structTeleAtAcc_eq nF o i l pw tele k, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem structTeleAtFast_eq (nF o i l : Nat) (pw : PropWhen)
    (tele : List (Expr md × BinderMeta)) :
    structTeleAtFast nF o i l pw tele = structTeleAt nF o i l pw tele := by
  simp only [structTeleAtFast, structTeleAt, structTeleAtAcc_eq, List.append_nil]

private theorem structIhAppFast_eq (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF i : Nat) (tele : List (Expr md × BinderMeta)) (idx : List (Expr md)) :
    structIhAppFast recC rlvls pw nP n nF i tele idx =
      structIhApp recC rlvls pw nP n nF i tele idx := by
  simp only [structIhAppFast, structIhApp, structTeleAtFast_eq, structRecPrefixAtFO_eq,
    mapStructIdxAt_eq, mkBVarDesc_eq, structTeleVars]

private theorem mapStructIhAppsFast_eq (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF : Nat) (cty : Expr md) :
    ∀ recIdx : List Nat,
      mapStructIhAppsFast recC rlvls pw nP n nF cty recIdx =
        recIdx.map (fun i => structIhApp recC rlvls pw nP n nF i
          (structFieldTeleOf cty nP nF i) (structFieldIdxOf cty nP nF i))
  | [] => rfl
  | i :: rest => by
    simp only [mapStructIhAppsFast, List.map_cons, structIhAppFast_eq,
      structFieldTeleOfFO_eq, structFieldIdxOfFO_eq,
      mapStructIhAppsFast_eq recC rlvls pw nP n nF cty rest]

private theorem structRuleBodyRFast_eq (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF j : Nat) (recIdx : List Nat) (cty : Expr md) :
    structRuleBodyRFast recC rlvls pw nP n nF j recIdx cty =
      structRuleBodyR recC rlvls pw nP n nF j recIdx
        (structFieldTeleOf cty nP nF) (structFieldIdxOf cty nP nF) := by
  simp only [structRuleBodyRFast, structRuleBodyR, mkBVarDesc_eq, mapStructIhAppsFast_eq]

private theorem structIhPisFast_eq (nF o : Nat) (pw : PropWhen) (cty : Expr md) (nP : Nat) :
    ∀ (is : List Nat) (l : Nat) (body : Expr md),
      structIhPisFast nF o pw cty nP is l body =
        structIhPis nF o pw (structFieldTeleOf cty nP nF) (structFieldIdxOf cty nP nF) is l body
  | [], _, _ => rfl
  | i :: is, l, body => by
    simp only [structIhPisFast, structIhPis, structTeleAtFast_eq, mapStructIdxAt_eq,
      structFieldTeleOfFO_eq, structFieldIdxOfFO_eq,
      mkBVarDesc_eq, structTeleVars, structIhPisFast_eq nF o pw cty nP is (l + 1) body]

private theorem structMinorTyRFast_eq (C : Key md) (lps : List LevelParam) (nP nF o : Nat)
    (pw : PropWhen) (cty : Expr md) (recIdx : List Nat) :
    structMinorTyRFast C lps nP nF o pw cty recIdx =
      structMinorTyR C lps nP nF o pw cty recIdx := by
  unfold structMinorTyRFast structMinorTyR
  rw [stripPisFO_eq]
  cases cty.stripPis nP with
  | none => rfl
  | some q =>
    simp only [Option.bind, stripPisFO_eq]
    cases q.2.stripPis nF with
    | none => rfl
    | some r =>
      simp only [Option.bind, replacePisPwFO_eq, liftLooseBVarsFO_eq, structIhPisFast_eq,
        mapLiftLooseBVars_eq, Expr.getAppArgsFast_eq, structCtorSpineAtFO_eq]

private theorem structMinorsPisRFast_eq (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    ∀ (cs : List (Key md × Nat × Expr md × List Nat)) (o : Nat) (body : Expr md),
      structMinorsPisRFast lps nP pw cs o body = structMinorsPisR lps nP pw cs o body
  | [], _, _ => rfl
  | (C, nF, cty, recIdx) :: cs, o, body => by
    simp only [structMinorsPisRFast, structMinorsPisR, structMinorTyRFast_eq]
    cases structMinorTyR C lps nP nF o pw cty recIdx with
    | none => rfl
    | some mty =>
      simp only [Option.bind, structMinorsPisRFast_eq lps nP pw cs (o + 1) body]
      cases structMinorsPisR lps nP pw cs (o + 1) body <;> rfl

private theorem structMinorsLamsRFast_eq (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    ∀ (cs : List (Key md × Nat × Expr md × List Nat)) (o : Nat) (body : Expr md),
      structMinorsLamsRFast lps nP pw cs o body = structMinorsLamsR lps nP pw cs o body
  | [], _, _ => rfl
  | (C, nF, cty, recIdx) :: cs, o, body => by
    simp only [structMinorsLamsRFast, structMinorsLamsR, structMinorTyRFast_eq]
    cases structMinorTyR C lps nP nF o pw cty recIdx with
    | none => rfl
    | some mty =>
      simp only [Option.bind, structMinorsLamsRFast_eq lps nP pw cs (o + 1) body]
      cases structMinorsLamsR lps nP pw cs (o + 1) body <;> rfl

private theorem structRecTyRFast_eq (T : Key md) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat)) :
    structRecTyRFast T lps elim large nP nIdx tty ctors =
      structRecTyR T lps elim large nP nIdx tty ctors := by
  unfold structRecTyRFast structRecTyR
  dsimp only
  rw [stripPisFO_eq]
  cases tty.stripPis nP with
  | none => rfl
  | some q =>
    simp only [Option.bind, structMotiveTyIFO_eq]
    cases structMotiveTyI T lps nP nIdx (structElimLevel elim large) q.2 with
    | none => rfl
    | some motiveTy =>
      simp only [Option.bind, replacePisPwFO_eq, liftLooseBVarsFO_eq, structFamIFO_eq,
        structPsAtFO_eq]
      cases Expr.replacePisPw (Level.zeronessOf (structElimLevel elim large)) nIdx
          (q.2.liftLooseBVars (ctors.length + 1) 0)
          (.forallE (structFamI T lps nP nIdx (ctors.length + 1) 0)
            (Expr.mkAppN (.bvar (nIdx + ctors.length + 1)) (structPsAt 1 nIdx ++ [.bvar 0]))
            { pw := Level.zeronessOf (structElimLevel elim large) }) with
      | none => rfl
      | some major =>
        simp only [Option.bind, structMinorsPisRFast_eq]
        cases structMinorsPisR lps nP (Level.zeronessOf (structElimLevel elim large)) ctors 1 major <;> rfl

private theorem structRecRhsRFast_eq (T : Key md) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (j : Nat) :
    structRecRhsRFast T lps elim large nP nIdx tty ctors recC rlvls j =
      structRecRhsR T lps elim large nP nIdx tty ctors recC rlvls j := by
  unfold structRecRhsRFast structRecRhsR
  dsimp only
  cases ctors[j]? with
  | none => rfl
  | some c =>
    rcases c with ⟨_, nF, cty, recIdx⟩
    dsimp only
    rw [stripPisFO_eq]
    cases tty.stripPis nP with
    | none => rfl
    | some tq =>
      simp only [Option.bind, structMotiveTyIFO_eq]
      cases structMotiveTyI T lps nP nIdx (structElimLevel elim large) tq.2 with
      | none => rfl
      | some motiveTy =>
        simp only [Option.bind, stripPisFO_eq]
        cases cty.stripPis nP with
        | none => rfl
        | some q =>
          simp only [Option.bind, pisToLamsPwFO_eq, liftLooseBVarsFO_eq, structRuleBodyRFast_eq]
          cases Expr.pisToLamsPw (Level.zeronessOf (structElimLevel elim large)) nF
              (q.2.liftLooseBVars (ctors.length + 1) 0)
              (structRuleBodyR recC rlvls (Level.zeronessOf (structElimLevel elim large))
                nP ctors.length nF j recIdx (structFieldTeleOf cty nP nF)
                (structFieldIdxOf cty nP nF)) with
          | none => rfl
          | some inner =>
            simp only [Option.bind, structMinorsLamsRFast_eq]
            cases structMinorsLamsR lps nP (Level.zeronessOf (structElimLevel elim large))
                ctors 1 inner <;> rfl

private theorem binderDomsResetEqAt_eq (rbs tbs : List (Expr md × BinderMeta)) (rOff : Nat) :
    ∀ k : Nat,
      binderDomsResetEqAt rbs tbs rOff k =
        (List.range k).all (fun i =>
          match rbs[rOff + i]?, tbs[i]? with
          | some b, some t => Expr.resetMeta b.1 == Expr.resetMeta t.1
          | _, _ => false)
  | 0 => rfl
  | k + 1 => by
    simp only [binderDomsResetEqAt, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, binderDomsResetEqAt_eq rbs tbs rOff k, exprEqFO_eq]
    cases rbs[rOff + k]? with
    | none => rfl
    | some b => cases tbs[k]? <;> rfl

private theorem nativeRulePrefixOkFast_eq (recTy : Expr md) (nP n j nF : Nat) (rhs : Expr md) :
    nativeRulePrefixOkFast recTy nP n j nF rhs = nativeRulePrefixOk recTy nP n j nF rhs := by
  unfold nativeRulePrefixOkFast nativeRulePrefixOk
  simp only [stripLamsFO_eq, stripPisFO_eq, liftLooseBVarsFO_eq, binderDomsResetEqAt_eq,
    Nat.zero_add]
  cases rhs.stripLams (nP + 1 + n + nF) with
  | none => rfl
  | some rp =>
    rcases rp with ⟨rbs, _⟩
    dsimp only
    cases recTy.stripPis (nP + 1 + n) with
    | none => rfl
    | some tp =>
      rcases tp with ⟨tbs, _⟩
      dsimp only
      congr 1
      cases tbs[nP + 1 + j]? with
      | none => rfl
      | some mty =>
        dsimp only
        cases (mty.1.liftLooseBVars (n - j) 0).stripPis nF with
        | none => rfl
        | some fp =>
          rcases fp with ⟨_, _⟩
          dsimp only
          congr 1

private theorem nativeRulesOkAtFast_eq (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n : Nat) (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind))
    (rhss : List (Expr md)) (recTy : Expr md) :
    ∀ k : Nat,
      nativeRulesOkAtFast recC rlvls pw nP n cs kinds rhss recTy k =
        (List.range k).all (fun j =>
          match rhss[j]?, cs[j]?, kinds[j]? with
          | some rhs, some (cA, nF), some ks =>
            ks.length == nF &&
            (match rhs.stripLams (nP + 1 + n + nF) with
             | some (_, rbody) =>
               rbody == Expr.resetMeta (structRuleBodyR recC rlvls pw nP n nF j (recIdxOf ks)
                 (structFieldTeleOf cA.type nP nF) (structFieldIdxOf cA.type nP nF))
             | none => false) &&
            nativeRulePrefixOk recTy nP n j nF rhs
          | _, _, _ => false)
  | 0 => rfl
  | k + 1 => by
    simp only [nativeRulesOkAtFast, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, nativeRulesOkAtFast_eq recC rlvls pw nP n cs kinds rhss recTy k,
      natBeq_eq_beq, stripLamsFO_eq, exprEqFO_eq,
      recIdxOfFO_eq, structRuleBodyRFast_eq, nativeRulePrefixOkFast_eq]
    cases rhss[k]? with
    | none => rfl
    | some rhs =>
      dsimp only
      cases cs[k]? with
      | none => rfl
      | some cA =>
        rcases cA with ⟨cA, nF⟩
        dsimp only
        cases kinds[k]? with
        | none => rfl
        | some ks =>
          dsimp only
          cases rhs.stripLams (nP + 1 + n + nF) with
          | none => rfl
          | some p => rcases p with ⟨_, _⟩; rfl

private theorem nativeRulesOkFast_eq (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n : Nat) (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind))
    (rhss : List (Expr md)) (recTy : Expr md) :
    nativeRulesOkFast recC rlvls pw nP n cs kinds rhss recTy =
      nativeRulesOk recC rlvls pw nP n cs kinds rhss recTy := by
  simp only [nativeRulesOkFast, nativeRulesOk, natBeq_eq_beq, nativeRulesOkAtFast_eq]
  congr 1

private theorem allNestedPinsOkIdx_eq {trieSelf : FinalTrie md} {envSelf : Env md}
    (hag : EnvAgree trieSelf 0 envSelf) (rP : Nat) (lps : List LevelParam) :
    ∀ pins : List (Expr md),
      allNestedPinsOkIdx trieSelf rP lps pins =
        pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
          p.constsResolve envSelf && p.allLevelParamsDefined lps)
  | [] => rfl
  | p :: rest => by
    simp only [allNestedPinsOkIdx, List.all_cons, hasFvarFO_eq, looseBVarsBoundedFO_eq,
      constsResolveIdx_eq hag,
      exprAllLevelParamsDefinedFO_eq, allNestedPinsOkIdx_eq hag rP lps rest, Bool.and_assoc]

private theorem allLevelsParamsDefined_eq (lps : List LevelParam) :
    ∀ lvls : List Level,
      allLevelsParamsDefined lps lvls = lvls.all (Level.allParamsDefined lps)
  | [] => rfl
  | u :: rest => by
    simp only [allLevelsParamsDefined, levelAllParamsDefinedFO_eq, List.all_cons,
      allLevelsParamsDefined_eq lps rest]

private theorem nestedRuleShapeFast_eq {trie' trieSelf : FinalTrie md} {env' envSelf : Env md}
    (hag' : EnvAgree trie' 0 env') (hagS : EnvAgree trieSelf 0 envSelf)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat) :
    nestedRuleShapeFast trie' trieSelf cvName lps tyA mI rP cnP j =
      nestedRuleShape env' envSelf cvName lps tyA mI rP cnP j := by
  unfold nestedRuleShapeFast nestedRuleShape
  simp only [findCVIdx_eq hag', stripPisFO_eq, Expr.getAppArgsFast_eq, mapLowerBVars_eq,
    mapLiftLooseBVars_eq, mkBVarDesc_eq, allNestedPinsOkIdx_eq hagS, allLevelsParamsDefined_eq,
    natBeq_eq_beq, exprListEqFO_eq]
  have h1 : (((env'.findCV? (auxKey (auxKey cvName .model) (.iota j))).isSome &&
      decide (rP ≤ mI)) = true) ↔
      ((env'.findCV? (auxKey (auxKey cvName .model) (.iota j))).isSome = true ∧ rP ≤ mI) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hc1 : (env'.findCV? (auxKey (auxKey cvName .model) (.iota j))).isSome = true ∧ rP ≤ mI
  · rw [if_pos (h1.mpr hc1), if_pos hc1]
    cases tyA.stripPis mI with
    | none => rfl
    | some p =>
      rcases p with ⟨_, body⟩
      dsimp only
      cases body with
      | forallE dom _ _ =>
        dsimp only
        cases dom.getAppFn with
        | const _D lvls =>
          dsimp only
          have h2 :
              (((dom.getAppArgs.length == cnP + (mI - rP) &&
                dom.getAppArgs.take cnP ==
                  ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).map
                    (Expr.liftLooseBVars (mI - rP) 0) &&
                dom.getAppArgs.drop cnP ==
                  (List.range (mI - rP)).map (fun k => Expr.bvar (mI - rP - 1 - k)) &&
                ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                  (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
                    p.constsResolve envSelf && p.allLevelParamsDefined lps) &&
                lvls.all (Level.allParamsDefined lps)) = true) ↔
              (dom.getAppArgs.length = cnP + (mI - rP) ∧
                (dom.getAppArgs.take cnP ==
                  ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).map
                    (Expr.liftLooseBVars (mI - rP) 0)) = true ∧
                (dom.getAppArgs.drop cnP ==
                  (List.range (mI - rP)).map (fun k => Expr.bvar (mI - rP - 1 - k))) = true ∧
                ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                  (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
                    p.constsResolve envSelf && p.allLevelParamsDefined lps) = true ∧
                lvls.all (Level.allParamsDefined lps) = true)) := by
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]
          by_cases hc2 :
              dom.getAppArgs.length = cnP + (mI - rP) ∧
                (dom.getAppArgs.take cnP ==
                  ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).map
                    (Expr.liftLooseBVars (mI - rP) 0)) = true ∧
                (dom.getAppArgs.drop cnP ==
                  (List.range (mI - rP)).map (fun k => Expr.bvar (mI - rP - 1 - k))) = true ∧
                ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                  (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
                    p.constsResolve envSelf && p.allLevelParamsDefined lps) = true ∧
                lvls.all (Level.allParamsDefined lps) = true
          · rw [if_pos (h2.mpr hc2), if_pos hc2]
          · rw [if_neg (fun h => hc2 (h2.mp h)), if_neg hc2]
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
  · rw [if_neg (fun h => hc1 (h1.mp h)), if_neg hc1]

/-! ## Concrete `SilentM` stage equalities for `checkNativeFast` -/

section WithNatOps
variable (natOps : Bool)

private theorem checkConstantValFast_eq (env : Env md) (cv : ConstantVal md) :
    checkConstantValFast (mkTrieOfEnv env) cv natOps =
      checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env cv := by
  have hag := mkTrieOfEnv_agree env
  unfold checkConstantValFast checkConstantVal
  simp only [hag, keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq,
    exprAllLevelParamsDefinedFO_eq, constsResolveIdx_eq hag, fo_annotate natOps, fo_inferType natOps, fo_ensureSort natOps,
    ite_not_bool, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
    silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  by_cases h1 : (env.find? cv.name).isSome = true
  case pos => simp only [if_pos h1]
  simp only [if_neg h1]
  by_cases h2 : reservedBasisNames.contains cv.name = true
  case pos => simp only [if_pos h2]
  simp only [if_neg h2]
  by_cases h3 : cv.name.isProjFnShape = true
  case pos => simp only [if_pos h3]
  simp only [if_neg h3]
  by_cases h4 : LevelParam.nodup cv.levelParams = true
  case neg => simp only [if_neg h4]
  simp only [if_pos h4]
  by_cases h5 : cv.type.looseBVarsBounded 0 = true
  case neg => simp only [if_neg h5]
  simp only [if_pos h5]
  by_cases h6 : cv.type.hasFvar = true
  case pos => simp only [if_pos h6]
  simp only [if_neg h6]
  rcases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false 0 cv.type with u | type'
  · cases u; rfl
  dsimp only
  by_cases h7 : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => simp only [if_neg h7]
  simp only [if_pos h7]
  by_cases h8 : type'.constsResolve env = true
  case neg => simp only [if_neg h8]
  simp only [if_pos h8]
  rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 type' with u | stype
  · cases u; rfl
  dsimp only
  rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 stype with u | _
  · cases u; rfl
  rfl

private theorem checkStructDomsAtFast_eq (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ n : Nat,
      checkStructDomsAtFast (mkTrieOfEnv env) off fvs doms natOps n =
        checkStructDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAtFast checkStructDomsAt
    simp only [fo_isDefEq natOps, silentM_unwrapOr_eq]
    rw [silentM_bind_eq]
    cases fvs[j]? with
    | none => rfl
    | some a =>
      dsimp only
      rw [silentM_bind_eq]
      cases doms[j]? with
      | none => rfl
      | some b =>
        dsimp only
        rw [silentM_bind_eq]
        cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (off + j) a.fvarTypeD b with
        | error u => cases u; rfl
        | ok okb =>
          cases okb with
          | false => rfl
          | true => exact checkStructDomsAtFast_eq env off fvs doms j

private theorem checkStructProjTableFast_eq (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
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
      rw [if_neg (by simp [hb1]), if_pos h1]
      simp only [silentM_bind_ok, silentM_pure_eq, silentM_throw_eq]
      cases (List.range nF).all (fun j => (env.find? (projFnName T j)).isNone) with
      | false => rfl
      | true =>
        simp only [silentM_bind_ok, silentM_pure_eq, silentM_throw_eq]
        cases env.find? (projTableName T) <;> rfl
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
      rw [if_pos (by simp [hb1]), if_neg h1]; rfl

private theorem whnfTelescopeFast_eq (env : Env md) :
    ∀ (i n : Nat) (e : Expr md),
      whnfTelescopeFast (mkTrieOfEnv env) natOps i n e =
        whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env i n e
  | i, 0, e => by
    unfold whnfTelescopeFast whnfTelescope
    simp only [fo_whnf natOps]
    rw [silentM_bind_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) i e with
    | error u => cases u; rfl
    | ok e' => cases e' <;> rfl
  | i, n + 1, e => by
    unfold whnfTelescopeFast whnfTelescope
    simp only [fo_whnf natOps, instantiate1FO_eq, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq,
      silentM_bind_err, silentM_bind_ok, silentM_bind_eq, whnfTelescopeFast_eq env (i + 1) n]
    rcases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) i e with u | e'
    · cases u; rfl
    dsimp only
    cases e' with
    | forallE dom body _ =>
      dsimp only
      rcases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env (i + 1) n
          (body.instantiate1 (Expr.fvar i dom)) with u | r
      · cases u; rfl
      cases r; rfl
    | _ => rfl

private theorem checkSumTeleFast_eq (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    checkSumTeleFast (mkTrieOfEnv env) cv n cvTa₀ natOps =
      checkSumTele (fastOpsSilentNat natOps fastCheckFuel false) env cv n cvTa₀ := by
  unfold checkSumTeleFast checkSumTeleFallbackFast checkSumTele
  simp only [stripPisFO_eq, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq,
    silentM_pure_eq, silentM_bind_err, silentM_bind_ok, silentM_bind_eq, whnfTelescopeFast_eq natOps,
    checkConstantValFast_eq natOps]
  cases cvTa₀.type.stripPis n with
  | none =>
    dsimp only
    rcases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type with u | r
    · cases u; rfl
    rcases r with ⟨bs, s⟩
    dsimp only
    rcases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env
        { cv with type := closeTelescope bs 0 (.sort s) } with u | _
    · cases u; rfl
    rfl
  | some p =>
    rcases p with ⟨_, snd⟩
    cases snd with
    | sort _ => rfl
    | _ =>
      dsimp only
      rcases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type with u | r
      · cases u; rfl
      rcases r with ⟨bs, s⟩
      dsimp only
      rcases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env
          { cv with type := closeTelescope bs 0 (.sort s) } with u | _
      · cases u; rfl
      rfl

private theorem inductiveShapeWithSortFO_eq (p : InductiveShape md) (s : Level) :
    inductiveShapeWithSortFO p s = p.withSort s := by
  simp only [inductiveShapeWithSortFO, InductiveShape.withSort, levelIsZeroFO_eq]

private theorem checkSumIndFast_eq (env : Env md) (p : InductiveShape md) (isRec : Bool) :
    checkSumIndFast env p isRec natOps =
      checkSumInd (fastOpsSilentNat natOps fastCheckFuel false) env p (fun p₁ => nativeCapsAt p₁ isRec) := by
  unfold checkSumIndFast checkSumInd
  dsimp only
  rw [silentM_bind_eq, ← checkConstantValFast_eq natOps]
  cases checkConstantValFast (mkTrieOfEnv env) p.cvT natOps with
  | error u => cases u; rfl
  | ok cvTa₀ =>
    dsimp only
    rw [silentM_bind_eq, ← checkSumTeleFast_eq natOps]
    cases checkSumTeleFast (mkTrieOfEnv env) p.cvT (p.nP + p.nIdx) cvTa₀ natOps with
    | error u => cases u; rfl
    | ok q =>
      dsimp only
      rw [stripPisFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
      cases q.1.type.stripPis (p.nP + p.nIdx) with
      | none => rfl
      | some r =>
        dsimp only
        rw [exprEqFO_eq, inductiveShapeWithSortFO_eq, nativeCapsAtFO_eq]
        cases (r.2 == Expr.sort q.2) <;> rfl

private theorem checkStructFieldSortsIFast_eq (env : Env md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ n : Nat,
      checkStructFieldSortsIFast (mkTrieOfEnv env) isProp large s nP fvs idxArgs natOps n =
        checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env isProp large s nP fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsIFast checkStructFieldSortsI
    simp only [fo_inferType natOps, fo_ensureSort natOps, fo_leqLevel natOps, ↓unwrapOr_bind_silent,
      ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
      silentM_bind_err, silentM_bind_ok, silentM_bind_eq,
      checkStructFieldSortsIFast_eq env isProp large s nP fvs idxArgs j]
    rcases fvs[j]? with _ | fv
    · rfl
    dsimp only
    rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j) fv.fvarTypeD with u | ty
    · cases u; rfl
    dsimp only
    rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j) ty with err | u
    · cases err; rfl
    dsimp only
    cases isProp with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rcases Level.leqPure fastCheckFuel u s with _ | b
      · rfl
      dsimp only [liftOptSilent]
      cases b with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env false large s
            nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases large with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true false s
            nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
      | true =>
        simp only [↓reduceIte, levelIsZeroFO_eq, exprListContainsFO_eq]
        cases (u.isZero || idxArgs.contains fv) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true true s
              nP fvs idxArgs j with err | _
          · cases err; rfl
          rfl

private theorem normPosDomFast_eq (env : Env md) (T : Key md) :
    ∀ (d n : Nat) (e : Expr md),
      normPosDomFast (mkTrieOfEnv env) T natOps d n e =
        normPosDom (fastOpsSilentNat natOps fastCheckFuel false) env T d n e
  | _, 0, _ => rfl
  | d, n + 1, e => by
    unfold normPosDomFast normPosDom
    simp only [exprMentionsConstFO_eq, instantiate1FO_eq, abstract1FO_eq, fo_whnf natOps,
      ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_err, silentM_bind_ok, silentM_bind_eq,
      normPosDomFast_eq env T (d + 1) n]
    cases e.mentionsConst T with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e with u | w
      · cases u; rfl
      dsimp only
      cases w.mentionsConst T with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases w with
        | forallE dom body _ =>
          dsimp only
          cases dom.mentionsConst T with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases normPosDom (fastOpsSilentNat natOps fastCheckFuel false) env T (d + 1) n
                (body.instantiate1 (Expr.fvar d dom)) with u | _
            · cases u; rfl
            rfl
        | _ => rfl

private theorem normFieldDomsFast_eq (env : Env md) (T : Key md) :
    ∀ (i n : Nat) (e : Expr md),
      normFieldDomsFast (mkTrieOfEnv env) T natOps i n e =
        normFieldDoms (fastOpsSilentNat natOps fastCheckFuel false) env T i n e
  | _, 0, _ => rfl
  | i, n + 1, .forallE dom body bm => by
    unfold normFieldDomsFast normFieldDoms
    dsimp only
    rw [silentM_bind_eq, ← normPosDomFast_eq natOps]
    cases normPosDomFast (mkTrieOfEnv env) T natOps i 1024 dom with
    | error u => cases u; rfl
    | ok dom' =>
      dsimp only
      rw [instantiate1FO_eq, silentM_bind_eq,
        ← normFieldDomsFast_eq env T (i + 1) n (body.instantiate1 (.fvar i dom))]
      cases normFieldDomsFast (mkTrieOfEnv env) T natOps (i + 1) n (body.instantiate1 (.fvar i dom)) with
      | error u => cases u; rfl
      | ok _ => rfl
  | _, _ + 1, .bvar _ | _, _ + 1, .fvar _ _ | _, _ + 1, .sort _ | _, _ + 1, .const _ _
  | _, _ + 1, .app _ _ | _, _ + 1, .lam _ _ _ | _, _ + 1, .letE _ _ _ _ | _, _ + 1, .lit _
  | _, _ + 1, .proj _ _ _ => rfl

private theorem normCtorValFast_eq (env : Env md) (T : Key md) (nP nF : Nat)
    (cvC cvCa : ConstantVal md) :
    normCtorValFast (mkTrieOfEnv env) T nP nF cvC cvCa natOps =
      normCtorVal (fastOpsSilentNat natOps fastCheckFuel false) env T nP nF cvC cvCa := by
  unfold normCtorValFast normCtorVal
  simp only [stripPisFO_eq, openPisAtFvarsFO_eq, exprEqFO_eq, silentM_unwrapOr_eq]
  rw [silentM_bind_eq]
  cases cvCa.type.stripPis nP with
  | none => rfl
  | some p1 =>
    dsimp only
    rw [silentM_bind_eq]
    cases openPisAtFvars nP cvCa.type 0 with
    | none => rfl
    | some p2 =>
      dsimp only
      rw [silentM_bind_eq, zipParamBinders_eq, ← normFieldDomsFast_eq natOps]
      cases normFieldDomsFast (mkTrieOfEnv env) T natOps nP nF p2.2 with
      | error u => cases u; rfl
      | ok p3 =>
        dsimp only
        rw [checkConstantValFast_eq natOps]
        cases (closeTelescope (List.zipWith (fun (x : Expr md) (b : Expr md × BinderMeta) =>
            (x.fvarTypeD, b.2)) p2.1 p1.1 ++ p3.1) 0 p3.2 == cvCa.type) <;> rfl

private theorem checkSumCtorFast_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    checkSumCtorFast trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvC nF cvTa natOps =
      checkSumCtor (fastOpsSilentNat natOps fastCheckFuel false) env₀ env T lps nP nIdx resSort isProp large
        cvC nF cvTa := by
  unfold checkSumCtorFast checkSumCtor
  rw [silentM_bind_eq, ← checkConstantValFast_eq natOps]
  cases checkConstantValFast (mkTrieOfEnv env) cvC natOps with
  | error u => cases u; rfl
  | ok cvCa₀ =>
    dsimp only
    rw [silentM_bind_eq, ← normCtorValFast_eq natOps]
    cases normCtorValFast (mkTrieOfEnv env) T nP nF cvC cvCa₀ natOps with
    | error u => cases u; rfl
    | ok cvCa =>
      dsimp only
      rw [stripPisFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
      cases cvCa.type.stripPis (nP + nF) with
      | none => rfl
      | some p =>
        dsimp only
        rw [structCtorResidOkFO_eq]
        cases structCtorResidOk T lps nP nF nIdx p.2 with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
          rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
          cases openPisAtFvars nP cvCa.type 0 with
          | none => rfl
          | some cq =>
            dsimp only
            rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
            cases openPisAtFvars nP cvTa.type 0 with
            | none => rfl
            | some tq =>
              dsimp only
              rw [silentM_bind_eq, mapFvarTypeD_eq, ← checkStructDomsAtFast_eq natOps]
              cases checkStructDomsAtFast (mkTrieOfEnv env) 0 cq.1 (tq.1.map Expr.fvarTypeD) natOps nP with
              | error u => cases u; rfl
              | ok _ =>
                dsimp only
                rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
                cases openPisAtFvars nF cq.2 nP with
                | none => rfl
                | some xq =>
                  dsimp only
                  rw [Expr.getAppArgsFast_eq, exprEqFO_eq, exprListEqFO_eq, natBeq_eq_beq,
                    levelParamsToLevels_eq, allFvarTypeDResolveIdx_eq hag₀, allExprResolveIdx_eq hag₀]
                  cases (xq.2.getAppFn == Expr.const T (lps.map Level.param) &&
                      xq.2.getAppArgs.take nP == cq.1 && xq.2.getAppArgs.length == nP + nIdx) with
                  | false => rfl
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
                    cases xq.1.all (fun x => x.fvarTypeD.constsResolve env₀) with
                    | false => rfl
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
                      cases (xq.2.getAppArgs.drop nP).all (fun e => e.constsResolve env₀) with
                      | false => rfl
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
                        rw [silentM_bind_eq, ← checkStructFieldSortsIFast_eq natOps]
                        cases checkStructFieldSortsIFast (mkTrieOfEnv env) isProp large resSort
                            nP xq.1 (xq.2.getAppArgs.drop nP) natOps nF with
                        | error u => cases u; rfl
                        | ok _ => rfl

private theorem checkSumCtorsFast_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      checkSumCtorsFast trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvTa natOps cs =
        checkSumCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env T lps nP nIdx resSort isProp
          large cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkSumCtorsFast checkSumCtors
    rw [silentM_bind_eq, ← checkSumCtorFast_eq natOps hag₀]
    cases checkSumCtorFast trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large c.1 c.2 cvTa natOps with
    | error u => cases u; rfl
    | ok p =>
      dsimp only
      rw [silentM_bind_eq, ← checkSumCtorsFast_eq hag₀ env T lps nP nIdx resSort isProp large cvTa cs]
      cases checkSumCtorsFast trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvTa natOps cs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkNativeRulesFast_eq {trieR : FinalTrie md} {envR : Env md}
    (hagR : EnvAgree trieR 0 envR) (rlps : List LevelParam) (T : Key md)
    (lps : List LevelParam) (elim : LevelParam) (large : Bool) (nP nIdx : Nat)
    (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) :
    ∀ (k j : Nat),
      checkNativeRulesFast trieR rlps T lps elim large nP nIdx tty ctors recC rlvls k j =
        (checkNativeRules envR rlps T lps elim large nP nIdx tty ctors recC rlvls k j :
          SilentM md (List (Expr md)))
  | 0, _ => rfl
  | k + 1, j => by
    unfold checkNativeRulesFast checkNativeRules
    rw [structRecRhsRFast_eq, silentM_unwrapOr_eq, silentM_bind_eq]
    cases structRecRhsR T lps elim large nP nIdx tty ctors recC rlvls j with
    | none => rfl
    | some rhs =>
      dsimp only
      rw [exprAllLevelParamsDefinedFO_eq, constsResolveIdx_eq hagR, looseBVarsBoundedFO_eq,
        hasFvarFO_eq]
      cases (rhs.allLevelParamsDefined rlps && rhs.constsResolve envR &&
          rhs.looseBVarsBounded 0 && !rhs.hasFvar) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
        rw [silentM_bind_eq,
          ← checkNativeRulesFast_eq hagR rlps T lps elim large nP nIdx tty ctors recC rlvls k (j + 1)]
        cases checkNativeRulesFast trieR rlps T lps elim large nP nIdx tty ctors recC rlvls k (j + 1) with
        | error u => cases u; rfl
        | ok _ => rfl

private theorem checkNativeRulesFast_overlay_eq (env : Env md) (ci : ConstantInfo md)
    (rlps : List LevelParam) (T : Key md)
    (lps : List LevelParam) (elim : LevelParam) (large : Bool) (nP nIdx : Nat)
    (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (k j : Nat) :
    checkNativeRulesFast ((mkTrieOfEnv env).overlay ci) rlps T lps elim large nP nIdx tty ctors
        recC rlvls k j =
      (checkNativeRules ⟨ci :: env.consts⟩ rlps T lps elim large nP nIdx tty ctors recC rlvls k j :
        SilentM md (List (Expr md))) :=
  checkNativeRulesFast_eq ((mkTrieOfEnv_agree env).overlay (mkTrieOfEnv_wf env) ci)
    rlps T lps elim large nP nIdx tty ctors recC rlvls k j

private theorem checkNativeRecFast_eq (env : Env md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat)) :
    checkNativeRecFast env p cvTa ctorsA natOps =
      checkNativeRec (fastOpsSilentNat natOps fastCheckFuel false) env p cvTa ctorsA := by
  unfold checkNativeRecFast checkNativeRec
  simp only [nativeRecLpsOkFO_eq, exprAllLevelParamsDefinedFO_eq, looseBVarsBoundedFO_eq,
    hasFvarFO_eq, checkConstantValFast_eq natOps,
    nativeCtors4FO_eq, structRecTyRFast_eq,
    constsResolveIdx_eq (mkTrieOfEnv_agree env), levelParamsToLevels_eq,
    checkNativeRulesFast_overlay_eq, fo_inferType natOps, fo_ensureSort natOps, fo_isDefEq natOps,
    ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq,
    silentM_pure_eq, silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  by_cases h1 : nativeRecLpsOk p.toInductiveShape = true
  case neg => simp only [if_neg h1]
  simp only [if_pos h1]
  by_cases h2 : p.recPinned = true
  case neg => simp only [if_neg h2]
  simp only [if_pos h2]
  rcases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env p.cvR with u | cvRi
  · cases u; rfl
  dsimp only
  rcases structRecTyR p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type
      (nativeCtors4 ctorsA p.kinds) with _ | recTy
  · rfl
  dsimp only
  by_cases h3 : (recTy.allLevelParamsDefined p.cvR.levelParams && recTy.constsResolve env &&
      recTy.looseBVarsBounded 0 && !recTy.hasFvar) = true
  case neg => simp only [if_neg h3]
  simp only [if_pos h3]
  rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 recTy with u | sty
  · cases u; rfl
  dsimp only
  rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 sty with u | _
  · cases u; rfl
  dsimp only
  rcases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 cvRi.type recTy with u | b
  · cases u; rfl
  dsimp only
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rcases (checkNativeRules
        ⟨.recInfo ⟨p.cvR.name, p.cvR.levelParams, recTy⟩
          p.majorIdx p.rulePrefix [] :: env.consts⟩
        p.cvR.levelParams p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx
        cvTa.type (nativeCtors4 ctorsA p.kinds) p.cvR.name
        (p.cvR.levelParams.map Level.param)
        (nativeCtors4 ctorsA p.kinds).length 0 : SilentM md (List (Expr md))) with u | _
    · cases u; rfl
    rfl

private theorem checkNativeTableFast_eq (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (env : Env md) :
    checkNativeTableFast p ctorsA sortss env =
      (checkNativeTable p ctorsA sortss env : SilentM md (Env md)) := by
  unfold checkNativeTableFast checkNativeTable
  cases ctorsA with
  | nil => rfl
  | cons cA restC =>
    cases restC with
    | cons _ _ => rfl
    | nil =>
      cases sortss with
      | nil => rfl
      | cons sorts restS =>
        cases restS with
        | cons _ _ => rfl
        | nil =>
          simp only [natBeq_eq_beq, structProjGuardsFO_eq, checkStructProjTableFast_eq]
          rfl

private theorem classifyFixKindsFast_eq (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) :
    classifyFixKindsFast T lps nP nIdx ctorsA =
      (classifyFixKinds T lps nP nIdx ctorsA : SilentM md (List (List RecFieldKind))) := by
  unfold classifyFixKindsFast classifyFixKinds
  rw [mapRecCtorKinds_eq, silentM_unwrapOr_eq, silentM_bind_eq]
  cases ctorsA.mapM (recCtorKinds T lps nP nIdx) with
  | none => rfl
  | some kinds =>
    dsimp only
    rw [kindsAnyNeg_eq, kindsAnyUnsup_eq]
    cases kinds.any (fun ks => ks.any (· == .negative)) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
      cases kinds.any (fun ks => ks.any (· == .unsupported)) <;> rfl

private theorem checkNativePassFast_eq (env : Env md) (p₀ : NativeParts md) (isRec : Bool) :
    checkNativePassFast env p₀ isRec natOps =
      checkNativePass (fastOpsSilentNat natOps fastCheckFuel false) env p₀ isRec := by
  unfold checkNativePassFast checkNativePass
  rw [silentM_bind_eq, ← checkSumIndFast_eq natOps]
  cases checkSumIndFast env p₀.toInductiveShape isRec natOps with
  | error u => cases u; rfl
  | ok r1 =>
    rcases r1 with ⟨env₁, cvTa, p₁⟩
    dsimp only
    rw [silentM_bind_eq, ← checkSumCtorsFast_eq natOps (mkTrieOfEnv_agree env₁)]
    cases checkSumCtorsFast (mkTrieOfEnv env₁) (mkTrieOfEnv env₁)
        (p₀.complete p₁).cvT.name (p₀.complete p₁).cvT.levelParams (p₀.complete p₁).nP
        (p₀.complete p₁).nIdx (p₀.complete p₁).resSort (p₀.complete p₁).isProp
        (p₀.complete p₁).large cvTa natOps (p₀.complete p₁).ctors with
    | error u => cases u; rfl
    | ok r2 =>
      rcases r2 with ⟨ctorsA, sortss⟩
      dsimp only
      rw [silentM_bind_eq, ← classifyFixKindsFast_eq]
      cases classifyFixKindsFast (p₀.complete p₁).cvT.name (p₀.complete p₁).cvT.levelParams
          (p₀.complete p₁).nP (p₀.complete p₁).nIdx ctorsA with
      | error u => cases u; rfl
      | ok _ => simp only [indCapsEqFO_eq, nativeCapsFO_eq, nativeCapsAtFO_eq]; rfl

private theorem checkNativeTailFast_eq (env : Env md) (q : NativePass md (Env md)) :
    checkNativeTailFast env q natOps =
      checkNativeTail (fastOpsSilentNat natOps fastCheckFuel false) env q := by
  unfold checkNativeTailFast checkNativeTail
  dsimp only
  cases (q.p.large && !q.p.resSort.isNeverZero && decide (2 ≤ q.p.ctors.length)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
    rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
    cases openPisAtFvars (q.p.nP + q.p.nIdx) q.cvTa.type 0 with
    | none => rfl
    | some tq =>
      dsimp only
      rw [silentM_bind_eq, ← checkStructFieldSortsIFast_eq natOps]
      cases checkStructFieldSortsIFast (mkTrieOfEnv q.env₁) true false q.p.resSort q.p.nP
          (tq.1.drop q.p.nP) [] natOps q.p.nIdx with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [nativeFieldsOkIdx_eq (mkTrieOfEnv_agree env)]
        cases nativeFieldsOk env q.p.cvT.name q.p.cvT.levelParams q.p.nP q.p.nIdx q.ctorsA q.p.kinds with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
          rw [levelParamsToLevels_eq, nativeRulesOkFast_eq]
          cases nativeRulesOk q.p.cvR.name (q.p.cvR.levelParams.map Level.param) .never
              q.p.nP q.p.ctors.length q.ctorsA q.p.kinds q.p.rhss q.p.cvR.type with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
            rw [silentM_bind_eq, ← checkNativeRecFast_eq natOps]
            cases checkNativeRecFast (consSumCtors q.p.nP q.ctorsA q.env₁) q.p q.cvTa q.ctorsA natOps with
            | error u => cases u; rfl
            | ok rrec =>
              rcases rrec with ⟨cvRa, rhss⟩
              dsimp only
              rw [allRecRulePlain_eq]
              cases q.ctorsA.all (fun c => Expr.recRulePlain cvRa.type q.p.majorIdx q.p.rulePrefix
                  q.p.nP c.1.levelParams) with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
                rw [sumRulesIdx_eq (mkTrieOfEnv_agree _), checkNativeTableFast_eq]

/-- **Exact equivalence for `checkNativeFast`**: identical result to
`checkNative (fastOpsSilentNat natOps fastCheckFuel false) env p₀` on every input. -/
theorem checkNativeFast_eq_nat (env : Env md) (p₀ : NativeParts md) :
    checkNativeFast env p₀ natOps = checkNative (fastOpsSilentNat natOps fastCheckFuel false) env p₀ := by
  unfold checkNativeFast checkNative
  rw [mapCtorNames_eq, keysNodupFO_eq]
  by_cases hnd : (p₀.ctors.map (·.1.name)).Nodup
  · simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      silentM_bind_ok, silentM_pure_eq]
    rw [silentM_bind_eq, nativeRawRecFO_eq, ← checkNativePassFast_eq natOps]
    cases checkNativePassFast env p₀ (nativeRawRec p₀) natOps with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨q, settled⟩
      dsimp only
      cases settled with
      | true => exact checkNativeTailFast_eq natOps env q
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [silentM_bind_eq, nativeIsRecFO_eq, ← checkNativePassFast_eq natOps]
        cases checkNativePassFast env p₀ (nativeIsRec q.p.kinds) natOps with
        | error u => cases u; rfl
        | ok r' =>
          rcases r' with ⟨q', settled'⟩
          cases settled' with
          | false => rfl
          | true => exact checkNativeTailFast_eq natOps env q'
  · simp only [hnd, decide_false, Bool.not_false, ↓reduceIte]
    rfl

/-! ## Concrete `SilentM` stage equalities for `checkModeledFO` -/

private theorem checkDefEqListFast_eq (env : Env md) (depth : Nat) :
    ∀ (as bs : List (Expr md)),
      checkDefEqListFast (mkTrieOfEnv env) depth as bs natOps =
        checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) env depth as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold checkDefEqListFast checkDefEqList
    simp only [fo_isDefEq natOps]
    rw [silentM_bind_eq]
    cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) depth a b with
    | error u => cases u; rfl
    | ok okb =>
      cases okb with
      | false => rfl
      | true => exact checkDefEqListFast_eq env depth as bs

private theorem checkAnnotListFast_eq (env : Env md) (depth : Nat) :
    ∀ as : List (Expr md),
      checkAnnotListFast (mkTrieOfEnv env) depth natOps as =
        checkAnnotList (fastOpsSilentNat natOps fastCheckFuel false) env depth as
  | [] => rfl
  | a :: as => by
    unfold checkAnnotListFast checkAnnotList
    simp only [fo_annotate natOps]
    rw [silentM_bind_eq]
    cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false depth a with
    | error u => cases u; rfl
    | ok aA =>
      dsimp only
      rw [exprEqFO_eq]
      cases (aA == a) with
      | false => rfl
      | true => exact checkAnnotListFast_eq env depth as

private theorem checkTypedListFast_eq (env : Env md) (depth : Nat) :
    ∀ (as ts : List (Expr md)),
      checkTypedListFast (mkTrieOfEnv env) depth as ts natOps =
        checkTypedList (fastOpsSilentNat natOps fastCheckFuel false) env depth as ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, t :: ts => by
    unfold checkTypedListFast checkTypedList
    simp only [fo_inferType natOps, fo_isDefEq natOps]
    rw [silentM_bind_eq]
    cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) depth a with
    | error u => cases u; rfl
    | ok ty =>
      dsimp only
      rw [silentM_bind_eq]
      cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) depth ty t with
      | error u => cases u; rfl
      | ok okb =>
        cases okb with
        | false => rfl
        | true => exact checkTypedListFast_eq env depth as ts

private theorem checkIotaSidesTyFast_eq (envSelf : Env md) (depth : Nat)
    (alphaS lhsS rhsS : Expr md) (ℓA : Level) (cvName : Key md) :
    checkIotaSidesTyFast (mkTrieOfEnv envSelf) depth alphaS lhsS rhsS ℓA cvName natOps =
      checkIotaSidesTy .verified (fastOpsSilentNat natOps fastCheckFuel false) envSelf depth
        alphaS lhsS rhsS ℓA cvName := by
  unfold checkIotaSidesTyFast checkIotaSidesTy
  simp only [fo_inferType natOps, fo_isDefEq natOps, CheckMode.ttChecks]
  rw [silentM_bind_eq]
  cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) depth lhsS with
  | error u => cases u; rfl
  | ok tl =>
    dsimp only
    rw [silentM_bind_eq]
    cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) depth tl alphaS with
    | error u => cases u; rfl
    | ok ok1 =>
      cases ok1 with
      | false => rfl
      | true =>
        simp only [silentM_bind_ok, silentM_pure_eq]
        rw [silentM_bind_eq]
        cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) depth rhsS with
        | error u => cases u; rfl
        | ok tr =>
          dsimp only
          rw [silentM_bind_eq]
          cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) depth tr alphaS with
          | error u => cases u; rfl
          | ok ok2 => cases ok2 <;> rfl

private theorem checkIotaThmFast_eq (env' envSelf : Env md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) :
    checkIotaThmFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
        mI rP j r cvj cnP cnF rhsA natOps =
      checkIotaThm .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
        (fun n => if blockNames.contains n then auxKey n .model else n)
        cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  unfold checkIotaThmFast checkIotaThm
  simp only [findCVIdx_eq (mkTrieOfEnv_agree env'), Expr.getAppArgsFast_eq,
    natListEqFO_eq, openPisAtFvarsFO_eq, isEqHeadFO_eq, natBeq_eq_true,
    exprEqFO_eq, exprListEqFO_eq, ctorTeleOkFO_eq, instPisAtFO_eq, instLamsAtFO_eq,
    eqHeadLevelFO_eq, keyListContainsFO_eq,
    levelParamsToLevels_eq, renameKeyBlock, renameConstsBlock_eq, mapFvarTypeD_eq,
    checkDefEqListFast_eq natOps, checkIotaSidesTyFast_eq natOps, fo_isDefEq natOps, ↓unwrapOr_bind_silent,
    ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
    silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  rcases env'.findCV? (auxKey (auxKey cvName .model) (.iota j)) with _ | cvt
  · rfl
  dsimp only
  by_cases h1 : cvt.levelParams = lps
  case neg =>
    have h1b : ¬((cvt.levelParams == lps) = true) := fun hb => h1 (beq_iff_eq.mp hb)
    simp only [if_neg h1, if_neg h1b]
  have h1b : (cvt.levelParams == lps) = true := beq_iff_eq.mpr h1
  simp only [if_pos h1, if_pos h1b]
  rcases openPisAtFvars (rP + cnF) cvt.type 0 with _ | p0
  · rfl
  dsimp only
  by_cases h2 : isEqHead p0.2.getAppFn = true
  case neg => simp only [if_neg h2]
  simp only [if_pos h2]
  by_cases h3 : p0.2.getAppArgs.length = 3
  case neg => simp only [if_neg h3]
  simp only [if_pos h3]
  by_cases h4 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn ==
      Expr.const (if blockNames.contains cvName then auxKey cvName .model else cvName)
        (lps.map Level.param)) = true
  case neg => simp only [if_neg h4]
  simp only [if_pos h4]
  by_cases h5 : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length = mI + 1
  case neg => simp only [if_neg h5]
  simp only [if_pos h5]
  by_cases h6 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP) = true
  case neg => simp only [if_neg h6]
  simp only [if_pos h6]
  by_cases h7 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
      Expr.mkAppN (.const (if blockNames.contains r.ctor then auxKey r.ctor .model else r.ctor)
        (cvj.levelParams.map Level.param)) (p0.1.take cnP ++ p0.1.drop rP)) = true
  case neg => simp only [if_neg h7]
  simp only [if_pos h7]
  by_cases h8 : cvj.type.ctorTeleOk (cnP + cnF) = true
  case neg => simp only [if_neg h8]
  simp only [if_pos h8]
  rcases Expr.instPisAt (p0.1.take cnP ++ p0.1.drop rP)
      (cvj.type.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)) with _ | p1
  · rfl
  dsimp only
  by_cases h9 : p1.2.getAppArgs.length = cnP + (mI - rP)
  case neg => simp only [if_neg h9]
  simp only [if_pos h9]
  rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
      (((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.drop rP).take (mI - rP))
      (p1.2.getAppArgs.drop cnP) with u | _
  · cases u; rfl
  dsimp only
  rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
      ((p0.1.drop rP).map Expr.fvarTypeD) (p1.1.drop cnP) with u | _
  · cases u; rfl
  dsimp only
  rcases Expr.instPisAt (p0.1.take rP)
      (tyA.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)) with _ | p2
  · rfl
  dsimp only
  rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
      ((p0.1.take rP).map Expr.fvarTypeD) p2.1 with u | _
  · cases u; rfl
  dsimp only
  rcases openPisAtFvars rP tyA 0 with _ | p3
  · rfl
  dsimp only
  rcases Expr.instPisAt (p3.1.take cnP) cvj.type with _ | p4
  · rfl
  dsimp only
  rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
      ((p3.1.take cnP).map Expr.fvarTypeD) p4.1 with u | _
  · cases u; rfl
  dsimp only
  rcases openPisAtFvars cnF p4.2 rP with _ | p5
  · rfl
  dsimp only
  rcases Expr.instLamsAt (p3.1 ++ p5.1) rhsA with _ | p6
  · rfl
  dsimp only
  rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
      ((p3.1 ++ p5.1).map Expr.fvarTypeD) p6.1 with u | _
  · cases u; rfl
  dsimp only
  rcases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) (rP + cnF)
      (p0.2.getAppArgs.getD 2 (.bvar 0))
      ((rhsA.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)).mkAppN
        p0.1) with u | _
  · cases u; rfl
  rfl

private theorem checkIotaThmNFast_eq (env' envSelf : Env md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) :
    checkIotaThmNFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
        mI rP j r cvj cnP cnF rhsA natOps =
      checkIotaThmN .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
        (fun n => if blockNames.contains n then auxKey n .model else n)
        cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  unfold checkIotaThmNFast checkIotaThmN
  simp only [nestedRuleShapeFast_eq (mkTrieOfEnv_agree env') (mkTrieOfEnv_agree envSelf),
    findCVIdx_eq (mkTrieOfEnv_agree env'), Expr.getAppArgsFast_eq,
    natListEqFO_eq, openPisAtFvarsFO_eq, isEqHeadFO_eq, natBeq_eq_true,
    exprEqFO_eq, exprListEqFO_eq, ctorTeleOkFO, stripPisFO_eq, instPisAtFO_eq, instLamsAtFO_eq,
    exprInstLevelParamsFO_eq, eqHeadLevelFO_eq, keyListContainsFO_eq,
    levelParamsToLevels_eq, renameKeyBlock, renameConstsBlock_eq, mapFvarTypeD_eq,
    mapInstSpineBlock_eq, mapInstSpinePlain_eq, checkDefEqListFast_eq natOps, checkAnnotListFast_eq natOps,
    checkTypedListFast_eq natOps, checkIotaSidesTyFast_eq natOps, fo_isDefEq natOps, ↓unwrapOr_bind_silent,
    ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
    silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  rcases nestedRuleShape env' envSelf cvName lps tyA mI rP cnP j with _ | ⟨lvls, pins⟩
  · rfl
  dsimp only
  rcases env'.findCV? (auxKey (auxKey cvName .model) (.iota j)) with _ | cvt
  · rfl
  dsimp only
  by_cases h1 : cvt.levelParams = lps
  case neg =>
    have h1b : ¬((cvt.levelParams == lps) = true) := fun hb => h1 (beq_iff_eq.mp hb)
    simp only [if_neg h1, if_neg h1b]
  have h1b : (cvt.levelParams == lps) = true := beq_iff_eq.mpr h1
  simp only [if_pos h1, if_pos h1b]
  rcases openPisAtFvars (rP + cnF) cvt.type 0 with _ | p0
  · rfl
  dsimp only
  by_cases h2 : isEqHead p0.2.getAppFn = true
  case neg => simp only [if_neg h2]
  simp only [if_pos h2]
  by_cases h3 : p0.2.getAppArgs.length = 3
  case neg => simp only [if_neg h3]
  simp only [if_pos h3]
  by_cases h4 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn ==
      Expr.const (if blockNames.contains cvName then auxKey cvName .model else cvName)
        (lps.map Level.param)) = true
  case neg => simp only [if_neg h4]
  simp only [if_pos h4]
  by_cases h5 : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length = mI + 1
  case neg => simp only [if_neg h5]
  simp only [if_pos h5]
  by_cases h6 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP) = true
  case neg => simp only [if_neg h6]
  simp only [if_pos h6]
  by_cases h7 : ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
      Expr.mkAppN (.const (if blockNames.contains r.ctor then auxKey r.ctor .model else r.ctor) lvls)
        (pins.map (fun p => Expr.instSpine (p0.1.take rP) (rP - 1)
          (p.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n))) ++
          p0.1.drop rP)) = true
  case neg => simp only [if_neg h7]
  simp only [if_pos h7]
  rcases cvj.type.stripPis (cnP + cnF) with _ | ⟨_, cbody0⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only
  obtain ⟨fn, hfn⟩ : ∃ fn, cbody0.getAppFn = fn := ⟨_, rfl⟩
  cases fn with
  | const _ _ =>
    simp only [hfn, ↓reduceIte]
    rcases Expr.instPisAt
        (pins.map (fun p => Expr.instSpine (p0.1.take rP) (rP - 1)
          (p.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n))) ++
          p0.1.drop rP)
        ((cvj.type.instantiateLevelParams cvj.levelParams lvls).renameConsts
          (fun n => if blockNames.contains n then auxKey n .model else n)) with _ | p2
    · rfl
    dsimp only
    by_cases h8 : p2.2.getAppArgs.length = cnP + (mI - rP)
    case neg => simp only [if_neg h8]
    simp only [if_pos h8]
    rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        (((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.drop rP).take (mI - rP))
        (p2.2.getAppArgs.drop cnP) with u | _
    · cases u; rfl
    dsimp only
    rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        ((p0.1.drop rP).map Expr.fvarTypeD) (p2.1.drop cnP) with u | _
    · cases u; rfl
    dsimp only
    rcases Expr.instPisAt (p0.1.take rP)
        (tyA.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)) with _ | p3
    · rfl
    dsimp only
    rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        ((p0.1.take rP).map Expr.fvarTypeD) p3.1 with u | _
    · cases u; rfl
    dsimp only
    rcases openPisAtFvars rP tyA 0 with _ | p4
    · rfl
    dsimp only
    rcases checkAnnotList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        (pins.map (fun p => Expr.instSpine (p4.1.take rP) (rP - 1) p)) with u | _
    · cases u; rfl
    dsimp only
    rcases Expr.instPisAt
        (pins.map (fun p => Expr.instSpine (p4.1.take rP) (rP - 1) p))
        (cvj.type.instantiateLevelParams cvj.levelParams lvls) with _ | p5
    · rfl
    dsimp only
    rcases checkTypedList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        (pins.map (fun p => Expr.instSpine (p4.1.take rP) (rP - 1) p)) p5.1 with u | _
    · cases u; rfl
    dsimp only
    rcases openPisAtFvars cnF p5.2 rP with _ | p6
    · rfl
    dsimp only
    by_cases h9 : p6.2.getAppArgs.length = cnP + (mI - rP)
    case neg =>
      have h9b : ¬((p6.2.getAppArgs.length == cnP + (mI - rP)) = true) :=
        fun hb => h9 (beq_iff_eq.mp hb)
      simp only [if_neg h9, if_neg h9b]
    have h9b : (p6.2.getAppArgs.length == cnP + (mI - rP)) = true := beq_iff_eq.mpr h9
    simp only [if_pos h9, if_pos h9b]
    rcases Expr.instLamsAt (p4.1 ++ p6.1) rhsA with _ | p7
    · rfl
    dsimp only
    rcases checkDefEqList (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
        ((p4.1 ++ p6.1).map Expr.fvarTypeD) p7.1 with u | _
    · cases u; rfl
    dsimp only
    rcases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) (rP + cnF)
        (p0.2.getAppArgs.getD 2 (.bvar 0))
        ((rhsA.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)).mkAppN
          p0.1) with u | b
    · cases u; rfl
    dsimp only
    cases b with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rcases checkIotaSidesTy .verified (fastOpsSilentNat natOps fastCheckFuel false) envSelf (rP + cnF)
          (p0.2.getAppArgs.getD 0 (.bvar 0)) (p0.2.getAppArgs.getD 1 (.bvar 0))
          (p0.2.getAppArgs.getD 2 (.bvar 0)) (eqHeadLevel p0.2.getAppFn) cvName with u | _
      · cases u; rfl
      rfl
  | _ => simp only [hfn, Bool.false_eq_true, ↓reduceIte]

private theorem checkIotaRuleFast_eq (env' envSelf : Env md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) :
    checkIotaRuleFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
        mI rP j r natOps =
      checkIotaRule .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
        (fun n => if blockNames.contains n then auxKey n .model else n)
        cvName lps tyA mI rP j r := by
  have hag' := mkTrieOfEnv_agree env'
  have hagS := mkTrieOfEnv_agree envSelf
  unfold checkIotaRuleFast checkIotaRule
  simp only [hag', natBeq_eq_true, looseBVarsBoundedFO_eq, hasFvarFO_eq,
    exprAllLevelParamsDefinedFO_eq, stripLamsFO_eq,
    constsResolveIdx_eq hagS, recRulePlainFO_eq, recRuleBitsIdx_eq hag',
    checkIotaThmFast_eq natOps, checkIotaThmNFast_eq natOps, fo_annotate natOps, fo_inferType natOps,
    ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
    silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  rcases env'.find? r.ctor with _ | ci
  · rfl
  cases ci with
  | ctorInfo cvj cnP cnF =>
    dsimp only
    by_cases h1 : r.nfields = cnF
    case neg => simp only [if_neg h1]
    simp only [if_pos h1]
    by_cases h2 : r.rhs.looseBVarsBounded 0 = true
    case neg => simp only [if_neg h2]
    simp only [if_pos h2]
    by_cases h3 : r.rhs.hasFvar = true
    case pos => simp only [if_pos h3]
    simp only [if_neg h3]
    rcases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) false 0 r.rhs with u | rhsA
    · cases u; rfl
    dsimp only
    by_cases h4 : rhsA.allLevelParamsDefined lps = true
    case neg => simp only [if_neg h4]
    simp only [if_pos h4]
    by_cases h5 : rhsA.constsResolve envSelf = true
    case neg => simp only [if_neg h5]
    simp only [if_pos h5]
    by_cases h6 : (rhsA.stripLams (rP + cnF)).isSome = true
    case neg => simp only [if_neg h6]
    simp only [if_pos h6]
    rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envSelf)) 0 rhsA with u | _
    · cases u; rfl
    dsimp only
    by_cases h7 : tyA.recRulePlain mI rP cnP cvj.levelParams = true
    · simp only [if_pos h7]
      rcases checkIotaThm .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
          (fun n => if blockNames.contains n then auxKey n .model else n)
          cvName lps tyA mI rP j r cvj cnP cnF rhsA with u | _
      · cases u; rfl
      rfl
    · simp only [if_neg h7]
      rcases checkIotaThmN .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
          (fun n => if blockNames.contains n then auxKey n .model else n)
          cvName lps tyA mI rP j r cvj cnP cnF rhsA with u | _
      · cases u; rfl
      rfl
  | _ => rfl

private theorem checkIotaRulesFast_eq (env' envSelf : Env md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP : Nat) :
    ∀ (j : Nat) (rules : List (RecRule md)),
      checkIotaRulesFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
          mI rP natOps j rules =
        checkIotaRules .verified (fastOpsSilentNat natOps fastCheckFuel false) env' envSelf
          (fun n => if blockNames.contains n then auxKey n .model else n)
          cvName lps tyA mI rP j rules
  | _, [] => rfl
  | j, r :: rest => by
    unfold checkIotaRulesFast checkIotaRules
    rw [silentM_bind_eq, ← checkIotaRuleFast_eq natOps]
    cases checkIotaRuleFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
        mI rP j r natOps with
    | error u => cases u; rfl
    | ok r' =>
      dsimp only
      rw [silentM_bind_eq,
        ← checkIotaRulesFast_eq env' envSelf blockNames cvName lps tyA mI rP (j + 1) rest]
      cases checkIotaRulesFast (mkTrieOfEnv env') (mkTrieOfEnv envSelf) blockNames cvName lps tyA
          mI rP natOps (j + 1) rest with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkMemberValFast_eq (blockNames : List (Key md)) (env' : Env md)
    (cv : ConstantVal md) :
    checkMemberValFast blockNames (mkTrieOfEnv env') cv natOps =
      checkMemberVal (fastOpsSilentNat natOps fastCheckFuel false) blockNames env' cv := by
  have hag := mkTrieOfEnv_agree env'
  unfold checkMemberValFast checkMemberVal
  rw [silentM_bind_eq, ← checkConstantValFast_eq natOps]
  cases checkConstantValFast (mkTrieOfEnv env') cv natOps with
  | error u => cases u; rfl
  | ok cvA =>
    dsimp only
    rw [keyIsModelSuffixFO_eq]
    cases cvA.name.isModelSuffix with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, silentM_bind_ok, silentM_pure_eq]
      rw [hag (auxKey cvA.name .model)]
      cases env'.find? (auxKey cvA.name .model) with
      | none => rfl
      | some ci =>
        cases ci with
        | defnInfo cvm _ _ =>
          dsimp only
          rw [natListEqFO_eq, exprEqFO_eq, renameConstsBlock_eq]
          by_cases hl : cvm.levelParams = cvA.levelParams
          · simp only [hl, beq_self_eq_true, Bool.true_and, ↓reduceIte,
              silentM_bind_ok, silentM_pure_eq]
            cases (cvA.type.renameConsts
              (fun n => if blockNames.contains n then auxKey n .model else n) == cvm.type) <;> rfl
          · have hbf : (cvm.levelParams == cvA.levelParams) = false := beq_false_of_ne hl
            simp only [hl, hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        | _ => rfl

private theorem checkIndMemberFast_eq (blockNames : List (Key md)) (caps : IndCaps md)
    (env' : Env md) (ci : ConstantInfo md) :
    checkIndMemberFast blockNames caps env' ci natOps =
      checkIndMember (fastOpsSilentNat natOps fastCheckFuel false) blockNames caps env' ci := by
  unfold checkIndMemberFast checkIndMember
  rw [silentM_bind_eq, ← checkMemberValFast_eq natOps]
  cases checkMemberValFast blockNames (mkTrieOfEnv env') ci.toConstantVal natOps with
  | error u => cases u; rfl
  | ok cvA => cases ci <;> rfl

private theorem checkIndMembersFast_eq (blockNames : List (Key md)) (caps : IndCaps md) :
    ∀ (env : Env md) (cs : List (ConstantInfo md)),
      checkIndMembersFast blockNames caps natOps env cs =
        cs.foldlM (checkIndMember (fastOpsSilentNat natOps fastCheckFuel false) blockNames caps) env
  | _, [] => rfl
  | env, ci :: rest => by
    simp only [checkIndMembersFast, List.foldlM_cons]
    rw [silentM_bind_eq, ← checkIndMemberFast_eq natOps]
    cases checkIndMemberFast blockNames caps env ci natOps with
    | error u => cases u; rfl
    | ok env' => exact checkIndMembersFast_eq blockNames caps env' rest

private theorem provisionRecsFast_eq (blockNames : List (Key md)) :
    ∀ (envAcc : Env md) (recs : List (ConstantInfo md)),
      provisionRecsFast blockNames natOps envAcc recs =
        provisionRecs (fastOpsSilentNat natOps fastCheckFuel false) blockNames envAcc recs
  | _, [] => rfl
  | envAcc, ci :: rest => by
    unfold provisionRecsFast provisionRecs
    cases ci with
    | recInfo cv mI rP rules =>
      dsimp only
      rw [silentM_bind_eq, ← checkMemberValFast_eq natOps]
      cases checkMemberValFast blockNames (mkTrieOfEnv envAcc)
          (ConstantInfo.recInfo cv mI rP rules).toConstantVal natOps with
      | error u => cases u; rfl
      | ok cvA =>
        dsimp only
        rw [silentM_bind_eq,
          ← provisionRecsFast_eq blockNames ⟨.recInfo cvA mI rP [] :: envAcc.consts⟩ rest]
        cases provisionRecsFast blockNames natOps ⟨.recInfo cvA mI rP [] :: envAcc.consts⟩ rest with
        | error u => cases u; rfl
        | ok _ => rfl
    | _ => rfl

private theorem installModeledRecsFast_eq (env₂ envSelf : Env md) (blockNames : List (Key md)) :
    ∀ (acc : Env md) (checked : List (ConstantVal md × Nat × Nat × List (RecRule md))),
      installModeledRecsFast (mkTrieOfEnv env₂) (mkTrieOfEnv envSelf) blockNames natOps acc checked =
        checked.foldlM (fun (acc : Env md) c => do
          let rules' ← checkIotaRules .verified (fastOpsSilentNat natOps fastCheckFuel false) env₂ envSelf
            (fun n => if blockNames.contains n then auxKey n .model else n)
            c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 0 c.2.2.2
          pure (⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc.consts⟩ : Env md)) acc
  | _, [] => rfl
  | acc, c :: rest => by
    simp only [installModeledRecsFast, List.foldlM_cons]
    rw [silentM_bind_eq, silentM_bind_eq, ← checkIotaRulesFast_eq natOps]
    cases checkIotaRulesFast (mkTrieOfEnv env₂) (mkTrieOfEnv envSelf) blockNames
        c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 natOps 0 c.2.2.2 with
    | error u => cases u; rfl
    | ok rules' =>
      exact installModeledRecsFast_eq env₂ envSelf blockNames
        ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc.consts⟩ rest

private theorem checkIndRecsFast_eq (blockNames : List (Key md)) (env₂ : Env md)
    (recs : List (ConstantInfo md)) :
    checkIndRecsFast blockNames env₂ recs natOps =
      checkIndRecs .verified (fastOpsSilentNat natOps fastCheckFuel false) blockNames env₂ recs := by
  have hag := mkTrieOfEnv_agree env₂
  unfold checkIndRecsFast checkIndRecs
  cases recs with
  | nil => rfl
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, optIsEqAFO_eq]
    rw [hag eqName]
    by_cases heq : env₂.find? eqName = some eqA
    · simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        silentM_bind_ok, silentM_pure_eq]
      rw [silentM_bind_eq, ← provisionRecsFast_eq natOps]
      cases provisionRecsFast blockNames natOps env₂ (r :: rs) with
      | error u => cases u; rfl
      | ok q => exact installModeledRecsFast_eq natOps env₂ q.1 blockNames env₂ q.2
    · have hbf : (env₂.find? eqName == some eqA) = false := beq_false_of_ne heq
      simp only [heq, hbf, Bool.not_false, ↓reduceIte]; rfl

/-- **Exact equivalence for `checkModeledFO`**: identical result to
`checkModeledFast (fastOpsSilentNat natOps fastCheckFuel false) env block` on every input. -/
theorem checkModeledFO_eq_nat (env : Env md) (block : List (ConstantInfo md)) :
    checkModeledFO env block natOps =
      checkModeledFast (fastOpsSilentNat natOps fastCheckFuel false) env block := by
  unfold checkModeledFO checkModeledFast
  simp only [recsFormSuffixFO_eq, mapConstNames_eq, checkIndRecsFast_eq natOps,
    ite_not_bool, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
    silentM_bind_err, silentM_bind_ok, silentM_bind_eq]
  rw [← filterNonRecs_eq_of _ ?_ block]
  · rw [← filterRecs_eq_of _ ?_ block]
    · rw [← checkIndMembersFast_eq natOps]
      by_cases h : recsFormSuffix block = true
      case neg => simp only [if_neg h]
      simp only [if_pos h]
      cases checkIndMembersFast (block.map (·.name)) {} natOps env (filterNonRecs block) with
      | error u => cases u; rfl
      | ok _ => rfl
    · intro ci; cases ci <;> rfl
  · intro ci; cases ci <;> rfl


end WithNatOps

/-- **Exact equivalence for `checkNativeFast`** at default `natOps = true`. -/
theorem checkNativeFast_eq (env : Env md) (p₀ : NativeParts md) :
    checkNativeFast env p₀ = checkNative (fastOpsSilent fastCheckFuel false) env p₀ :=
  checkNativeFast_eq_nat true env p₀

/-- **Exact equivalence for `checkModeledFO`** at default `natOps = true`. -/
theorem checkModeledFO_eq (env : Env md) (block : List (ConstantInfo md)) :
    checkModeledFO env block =
      checkModeledFast (fastOpsSilent fastCheckFuel false) env block :=
  checkModeledFO_eq_nat true env block

/-! ## First-order helper equalities for `Indexed.lean` & `TrieCheck.lean` -/

theorem substConst0List_eq (c : Key md) (annVal : Expr md) :
    ∀ hyps : List (Expr md),
      substConst0List c annVal hyps = hyps.map (Expr.substConst0 c annVal)
  | [] => rfl
  | h :: rest => by
    simp only [substConst0List, exprSubstConst0FO_eq, List.map_cons, substConst0List_eq c annVal rest]

theorem substNatOpEqs_eq (c : Key md) (val : Expr md) :
    ∀ eqs : List (Expr md × Expr md),
      substNatOpEqs c val eqs =
        eqs.map (fun eq => (Expr.substConst0 c val eq.1, Expr.substConst0 c val eq.2))
  | [] => rfl
  | eq :: rest => by
    simp only [substNatOpEqs, exprSubstConst0FO_eq, List.map_cons, substNatOpEqs_eq c val rest]

private theorem refClosureIdx_eq (final : FinalTrie md) (limit : Nat) :
    ∀ (fuel : Nat) (todo : List (Key md)) (cl : KeyTrie md Unit) (goBudget : Nat),
      refClosureIdx final limit fuel todo cl goBudget =
        refClosureTrie (indexedFind? final limit) fuel todo cl goBudget
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | fuel + 1, k :: todo, cl, goBudget => by
    unfold refClosureIdx refClosureTrie
    dsimp only
    cases cl.contains k with
    | true =>
      simp only [↓reduceIte]
      exact refClosureIdx_eq final limit fuel todo cl goBudget
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases indexedFind? final limit k with
      | none =>
        dsimp only
        exact refClosureIdx_eq final limit fuel todo (cl.insert k ()) goBudget
      | some ci =>
        dsimp only
        split
        · exact refClosureIdx_eq final limit fuel _ _ _
        · rfl

theorem evidenceLocalIdx_eq (final : FinalTrie md) (limit : Nat) (c : Key md)
    (annVal : Expr md) (proofs : List (Expr md)) :
    evidenceLocalIdx final limit c annVal proofs =
      evidenceLocalTrie (indexedFind? final limit) c annVal proofs := by
  unfold evidenceLocalIdx evidenceLocalTrie
  simp only [refClosureIdx_eq] <;> rfl

end Ix.Kernel
