module

public import IxCK.Kernel.Checker.BlockFast
public import IxCK.Kernel.Verify.CoreFast
public import IxCK.Kernel.Verify.CoreFinal

public section

/-!
# The uniform installer's first-order copy: shared equalities

`SilentM` reductions, the checker operations of `fastOpsSilentNat natOps fastCheckFuel false`
as direct `CoreFinal` calls, and the first-order helpers of `IxCK/Kernel/Checker/NativeFast.lean`
the copy calls, each equal to the function it copies.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

/-! ## `SilentM` reductions -/

theorem silentM_bind_eq {α β : Type} (x : SilentM md α) (f : α → SilentM md β) :
    (x >>= f) = match x with | .error () => .error () | .ok a => f a := by
  cases x with
  | error u => cases u; rfl
  | ok a => rfl

theorem silentM_bind_ok {α β : Type} (a : α) (f : α → SilentM md β) :
    ((SilentM.ok a : SilentM md α) >>= f) = f a := rfl

theorem silentM_bind_err {α β : Type} (f : α → SilentM md β) :
    ((SilentM.error () : SilentM md α) >>= f) = .error () := rfl

theorem silentM_unwrapOr_eq {α : Type} (o : Option α) (err : CheckError md) :
    (unwrapOr o err : SilentM md α) = match o with | none => .error () | some a => .ok a := by
  cases o <;> rfl

theorem silentM_throw_eq {α : Type} (err : CheckError md) :
    (throw err : SilentM md α) = .error () := rfl

theorem silentM_pure_eq {α : Type} (a : α) :
    (pure a : SilentM md α) = .ok a := rfl

theorem silentM_throw_bind {α β : Type} (err : CheckError md) (f : α → SilentM md β) :
    ((throw err : SilentM md α) >>= f) = .error () := rfl

theorem silentM_pure_bind {α β : Type} (a : α) (f : α → SilentM md β) :
    ((pure a : SilentM md α) >>= f) = f a := rfl

theorem unwrapOr_bind_silent {α β : Type} (o : Option α) (err : CheckError md)
    (f : α → SilentM md β) :
    ((unwrapOr o err : SilentM md α) >>= f) = match o with | none => .error () | some a => f a := by
  cases o <;> rfl

theorem ite_not_bool {α : Sort _} (c : Bool) (a b : α) :
    (if (!c) = true then a else b) = (if c = true then b else a) := by
  cases c <;> rfl

/-! ## The checker operations -/

theorem fo_annotate (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).annotate env d e =
      annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false d e :=
  (annotateFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel false d e).symm

theorem fo_inferType (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).inferType env d e =
      inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (inferFinal_eq_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

theorem fo_isDefEq (natOps : Bool) (env : Env md) (d : Nat) (a b : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).isDefEq env d a b =
      isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d a b :=
  (isDefEqFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d a b).symm

theorem fo_ensureSort (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).ensureSort env d e =
      ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (ensureSortFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

theorem fo_whnf (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).whnf env d e =
      whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (whnfFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

theorem fo_leqLevel (natOps : Bool) (l r : Level) :
    (fastOpsSilentNat (md := md) natOps fastCheckFuel false).leqLevel l r =
      liftOptSilent (Level.leqPure fastCheckFuel l r) := rfl

/-! ## First-order helpers -/

theorem levelParamsToLevels_eq :
    ∀ lps : List LevelParam, levelParamsToLevels lps = lps.map Level.param
  | [] => rfl
  | p :: rest => by simp only [levelParamsToLevels, List.map_cons, levelParamsToLevels_eq rest]

theorem mapFvarTypeD_eq :
    ∀ es : List (Expr md), mapFvarTypeD es = es.map Expr.fvarTypeD
  | [] => rfl
  | e :: rest => by simp only [mapFvarTypeD, List.map_cons, mapFvarTypeD_eq rest]

theorem listMapFst_eq {α β : Type} : ∀ xs : List (α × β), listMapFst xs = xs.map (·.1)
  | [] => rfl
  | p :: rest => by simp only [listMapFst, List.map_cons, listMapFst_eq rest]

theorem listMapSnd_eq {α β : Type} : ∀ xs : List (α × β), listMapSnd xs = xs.map (·.2)
  | [] => rfl
  | p :: rest => by simp only [listMapSnd, List.map_cons, listMapSnd_eq rest]

theorem levelIsEquivZeroFO_eq (l : Level) :
    levelIsEquivZeroFO l = (Level.isEquiv l .zero == some true) := by
  unfold levelIsEquivZeroFO
  rcases Level.isEquiv l .zero with _ | b
  · rfl
  · cases b <;> rfl

theorem openPisAtFvarsFO_eq :
    ∀ (n : Nat) (e : Expr md) (i : Nat), openPisAtFvarsFO n e i = openPisAtFvars n e i
  | 0, _, _ => rfl
  | n + 1, e, i => by
    cases e with
    | forallE dom body _ =>
      simp only [openPisAtFvarsFO, openPisAtFvars, instantiate1FO_eq, openPisAtFvarsFO_eq n]
      cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

theorem mkBVarDescAcc_eq (top : Nat) :
    ∀ (n : Nat) (acc : List (Expr md)),
      mkBVarDescAcc top n acc = ((List.range n).map fun k => Expr.bvar (top - 1 - k)) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [mkBVarDescAcc, mkBVarDescAcc_eq top n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

theorem mkBVarDesc_eq (n : Nat) :
    (mkBVarDesc (md := md) n) = (List.range n).map (fun k => Expr.bvar (n - 1 - k)) := by
  simp only [mkBVarDesc, mkBVarDescAcc_eq, List.append_nil]

theorem structPsAtFO_eq (o nP : Nat) :
    (structPsAtFO (md := md) o nP) = structPsAt o nP := by
  simp only [structPsAtFO, structPsAt, mkBVarDescAcc_eq, List.append_nil]

theorem structCtorResidOkFO_eq (T : Key md) (lps : List LevelParam)
    (nP o nIdx : Nat) (cbody : Expr md) :
    structCtorResidOkFO T lps nP o nIdx cbody = structCtorResidOk T lps nP o nIdx cbody := by
  simp only [structCtorResidOkFO, structCtorResidOk, Expr.getAppArgsFast_eq,
    exprEqFO_eq, natBeq_eq_beq, exprListEqFO_eq, levelParamsToLevels_eq, structPsAtFO_eq]

theorem allFvarTypeDResolveIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ xs : List (Expr md),
      allFvarTypeDResolveIdx trie xs = xs.all (fun x => x.fvarTypeD.constsResolve env)
  | [] => rfl
  | x :: rest => by
    simp only [allFvarTypeDResolveIdx, List.all_cons, constsResolveIdx_eq hag,
      allFvarTypeDResolveIdx_eq hag rest]

theorem allExprResolveIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ es : List (Expr md),
      allExprResolveIdx trie es = es.all (fun e => e.constsResolve env)
  | [] => rfl
  | e :: rest => by
    simp only [allExprResolveIdx, List.all_cons, constsResolveIdx_eq hag,
      allExprResolveIdx_eq hag rest]

theorem keyListNodupFO_eq : ∀ ks : List (Key md), keyListNodupFO ks = decide ks.Nodup
  | [] => by simp [keyListNodupFO]
  | k :: ks => by
    simp only [keyListNodupFO, keyListContainsFO_eq, keyListNodupFO_eq ks, List.nodup_cons]
    by_cases h : k ∈ ks <;> simp [h]

theorem ctorNamesOfFO_eq : ∀ cs : List (ConstantVal md × Nat), ctorNamesOfFO cs = cs.map (·.1.name)
  | [] => rfl
  | c :: rest => by simp only [ctorNamesOfFO, List.map_cons, ctorNamesOfFO_eq rest]

theorem ctorNamesFO_eq (ms : List (MemberShape md)) :
    ctorNamesFO ms = ((ms.map (·.ctors)).flatten).map (·.1.name) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [ctorNamesFO, ctorNamesOfFO_eq, ih, List.map_cons, List.flatten_cons, List.map_append]

/-! ## The shared checking helpers -/

section WithNatOps
variable (natOps : Bool)

theorem checkConstantValFast_eq (env : Env md) (cv : ConstantVal md) :
    checkConstantValFast (mkTrieOfEnv env) cv natOps =
      checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env cv := by
  have hag := mkTrieOfEnv_agree env
  unfold checkConstantValFast checkConstantVal
  simp only [hag, keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq,
    exprAllLevelParamsDefinedFO_eq, constsResolveIdx_eq hag, fo_annotate natOps,
    fo_inferType natOps, fo_ensureSort natOps,
    ite_not_bool, ↓silentM_throw_bind, silentM_pure_eq,
    silentM_bind_eq]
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
  rcases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false 0
      cv.type with u | type'
  · cases u; rfl
  dsimp only
  by_cases h7 : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => simp only [if_neg h7]
  simp only [if_pos h7]
  by_cases h8 : type'.constsResolve env = true
  case neg => simp only [if_neg h8]
  simp only [if_pos h8]
  rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 type' with
    u | stype
  · cases u; rfl
  dsimp only
  rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 stype with
    u | _
  · cases u; rfl
  rfl

theorem checkStructDomsAtFast_eq (env : Env md) (off : Nat)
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
        cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (off + j)
            a.fvarTypeD b with
        | error u => cases u; rfl
        | ok okb =>
          cases okb with
          | false => rfl
          | true => exact checkStructDomsAtFast_eq env off fvs doms j

theorem whnfTelescopeFast_eq (env : Env md) :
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
    simp only [fo_whnf natOps, instantiate1FO_eq,
      silentM_throw_eq, silentM_pure_eq,
      silentM_bind_eq, whnfTelescopeFast_eq env (i + 1) n]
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

theorem checkSumTeleFast_eq (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    checkSumTeleFast (mkTrieOfEnv env) cv n cvTa₀ natOps =
      checkSumTele (fastOpsSilentNat natOps fastCheckFuel false) env cv n cvTa₀ := by
  unfold checkSumTeleFast checkSumTeleFallbackFast checkSumTele
  simp only [stripPisFO_eq,
    silentM_pure_eq, silentM_bind_eq,
    whnfTelescopeFast_eq natOps, checkConstantValFast_eq natOps]
  cases cvTa₀.type.stripPis n with
  | none =>
    dsimp only
    rcases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type with
      u | r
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
      rcases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type with
        u | r
      · cases u; rfl
      rcases r with ⟨bs, s⟩
      dsimp only
      rcases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env
          { cv with type := closeTelescope bs 0 (.sort s) } with u | _
      · cases u; rfl
      rfl

theorem checkStructFieldSortsIFast_eq (env : Env md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ n : Nat,
      checkStructFieldSortsIFast (mkTrieOfEnv env) isProp large s nP fvs idxArgs natOps n =
        checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env isProp large s
          nP fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsIFast checkStructFieldSortsI
    simp only [fo_inferType natOps, fo_ensureSort natOps, fo_leqLevel natOps,
      ↓unwrapOr_bind_silent,
      ↓silentM_throw_bind, silentM_pure_eq,
      silentM_bind_eq,
      checkStructFieldSortsIFast_eq env isProp large s nP fvs idxArgs j]
    rcases fvs[j]? with _ | fv
    · rfl
    dsimp only
    rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j)
        fv.fvarTypeD with u | ty
    · cases u; rfl
    dsimp only
    rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j)
        ty with err | u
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
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env false large
            s nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases large with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true false
            s nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
      | true =>
        simp only [↓reduceIte, levelIsZeroFO_eq, exprListContainsFO_eq]
        cases (u.isZero || idxArgs.contains fv) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true true
              s nP fvs idxArgs j with err | _
          · cases err; rfl
          rfl

end WithNatOps

end Ix.Kernel.BlockFast
