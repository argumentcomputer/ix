module

public import IxCK.Kernel.Verify.BlockFastTail
public import IxCK.Kernel.Checker.BlockFastClasses
public import IxCK.Kernel.Verify.EnvBound
public import IxCK.Kernel.Verify.InstList

public section

/-!
# The uniform installer's first-order copy: the classes

`checkBlockClassesFO_eq`: the first-order classes stage
(`IxCK/Kernel/Checker/BlockFastClasses.lean`) is `checkBlockClasses` at
`fastOpsSilentNat natOps fastCheckFuel false`, the formers' index `mkFEnv env₁` and the
formers' environment's trie.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

/-! ## The pre-pass -/

theorem classNPcIdx_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) (I : Key md) :
    classNPcIdx trie p.memberNames p.nP I = classNPcOf p (mkFEnv env) I := by
  unfold classNPcIdx classNPcOf
  rw [keyListContainsFO_eq, hag, mkFEnv_find?]
  cases p.memberNames.contains I with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases env.find? I with _ | ci
    · rfl
    · cases ci <;> rfl

theorem natIndexOfFO_eq (n : Nat) :
    ∀ (xs : List Nat) (i : Nat),
      natIndexOfFO n xs i = (xs.findIdx? (· == n)).map (· + i)
  | [], _ => rfl
  | x :: xs, i => by
    rw [natIndexOfFO, List.findIdx?_cons, natBeq_eq_beq]
    cases (x == n) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natIndexOfFO_eq n xs (i + 1), Option.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      omega

theorem classOfMotiveVarFO_eq (nP : Nat) (motPos : List Nat) (p : Nat) :
    classOfMotiveVarFO nP motPos p = classOfMotiveVar nP motPos p := by
  unfold classOfMotiveVarFO classOfMotiveVar
  rw [natIndexOfFO_eq]
  by_cases h : nP ≤ p
  · rw [if_pos (Nat.ble_eq_true_of_le h), if_pos h]
    cases motPos.findIdx? (· == p - nP) <;> rfl
  · rw [if_neg (fun h' => h (Nat.le_of_ble_eq_true h')), if_neg h]

theorem classMinorIhsFO_eq (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List (Expr md))
    (g : Nat → Option (Nat × Nat))
    (hg : ∀ q, g q = classMinorIhFO nP motPos d (fvs.getD q default)) :
    ∀ s n, classMinorIhsFO nP motPos d fvs s n = (List.range' s n).filterMap g
  | _, 0 => rfl
  | s, n + 1 => by
    rw [classMinorIhsFO, List.range'_succ, List.filterMap_cons, hg s]
    cases classMinorIhFO nP motPos d (fvs.getD s default) with
    | none => exact classMinorIhsFO_eq nP motPos d fvs g hg (s + 1) n
    | some r =>
      simp only
      rw [classMinorIhsFO_eq nP motPos d fvs g hg (s + 1) n]

theorem classMinorIhFO_eq (nP : Nat) (motPos : List Nat) (d : Nat) (x : Expr md) :
    classMinorIhFO nP motPos d x =
      match x.fvarTypeD.piResult.getAppFn with
      | .fvar p' _ =>
        match classOfMotiveVar nP motPos p' with
        | some t =>
          match x.fvarTypeD.piResult.getAppArgs.getLast? with
          | some a =>
            match a.getAppFn with
            | .fvar f _ => if d ≤ f then some (f - d, t) else none
            | _ => none
          | none => none
        | none => none
      | _ => none := by
  unfold classMinorIhFO
  simp only [← classOfMotiveVarFO_eq]
  cases x.fvarTypeD.piResult.getAppFn with
  | fvar p' _ =>
    dsimp only
    cases classOfMotiveVarFO nP motPos p' with
    | none => rfl
    | some t =>
      dsimp only
      cases x.fvarTypeD.piResult.getAppArgs.getLast? with
      | none => rfl
      | some a =>
        dsimp only
        cases a.getAppFn with
        | fvar f _ =>
          dsimp only
          by_cases h : d ≤ f
          · rw [if_pos (Nat.ble_eq_true_of_le h), if_pos h]
          · rw [if_neg (fun h' => h (Nat.le_of_ble_eq_true h')), if_neg h]
        | _ => rfl
  | _ => rfl

theorem classReadMinorFO_eq (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    classReadMinorFO nP motPos d dom = classReadMinor nP motPos d dom := by
  unfold classReadMinorFO classReadMinor
  simp only [Option.bind_eq_bind]
  rw [openPisAtFvarsFO_eq]
  rcases openPisAtFvars dom.piBinders.fst.length dom d with _ | ⟨fvs, concl⟩
  · rfl
  simp only [Option.bind_some]
  cases concl.getAppFn with
  | fvar p _ =>
    dsimp only
    rw [classOfMotiveVarFO_eq]
    cases classOfMotiveVar nP motPos p with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      cases concl.getAppArgs.getLast? with
      | none => rfl
      | some last =>
        simp only [Option.bind_some]
        cases last.getAppFn with
        | const C _ =>
          simp only [pure, List.range_eq_range']
          rw [classMinorIhsFO_eq nP motPos d fvs _ (fun q => (classMinorIhFO_eq nP motPos d _).symm)]
          rfl
        | _ => rfl
  | _ => rfl

theorem classReadSlotsFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Expr md),
      classReadSlotsFO trie p.memberNames p.nP np n motPos d e =
        classReadSlots (classNPcOf p (mkFEnv env)) np n motPos d e
  | 0, _, _, _ => rfl
  | n + 1, motPos, d, e => by
    cases e with
    | forallE dom body _ =>
      unfold classReadSlotsFO classReadSlots
      simp only [Option.bind_eq_bind, instantiate1FO_eq]
      cases dom.piResult with
      | sort _ =>
        unfold classReadMotiveFO
        cases dom.piBinders.1.getLast? with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          cases b.1.getAppFn with
          | const I us =>
            simp only [classNPcIdx_eq hag, pure, Option.bind_some,
              classReadSlotsFO_eq hag p np n]
            cases classReadSlots (classNPcOf p (mkFEnv env)) np n (motPos ++ [d - np]) (d + 1)
              (body.instantiate1 (Expr.fvar d dom)) <;> rfl
          | _ => rfl
      | _ =>
        simp only [classReadMinorFO_eq]
        cases classReadMinor np motPos d dom with
        | none => rfl
        | some slot =>
          simp only [pure, Option.bind_some, classReadSlotsFO_eq hag p np n]
          cases slot with
          | motive k =>
            cases classReadSlots (classNPcOf p (mkFEnv env)) np n (motPos ++ [d - np]) (d + 1)
              (body.instantiate1 (Expr.fvar d dom)) <;> rfl
          | minor c C ihs =>
            cases classReadSlots (classNPcOf p (mkFEnv env)) np n motPos (d + 1)
              (body.instantiate1 (Expr.fvar d dom)) <;> rfl
    | _ => rfl

theorem classMotivePosFO_eq (slots : List (ClassSlot md)) (g : Nat → Bool)
    (hg : ∀ s, classIsMotiveAtFO slots s = g s) :
    ∀ s n, classMotivePosFO slots s n = (List.range' s n).filter g
  | _, 0 => rfl
  | s, n + 1 => by
    rw [classMotivePosFO, List.range'_succ, List.filter_cons, hg s]
    cases g s with
    | false => exact classMotivePosFO_eq slots g hg (s + 1) n
    | true =>
      simp only [↓reduceIte]
      rw [classMotivePosFO_eq slots g hg (s + 1) n]

theorem classRecClsFO_eq (nP : Nat) (motPos : List Nat) :
    ∀ recs : List (RecShape md),
      classRecClsFO nP motPos recs = recs.mapM (classRecClsOfFO nP motPos)
  | [] => rfl
  | rc :: rest => by
    rw [classRecClsFO, List.mapM_cons]
    simp only [Option.bind_eq_bind, classRecClsFO_eq nP motPos rest]
    cases classRecClsOfFO nP motPos rc with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      cases rest.mapM (classRecClsOfFO nP motPos) <;> rfl

theorem classReadMkFO_eq (slots : List (ClassSlot md)) (o : Option (List Nat)) :
    classReadMkFO slots o = o.bind fun recCls => pure { slots := slots, recCls := recCls } := by
  cases o <;> rfl

theorem classReadFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (p : BlockShape md) :
    classReadFO trie p.memberNames p.nP p.recs = classRead p.nP (classNPcOf p (mkFEnv env)) p.recs := by
  unfold classReadFO classRead
  simp only [Option.bind_eq_bind]
  cases p.recs with
  | nil => rfl
  | cons rc0 rest =>
    simp only [List.head?_cons, Option.bind_some]
    rw [openPisAtFvarsFO_eq]
    cases openPisAtFvars p.nP rc0.cvR.type 0 with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      rw [classReadSlotsFO_eq hag p p.nP]
      cases classReadSlots (classNPcOf p (mkFEnv env)) p.nP (rc0.rP - p.nP) [] p.nP q.2 with
      | none => rfl
      | some slots =>
        simp only [Option.bind_some]
        rw [classMotivePosFO_eq slots _ (fun s => rfl), ← List.range_eq_range', classReadMkFO_eq,
          classRecClsFO_eq]
        have hmot : classIsMotiveAtFO slots = fun s =>
            match slots[s]? with
            | some (ClassSlot.motive _) => true
            | _ => false := by
          funext s
          unfold classIsMotiveAtFO
          rcases slots[s]? with _ | (_ | _) <;> rfl
        rw [hmot]
        congr 2
        funext rc
        unfold classRecClsOfFO
        rw [openPisAtFvarsFO_eq]
        cases openPisAtFvars (rc.mI + 1) rc.cvR.type 0 with
        | none => rfl
        | some q' =>
          simp only [Option.bind_some]
          cases q'.2.getAppFn with
          | fvar _ _ => exact classOfMotiveVarFO_eq _ _ _
          | _ => rfl

/-! ## The class keys -/

theorem classKeysOfSlotsFO_filterMap :
    ∀ slots : List (ClassSlot md),
      classKeysOfSlotsFO slots = slots.filterMap fun
        | .motive k => some k
        | _ => none
  | [] => rfl
  | s :: rest => by
    cases s with
    | motive k =>
      simp only [classKeysOfSlotsFO, List.filterMap_cons, classKeysOfSlotsFO_filterMap rest]
    | minor _ _ _ =>
      simp only [classKeysOfSlotsFO, List.filterMap_cons, classKeysOfSlotsFO_filterMap rest]

theorem classKeysOfSlotsFO_eq (rd : ClassRead md) : classKeysOfSlotsFO rd.slots = rd.classes :=
  classKeysOfSlotsFO_filterMap rd.slots

theorem canonParamsFO_eq (pfvs : List (Expr md)) :
    ∀ e : Expr md, canonParamsFO pfvs e = targetCanonParams pfvs e := by
  intro e
  unfold targetCanonParams
  induction e with
  | fvar i ty => simp only [canonParamsFO, Expr.replaceFVars]; cases pfvs[i]? <;> rfl
  | app a b iha ihb => simp only [canonParamsFO, Expr.replaceFVars, iha, ihb]
  | lam ty body m iht ihb => simp only [canonParamsFO, Expr.replaceFVars, iht, ihb]
  | forallE ty body m iht ihb => simp only [canonParamsFO, Expr.replaceFVars, iht, ihb]
  | letE ty v body l iht ihv ihb => simp only [canonParamsFO, Expr.replaceFVars, iht, ihv, ihb]
  | proj s i e ih => simp only [canonParamsFO, Expr.replaceFVars, ih]
  | bvar _ | sort _ | const _ _ | lit _ => rfl

theorem canonParamsListFO_eq (pfvs : List (Expr md)) :
    ∀ ds : List (Expr md), canonParamsListFO pfvs ds = ds.map (targetCanonParams pfvs)
  | [] => rfl
  | e :: es => by
    simp only [canonParamsListFO, canonParamsFO_eq, List.map_cons, canonParamsListFO_eq pfvs es]

theorem paramsClosedFO_eq (nP : Nat) :
    ∀ ds : List (Expr md),
      paramsClosedFO nP ds = ds.all (fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP))
  | [] => rfl
  | x :: xs => by
    simp only [paramsClosedFO, List.all_cons, bvarBoundFO_eq, Expr.bvarB_eq, Expr.fvarB_eq,
      natBeq_eq_beq, paramsClosedFO_eq nP xs, Bool.and_assoc]
    congr 1
    cases h : Nat.ble x.fvarRange nP
    · have : ¬ x.fvarRange ≤ nP := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
      simp [this]
    · simp [Nat.le_of_ble_eq_true h]

theorem annotateListFO_eq (natOps : Bool) (env : Env md) (d : Nat) :
    ∀ ds : List (Expr md),
      annotateListFO (mkTrieOfEnv env) d natOps ds =
        ds.mapM ((fastOpsSilentNat natOps fastCheckFuel false).annotate env d)
  | [] => rfl
  | e :: es => by
    rw [annotateListFO, List.mapM_cons, fo_annotate natOps, silentM_bind_eq]
    cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false d e with
    | error u => cases u; rfl
    | ok e' =>
      dsimp only
      rw [silentM_bind_eq, annotateListFO_eq natOps env d es]
      cases es.mapM ((fastOpsSilentNat natOps fastCheckFuel false).annotate env d) with
      | error u => cases u; rfl
      | ok _ => rfl

theorem classKeyOfFO_eq (natOps : Bool) (env : Env md) (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) :
    classKeyOfFO (mkTrieOfEnv env) nP params natOps k =
      classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params k := by
  unfold classKeyOfFO classKeyOf classKeyCanon
  simp only [canonParamsListFO_eq, paramsClosedFO_eq]
  cases (List.map (targetCanonParams params) k.ds).all
      (fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP)) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [annotateListFO_eq, silentM_bind_eq]
    cases (List.map (targetCanonParams params) k.ds).mapM
        ((fastOpsSilentNat natOps fastCheckFuel false).annotate env nP) with
    | error u => cases u; rfl
    | ok _ => rfl

theorem classKeysFO_eq (natOps : Bool) (env : Env md) (nP : Nat) (params : List (Expr md)) :
    ∀ ks : List (ClassKey md),
      classKeysFO (mkTrieOfEnv env) nP params natOps ks =
        ks.mapM (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params)
  | [] => rfl
  | k :: ks => by
    rw [classKeysFO, List.mapM_cons, classKeyOfFO_eq, silentM_bind_eq]
    cases classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params k with
    | error u => cases u; rfl
    | ok k' =>
      dsimp only
      rw [silentM_bind_eq, classKeysFO_eq natOps env nP params ks]
      cases ks.mapM (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params) with
      | error u => cases u; rfl
      | ok _ => rfl

/-! ## A class resolved as a major -/

theorem keyIndexOfFO_eq (I : Key md) :
    ∀ (ns : List (Key md)) (i : Nat), keyIndexOfFO I ns i = (ns.findIdx? (· == I)).map (· + i)
  | [], _ => rfl
  | n :: ns, i => by
    rw [keyIndexOfFO, List.findIdx?_cons, keyEqFO_eq]
    cases (n == I) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, keyIndexOfFO_eq I ns (i + 1), Option.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      omega

theorem keyIndexOfFO_zero (I : Key md) (ns : List (Key md)) :
    keyIndexOfFO I ns 0 = ns.findIdx? (· == I) := by
  rw [keyIndexOfFO_eq]
  cases ns.findIdx? (· == I) <;> rfl

theorem nestCtorEntryFO_eq (C : Key md) (ci : ConstantInfo md) :
    nestCtorEntryFO C ci = nestCtorEntry C ci := by
  cases ci with
  | ctorInfo cv nPc nF =>
    simp only [nestCtorEntryFO, nestCtorEntry, stripPisFO_eq]
    rcases cv.type.stripPis (nPc + nF) with _ | ⟨_, body⟩
    · rfl
    · dsimp only
      cases body.getAppFn with
      | const n _ => simp only [keyEqFO_eq]
      | _ => rfl
  | _ => rfl

theorem nestCtorEntriesIdx_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (C : Key md) :
    ∀ ns : List (Key md),
      nestCtorEntriesIdx trie C ns = ns.filterMap fun n => (env.find? n).bind (nestCtorEntry C)
  | [] => rfl
  | n :: ns => by
    rw [nestCtorEntriesIdx, List.filterMap_cons, hag]
    cases env.find? n with
    | none => exact nestCtorEntriesIdx_eq hag C ns
    | some ci =>
      simp only [Option.bind_some, nestCtorEntryFO_eq]
      cases nestCtorEntry C ci with
      | none => exact nestCtorEntriesIdx_eq hag C ns
      | some e => simp only [nestCtorEntriesIdx_eq hag C ns]

theorem ctorEntriesFieldsFO_eq :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      ctorEntriesFieldsFO cs = cs.map fun c => (c.1, c.2.2)
  | [] => rfl
  | c :: cs => by simp only [ctorEntriesFieldsFO, List.map_cons, ctorEntriesFieldsFO_eq cs]

theorem mkFEnv_env (env : Env md) : (mkFEnv env).env = env := rfl

theorem mkFEnv_find_fun (env : Env md) : (mkFEnv env).find? = env.find? :=
  funext (mkFEnv_find? env)

theorem nestContainerIdx_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (C : Key md) : nestContainerIdx trie C = targetCtorsOf (mkFEnv env) C := by
  unfold nestContainerIdx targetCtorsOf nestContainer
  simp only [mkFEnv_find_fun, hag, nestCtorEntriesIdx_eq hag]
  rcases env.find? C with _ | ci
  · rfl
  · cases ci with
    | indInfo _ caps =>
      dsimp only
      cases caps.ctors.filterMap (fun n => (env.find? n).bind (nestCtorEntry C)) with
      | nil => rfl
      | cons c cs => simp only [ctorEntriesFieldsFO_eq]
    | _ => rfl

theorem nestCtorsResolvedLoopFO_eq {trie : FinalTrie md}
    {find? : Key md → Option (ConstantInfo md)} (hf : ∀ k, indexedFind? trie 0 k = find? k)
    (I : Key md) :
    ∀ ns : List (Key md),
      nestCtorsResolvedLoopFO trie I ns = ns.all fun n => ((find? n).bind (nestCtorEntry I)).isSome
  | [] => rfl
  | n :: ns => by
    rw [nestCtorsResolvedLoopFO, List.all_cons, hf, nestCtorsResolvedLoopFO_eq hf I ns]
    cases find? n with
    | none => rfl
    | some ci =>
      simp only [Option.bind_some, nestCtorEntryFO_eq]
      cases nestCtorEntry I ci <;> rfl

theorem nestCtorsResolvedIdx_eq {trie : FinalTrie md}
    {find? : Key md → Option (ConstantInfo md)} (hf : ∀ k, indexedFind? trie 0 k = find? k)
    (I : Key md) : nestCtorsResolvedIdx trie I = nestCtorsResolved find? I := by
  unfold nestCtorsResolvedIdx nestCtorsResolved
  rw [hf]
  rcases find? I with _ | ci
  · rfl
  · cases ci with
    | indInfo _ caps => exact nestCtorsResolvedLoopFO_eq hf I caps.ctors
    | _ => rfl

theorem nestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ e : Expr md, nestOccFO names lo hi e = e.nestOcc names lo hi := by
  intro e
  induction e with
  | fvar i _ =>
    simp only [nestOccFO, Expr.nestOcc]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq]
  | const n _ => simp only [nestOccFO, Expr.nestOcc, keyListContainsFO_eq]
  | app f a ihf iha => simp only [nestOccFO, Expr.nestOcc, ihf, iha]
  | lam ty body _ iht ihb => simp only [nestOccFO, Expr.nestOcc, iht, ihb]
  | forallE ty body _ iht ihb => simp only [nestOccFO, Expr.nestOcc, iht, ihb]
  | letE ty v body _ iht ihv ihb => simp only [nestOccFO, Expr.nestOcc, iht, ihv, ihb]
  | proj _ _ sub ih => simp only [nestOccFO, Expr.nestOcc, ih]
  | bvar _ | sort _ | lit _ => rfl

theorem anyNestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ ds : List (Expr md), anyNestOccFO names lo hi ds = ds.any (fun x => x.nestOcc names lo hi)
  | [] => rfl
  | e :: es => by
    simp only [anyNestOccFO, List.any_cons, nestOccFO_eq, anyNestOccFO_eq names lo hi es]

theorem instPisWithStepFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instPisWithStepFO as e = instPisWith as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE _ body _ =>
      simp only [instPisWithStepFO, instPisWith, instantiate1FO_eq]
      exact instPisWithStepFO_eq as _
    | _ => rfl

/-- Instantiating a variable keeps the syntactic Πs, the body instantiated past them. -/
theorem peelPisFO_instantiate1 (a : Expr md) :
    ∀ (as : List (Expr md)) (X b : Expr md) (k : Nat), peelPisFO as X = some b →
      peelPisFO as (X.instantiate1 a k) = some (b.instantiate1 a (k + as.length))
  | [], X, b, k, h => by
    simp only [peelPisFO, Option.some.injEq] at h
    subst h
    simp only [peelPisFO, List.length_nil, Nat.add_zero]
  | _ :: as, X, b, k, h => by
    cases X with
    | forallE dom body m =>
      simp only [peelPisFO] at h
      simp only [Expr.instantiate1, peelPisFO, peelPisFO_instantiate1 a as body b (k + 1) h,
        List.length_cons, Nat.add_assoc, Nat.add_comm 1 as.length]
    | _ => simp [peelPisFO] at h

theorem instPisWith_of_peelPisFO :
    ∀ (as : List (Expr md)) (e b : Expr md), peelPisFO as e = some b →
      instPisWith as e = some (b.instantiateList as.reverse 0)
  | [], e, b, h => by
    simp only [peelPisFO, Option.some.injEq] at h
    subst h
    simp [instPisWith, Expr.instantiateList_nil]
  | a :: as, e, b, h => by
    cases e with
    | forallE dom body m =>
      simp only [peelPisFO] at h
      have h' := peelPisFO_instantiate1 a as body b 0 h
      rw [instPisWith, instPisWith_of_peelPisFO as _ _ h', List.reverse_cons,
        Expr.instantiateList_append_one, List.length_reverse, Nat.zero_add]
    | _ => simp [peelPisFO] at h

theorem instPisWithFO_eq (as : List (Expr md)) (e : Expr md) :
    instPisWithFO as e = instPisWith as e := by
  unfold instPisWithFO
  simp only [listRevFast_eq]
  by_cases hc : allBVarClosedFO as.reverse = true
  · rw [if_pos hc]
    cases hp : peelPisFO as e with
    | none => exact instPisWithStepFO_eq as e
    | some b =>
      dsimp only
      rw [instantiateListClosedFO_eq b as.reverse hc, instPisWith_of_peelPisFO as e b hp]
  · rw [if_neg hc]
    exact instPisWithStepFO_eq as e

theorem targetOutsideInstFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (I : Key md) (us : List Level) (ds : List (Expr md)) :
    targetOutsideInstFO trie I us ds = targetOutsideInst (mkFEnv env) I us ds := by
  unfold targetOutsideInstFO targetOutsideInst
  simp only [hag, mkFEnv_find?, instPisWithFO_eq, exprInstLevelParamsFO_eq]
  rcases env.find? I with _ | ci
  · rfl
  · cases ci with
    | indInfo cvI _ =>
      dsimp only
      cases instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us) with
      | none => rfl
      | some ty =>
        dsimp only
        cases ty.piBinders.2 <;> rfl
    | _ => rfl

theorem targetMajorOfFO_eq {env : Env md} (p : BlockShape md)
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    targetMajorOfFO (mkTrieOfEnv env) p ctorsAs pfvs fvs mty =
      targetMajorOf (m := SilentM md) (mkFEnv env) p ctorsAs pfvs fvs mty := by
  have hag := mkTrieOfEnv_agree env
  unfold targetMajorOfFO targetMajorOf
  simp only [Expr.getAppArgsFast_eq, memberNamesFO_eq, blockLpsFO_eq, keyIndexOfFO_zero]
  cases mty.getAppFn with
  | const I us =>
    dsimp only
    cases p.memberNames.findIdx? (· == I) with
    | some t =>
      dsimp only
      simp only [silentM_unwrapOr_eq, silentM_bind_eq]
      cases p.members[t]? with
      | none => rfl
      | some ms =>
        dsimp only
        cases ctorsAs[t]? with
        | none => rfl
        | some ctorsA =>
          dsimp only
          simp only [levelListEqFO_eq, exprListEqFO_eq, levelParamsToLevels_eq]
          cases (us == p.lps.map Level.param && mty.getAppArgs.take p.nP == fvs.take p.nP) with
          | false =>
            simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, silentM_throw_eq]
          | true => rfl
    | none =>
      dsimp only
      simp only [keyEqFO_eq]
      cases (I == quotName) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, nestContainerIdx_eq hag]
        cases targetCtorsOf (mkFEnv env) I with
        | none => rfl
        | some r =>
          rcases r with ⟨nPc, ctors⟩
          dsimp only
          simp only [natBeq_eq_beq, paramsClosedFO_eq, anyNestOccFO_eq, targetOutsideInstFO_eq hag,
            nestCtorsResolvedIdx_eq hag, ← mkFEnv_find_fun env]
          cases nestCtorsResolved (mkFEnv env).find? I with
          | false =>
            simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, silentM_throw_bind]
          | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases ((List.take nPc mty.getAppArgs).length == nPc &&
              (List.take nPc mty.getAppArgs).all fun x => x.bvarB == 0 && decide (x.fvarB ≤ p.nP)) with
          | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, silentM_throw_bind]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases ((List.take nPc mty.getAppArgs).any fun x => Expr.nestOcc p.memberNames 0 0 x) with
            | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, silentM_throw_bind]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_eq]
              cases targetOutsideInst (m := SilentM md) (mkFEnv env) I us (List.take nPc mty.getAppArgs) with
              | error u => cases u; rfl
              | ok r =>
                rcases r with ⟨nIdx, sI⟩
                dsimp only
                cases sI.isEquiv p.resSort with
                | none => rfl
                | some b =>
                  cases b with
                  | false => rfl
                  | true => rfl
  | _ => rfl

section natOps

variable (natOps : Bool)

theorem targetPinTysFO_eq (env : Env md) (d : Nat) :
    ∀ xs : List (Expr md),
      targetPinTysFO (mkTrieOfEnv env) d natOps xs =
        targetPinTys (fastOpsSilentNat natOps fastCheckFuel false) env d xs
  | [] => rfl
  | x :: xs => by
    rw [targetPinTysFO, targetPinTys, fo_inferType natOps, silentM_bind_eq]
    cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d x with
    | error u => cases u; rfl
    | ok _ => exact targetPinTysFO_eq env d xs

theorem targetMajorPinsFO_eq (env : Env md) (rP : Nat) (M : TargetMajor md) :
    targetMajorPinsFO (mkTrieOfEnv env) rP M natOps =
      targetMajorPins (fastOpsSilentNat natOps fastCheckFuel false) env rP M := by
  unfold targetMajorPinsFO targetMajorPins
  cases M.member with
  | some _ => rfl
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, targetPinTysFO_eq, silentM_bind_eq,
      fo_inferType natOps]
    cases targetPinTys (fastOpsSilentNat natOps fastCheckFuel false) env rP M.ds with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) rP
          (Expr.mkAppN (.const M.ind M.lvls) M.ds) with
      | error u => cases u; rfl
      | ok _ => rfl

theorem classMajorsFO_eq (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs : List (Expr md)) :
    ∀ keys : List (ClassKey md),
      classMajorsFO (mkTrieOfEnv env) p ctorsAs pfvs natOps keys =
        classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    rw [classMajorsFO, classMajors, targetMajorOfFO_eq, silentM_bind_eq]
    cases targetMajorOf (m := SilentM md) (mkFEnv env) p ctorsAs pfvs pfvs
        (Expr.mkAppN (.const key.ind key.lvls) key.ds) with
    | error u => cases u; rfl
    | ok M =>
      dsimp only
      rw [targetMajorPinsFO_eq, silentM_bind_eq, mkFEnv_env]
      cases targetMajorPins (fastOpsSilentNat natOps fastCheckFuel false) env p.nP M with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [classMajorsFO_eq env p ctorsAs pfvs keys, silentM_bind_eq]
        cases classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) p ctorsAs pfvs
            keys with
        | error u => cases u; rfl
        | ok _ => rfl

end natOps

theorem classCountAtFO_eq (t : Nat) :
    ∀ Ms : List (TargetMajor md),
      classCountAtFO t Ms = (Ms.filter (·.member == some t)).length
  | [] => rfl
  | M :: Ms => by
    rw [classCountAtFO, List.filter_cons]
    cases M.member with
    | none => simp [classCountAtFO_eq t Ms]
    | some u =>
      dsimp only
      rw [natBeq_eq_beq, classCountAtFO_eq t Ms]
      by_cases h : u = t <;> simp [h]

theorem classOnePerMemberFO_eq (Ms : List (TargetMajor md)) :
    ∀ s n, classOnePerMemberFO Ms s n =
      (List.range' s n).all (fun t => (Ms.filter (·.member == some t)).length == 1)
  | _, 0 => rfl
  | s, n + 1 => by
    rw [classOnePerMemberFO, List.range'_succ, List.all_cons, natBeq_eq_beq, classCountAtFO_eq,
      classOnePerMemberFO_eq Ms (s + 1) n]

theorem checkBlockClassesFO_eq (natOps : Bool) (env₁ : Env md) (p : BlockShape md)
    (params : List (Expr md)) (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    checkBlockClassesFO (mkTrieOfEnv env₁) p params ctorsAs natOps =
      checkBlockClasses (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) env₁ p params
        ctorsAs := by
  unfold checkBlockClassesFO checkBlockClasses
  rw [memberNamesFO_eq, classReadFO_eq (mkTrieOfEnv_agree env₁), unwrapOr_bind_silent]
  cases classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs with
  | none => rfl
  | some rd =>
    simp only
    rw [classKeysOfSlotsFO_eq, classKeysFO_eq, silentM_bind_eq]
    cases rd.classes.mapM
        (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env₁ p.nP params) with
    | error u => cases u; rfl
    | ok keys =>
      dsimp only
      rw [classMajorsFO_eq, silentM_bind_eq]
      cases classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) p ctorsAs
          params keys with
      | error u => cases u; rfl
      | ok Ms =>
        dsimp only
        rw [classOnePerMemberFO_eq, ← List.range_eq_range']
        unfold BlockShape.k
        cases (List.range p.members.length).all
            (fun t => (Ms.filter (·.member == some t)).length == 1) with
        | false => rfl
        | true => rfl

end Ix.Kernel.BlockFast
