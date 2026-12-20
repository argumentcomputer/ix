module

public import IxCK.Kernel.Cached.UniformBlock
public import IxCK.Kernel.Verify.Cached.SimC
public import IxCK.Kernel.Verify.Inductives.BlockInstallFEq

import IxCK.Kernel.Verify.Cached.SimCEff
import IxCK.Kernel.Verify.ExceptBind

public section

/-! # The indexed uniform installer agrees with the declaration checker -/

namespace Ix.Kernel
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
variable (mode : CheckMode)

private theorem indexed_whnfLoop_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.whnfLoop r ⟨env.find?, env.findProj?⟩ = whnfLoop r env := by
  rfl'

private theorem indexed_lazyDeltaReduction_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.lazyDeltaReduction mode r ⟨env.find?, env.findProj?⟩ = lazyDeltaReduction mode r env := by
  rfl'

private theorem indexed_lazyDeltaProjReduction_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.lazyDeltaProjReduction mode r ⟨env.find?, env.findProj?⟩ = lazyDeltaProjReduction mode r env := by
  rfl'

private theorem indexed_whnfCoreBody_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.whnfCoreBody mode r ⟨env.find?, env.findProj?⟩ = whnfCoreBody mode r env := by
  rfl'

private theorem indexed_whnfBody_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.whnfBody r ⟨env.find?, env.findProj?⟩ = whnfBody r env := by
  unfold IndexedCore.whnfBody whnfBody
  rw [indexed_whnfLoop_eq]

private theorem indexed_inferBody_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.inferBody mode r ⟨env.find?, env.findProj?⟩ = inferBody mode r env := by
  rfl'

private theorem indexed_inferBodyIO_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.inferBodyIO mode r ⟨env.find?, env.findProj?⟩ = inferBodyIO mode r env := by
  rfl'

private theorem indexed_defeqBody_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.defeqBody mode r ⟨env.find?, env.findProj?⟩ = defeqBody mode r env := by
  funext depth a b
  unfold IndexedCore.defeqBody defeqBody
  simp only [IndexedCore.defeqProjPair, defeqProjPair,
    indexed_lazyDeltaReduction_eq, indexed_lazyDeltaProjReduction_eq]
  rfl'

private theorem indexed_annotateBody_eq (r : CoreFns md m) (env : Env md) :
    IndexedCore.annotateBody r ⟨env.find?, env.findProj?⟩ = annotateBody r env := by
  rfl'

/-- The two evaluators agree at every fuel, including exhaustion, in both
inference modes. The proof abstracts the loop budgets to avoid evaluating
the fixed fuel when comparing the definitions. -/
theorem indexed_coreKnot_eq {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (mode : CheckMode) (env : Env md) (wrap : CoreFns md m → CoreFns md m) :
    IndexedCore.coreKnot mode ⟨env.find?, env.findProj?⟩ wrap = coreKnot mode env wrap := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [IndexedCore.coreKnot, coreKnot, ih]
    simp only [indexed_whnfCoreBody_eq, indexed_whnfBody_eq, indexed_inferBody_eq,
      indexed_inferBodyIO_eq, indexed_defeqBody_eq, indexed_annotateBody_eq]

end Ix.Kernel

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {md : Mode}

private theorem pushAll_reverse (env : Env md) (cs : List (ConstantInfo md)) :
    FEnv.pushAll cs (mkFEnv env) = mkFEnv ⟨cs.reverse ++ env.consts⟩ := by
  induction cs generalizing env with
  | nil => rfl
  | cons c cs ih =>
    rw [FEnv.pushAll, push_mkFEnv, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem consBlockRecsT_append (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) (i : Nat)
    (rs : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md)
    (cs : List (ConstantInfo md)) :
    consBlockRecsT find? resolves p i rs ⟨env.consts ++ cs⟩ =
      ⟨(consBlockRecsT find? resolves p i rs env).consts ++ cs⟩ := by
  induction rs generalizing i env with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨cv, M, rhss⟩ := r
    simp only [consBlockRecsT]
    exact ih (i + 1) ⟨.recInfo cv (p.majorIdxAt i) (p.rulePrefixAt i)
      (tgtStoredRules find? resolves cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss) :: env.consts⟩

theorem pushBlockRecs_eq (env : Env md) (p : BlockShape md)
    (rs : List (ConstantVal md × TargetMajor md × List (Expr md))) :
    pushBlockRecs (mkFEnv env) p rs =
      mkFEnv (consBlockRecsT env.find? (·.constsResolve env) p 0 rs env) := by
  unfold pushBlockRecs
  rw [mkFEnv_find?_fun, constsResolveF_eq_fun, pushAll_reverse, List.reverse_reverse,
    ← consBlockRecsT_append]
  rfl

@[expose] def indexBlockPass (q : BlockPass md (Env md)) : BlockPass md (FEnv md) :=
  ⟨mkFEnv q.env₁, q.cvTas, q.p, q.ctorsAs, q.sortsss, q.kinds, q.nfs, q.params, q.rd, q.cls, q.tbl⟩

theorem forgetBlockIndex_index (q : BlockPass md (Env md)) :
    forgetBlockIndex (indexBlockPass q) = q := rfl

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m] [LawfulMonad m]

theorem checkBlockPassF_eq
    (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e)
    (ops : CheckerOps md m) (env : Env md) (p₀ : BlockParts md) (isRec : Bool) :
    checkBlockPassF ops (mkFEnv env) p₀ isRec =
      checkBlockPass ops env p₀ isRec >>= fun q => pure (indexBlockPass q) := by
  unfold checkBlockPassF checkBlockPass checkBlockPositivity
  simp only [checkBlockIndsF_eq hth, bind_assoc, pure_bind, checkBlockCtorsF_eq, mkFEnv_find?_fun,
    mkFEnv_env, indexBlockPass]

theorem checkBlockTailF_eq
    (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e)
    (ops : CheckerOps md m) (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) :
    checkBlockTailF ops block (indexBlockPass q) =
      checkBlockTail ops block q >>= fun env => pure (mkFEnv env) := by
  unfold checkBlockTailF checkBlockTail checkBlockRec
  simp only [indexBlockPass, checkBlockIdxSortsF_eq, consBlockCtorsF_mkFEnv,
    mkFEnv_find?_fun, constsResolveF_eq_fun, pushBlockRecs_eq, checkBlockTablesF_eq hth,
    bind_assoc, pure_bind]

theorem checkBlockF_eq
    (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e)
    (recs? : Option (BlockRecords md)) (ops : CheckerOps md m) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    checkBlockF recs? ops (mkFEnv env) block p₀ =
      checkBlock recs? ops env block p₀ >>= fun env' => pure (mkFEnv env') := by
  unfold checkBlockF checkBlock checkBlockGated
  simp only [checkBlockPassF_eq hth, checkBlockTailF_eq hth, bind_assoc, pure_bind,
    forgetBlockIndex_index, mkFEnv_env]
  split <;> simp only [bind_assoc, pure_bind]

private theorem installBasis_fold
    (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e)
    (cs : List (ConstantInfo md)) (env : Env md) :
    cs.foldlM (m := m) installBasisDeclF (mkFEnv env) =
      cs.foldlM installBasisDecl env >>= fun env' => pure (mkFEnv env') := by
  induction cs generalizing env with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldlM_cons, installBasisDeclF, installBasisDecl, mkFEnv_find?, bind_assoc,
      push_mkFEnv]
    split
    · simp only [pure_bind, ih]
    · simp only [hth]

theorem checkIndDeclUF_eq
    (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e)
    (mode : CheckMode) (ops : CheckerOps md m) (ev : Evidences md) (env : Env md)
    (block : List (ConstantInfo md)) (nP : Nat) (recs? : Option (BlockRecords md)) :
    checkIndDeclUF ops (mkFEnv env) block nP recs? =
      checkDeclU mode ops ev env (.indDecl block nP) recs? >>= fun env' => pure (mkFEnv env') := by
  unfold checkIndDeclUF checkDeclU
  simp only [mkFEnv_find?_fun, mkFEnv_env]
  cases (Declaration.indDecl block nP).anchorMismatch? with
  | some k => simp only [hth]
  | none =>
    rw [bind_assoc]
    apply bind_congr
    intro _
    cases basisPinHit block with
    | some kind =>
      unfold checkBasisDecl
      simp only [installBasis_fold hth]
      split
      · split
        · rfl
        · simp only [hth]
      · rfl
    | none =>
      dsimp only
      split
      · cases blockParts? nP block with
        | some p => exact checkBlockF_eq hth _ _ _ _ _
        | none =>
          unfold checkShapeless
          simp only [bind_assoc]
          apply bind_congr
          intro _
          cases block.head? <;> simp only [hth]
      · simp only [hth]

/-! ## Bounded comparisons refine the reference operation on success -/

private def Preserves {α : Type} (x y : CheckM md α) : Prop :=
  ∀ a, x = .ok a → y = .ok a

private theorem same {α : Type} {x : CheckM md α} : Preserves x x :=
  fun _ h => h

private theorem step {α β : Type} {x y : CheckM md α} {f g : α → CheckM md β}
    (h : Preserves x y) (k : ∀ a, Preserves (f a) (g a)) :
    Preserves (x >>= f) (y >>= g) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := exceptBind_ok hb
  rw [h a ha]
  exact k a b hb

private theorem fieldLevel_ok (mode : CheckMode) (core : CoreConfig) (u v : Level) :
    Preserves (checkFieldLevel (md := md) core u v) ((pureOps mode).leqLevel u v) := by
  intro b h
  unfold checkFieldLevel at h
  cases hr : isLeqLM (md := md) u v { core } with
  | error e => rw [hr] at h; cases h
  | ok p =>
    obtain ⟨b', s⟩ := p
    rw [hr] at h
    cases h
    have hle := (isLeqLM_eff (CSOK.ofCore (mode := mode) Env.empty core) u v b' s hr).2
    change liftFueled "level comparison" (Level.leq u v) = _
    rw [hle]
    rfl

section Fields

variable (ops : CheckerOps md (CheckM md)) (leq : Level → Level → CheckM md Bool)
  (ok : ∀ u v b, leq u v = .ok b → ops.leqLevel u v = .ok b)

include ok in
private theorem fieldSorts (fe : FEnv md) (prop large : Bool) (s : Level)
    (nP : Nat) (xs : Array (Expr md)) (is : List (Expr md)) (n : Nat) :
    Preserves (checkStructFieldSortsIFA { ops with leqLevel := leq } fe prop large s nP xs is n)
      (checkStructFieldSortsIFA ops fe prop large s nP xs is n) := by
  induction n with
  | zero => exact same
  | succ n ih =>
    unfold checkStructFieldSortsIFA
    refine step same fun fv => step same fun ty => step same fun u => ?_
    split
    · refine step (ok u s) fun b => ?_
      split
      · exact step ih fun _ => same
      · exact fun _ h => nomatch h
    · split
      · split
        · exact step ih fun _ => same
        · exact fun _ h => nomatch h
      · exact step ih fun _ => same

include ok in
private theorem fieldSortsI (env : Env md) (prop large : Bool) (s : Level)
    (nP : Nat) (xs is : List (Expr md)) (n : Nat) :
    Preserves (checkStructFieldSortsI { ops with leqLevel := leq } env prop large s nP xs is n)
      (checkStructFieldSortsI ops env prop large s nP xs is n) := by
  simpa only [checkStructFieldSortsIFA_eq, checkStructFieldSortsIF_eq] using
    fieldSorts ops leq ok (mkFEnv env) prop large s nP xs.toArray is n

private theorem domains (fe : FEnv md) (off : Nat) (xs ys : Array (Expr md)) (n : Nat) :
    checkStructDomsAtFA { ops with leqLevel := leq } fe off xs ys n =
      checkStructDomsAtFA ops fe off xs ys n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [checkStructDomsAtFA, ih]

include ok in
private theorem ctor (fe : FEnv md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (s : Level) (prop large : Bool) (cv : ConstantVal md) (nF : Nat) (cvT : ConstantVal md) :
    Preserves (checkDeclCtorF { ops with leqLevel := leq } fe fe T lps nP nIdx s prop large cv nF cvT)
      (checkDeclCtorF ops fe fe T lps nP nIdx s prop large cv nF cvT) := by
  unfold checkDeclCtorF
  simp only [domains]
  refine step same fun _ => step same fun _ => ?_
  split
  · refine step same fun _ => step same fun _ => step same fun _ => step same fun _ => ?_
    split
    · split
      · split
        · exact step (fieldSorts ops leq ok _ _ _ _ _ _ _ _) fun _ => same
        · exact fun _ h => nomatch h
      · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h

include ok in
private theorem ctors (fe : FEnv md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (s : Level) (prop large : Bool) (cvT : ConstantVal md) (cs : List (ConstantVal md × Nat)) :
    Preserves (checkDeclCtorsF {ops with leqLevel := leq} fe fe T lps nP nIdx s prop large cvT cs)
      (checkDeclCtorsF ops fe fe T lps nP nIdx s prop large cvT cs) := by
  induction cs with
  | nil => exact same
  | cons c cs ih =>
    unfold checkDeclCtorsF
    exact step (ctor ops leq ok _ _ _ _ _ _ _ _ _ _ _) fun _ => step ih fun _ => same

include ok in
private theorem blockCtors (fe : FEnv md) (p : BlockShape md)
    (ms : List (MemberShape md × ConstantVal md)) :
    Preserves (checkBlockCtorsF {ops with leqLevel := leq} fe fe p ms)
      (checkBlockCtorsF ops fe fe p ms) := by
  induction ms with
  | nil => exact same
  | cons mc ms ih =>
    obtain ⟨m, cvT⟩ := mc
    unfold checkBlockCtorsF
    exact step (ctors ops leq ok _ _ _ _ _ _ _ _ _ _) fun _ => step ih fun _ => same

include ok in
private theorem absSorts (env : Env md) (ctx : NestCtx md)
    (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)) :
    Preserves (checkAbsCtorSorts {ops with leqLevel := leq} env ctx cs os)
      (checkAbsCtorSorts ops env ctx cs os) := by
  induction cs generalizing os with
  | nil => cases os <;> exact same
  | cons c cs ih =>
    cases os with
    | nil => exact same
    | cons o os =>
      unfold checkAbsCtorSorts
      split
      · exact step same fun _ => step (fieldSortsI ops leq ok _ _ _ _ _ _ _ _) fun _ => ih os
      · exact fun _ h => nomatch h

include ok in
private theorem absAll (env : Env md) (ctx : NestCtx md) (css : List (List (ConstantVal md × Nat)))
    (oss : List (List (List NestFieldKind × Expr md))) :
    Preserves (checkAbsCtorSortsAll {ops with leqLevel := leq} env ctx css oss)
      (checkAbsCtorSortsAll ops env ctx css oss) := by
  induction css generalizing oss with
  | nil => cases oss <;> exact same
  | cons cs css ih =>
    cases oss with
    | nil => exact same
    | cons os oss =>
      unfold checkAbsCtorSortsAll
      exact step (absSorts ops leq ok _ _ _ _) fun _ => ih oss

include ok in
private theorem pass (fe : FEnv md) (p : BlockParts md) (isRec : Bool) :
    Preserves (checkBlockPassF ops fe p isRec leq) (checkBlockPassF ops fe p isRec) := by
  unfold checkBlockPassF
  refine step same fun _ => step (blockCtors ops leq ok _ _ _) fun _ => ?_
  refine step same fun _ => step same fun _ => step same fun _ => step same fun _ =>
    step same fun _ => ?_
  exact step (absAll ops leq ok _ _ _ _) fun _ => same

include ok in
private theorem block (recs? : Option (BlockRecords md)) (fe : FEnv md)
    (cs : List (ConstantInfo md)) (p : BlockParts md) :
    Preserves (checkBlockF recs? ops fe cs p leq) (checkBlockF recs? ops fe cs p) := by
  unfold checkBlockF
  split
  · exact step same fun _ => step same fun _ => step (pass ops leq ok _ _ _) fun _ => same
  · exact fun _ h => nomatch h

include ok in
private theorem indDecl (fe : FEnv md) (cs : List (ConstantInfo md)) (nP : Nat)
    (recs? : Option (BlockRecords md)) :
    Preserves (checkIndDeclUF ops fe cs nP recs? leq) (checkIndDeclUF ops fe cs nP recs?) := by
  unfold checkIndDeclUF
  dsimp only
  cases (Declaration.indDecl cs nP).anchorMismatch? with
  | some k => exact fun _ h => nomatch h
  | none =>
    refine step same fun _ => ?_
    cases basisPinHit cs with
    | some kind => exact same
    | none =>
      dsimp only
      split
      · cases blockParts? nP cs with
        | some p => exact block ops leq ok recs? fe cs p
        | none => exact same
      · exact same

end Fields

theorem findPrefix?_eq (base : Env md) (key : Key md) (cs : List (ConstantInfo md)) :
    findPrefix? (mkFEnv base) key cs = cs.find? (·.name == key) := by
  induction cs with
  | nil => rfl
  | cons ci cs ih =>
    rw [findPrefix?]
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      have he : ci :: cs = base.consts := @of_decide_eq_true _
        (withPtrEqDecEq (ci :: cs) (mkFEnv base).env.consts (fun _ => inferInstance))
        h.2
      rw [mkFEnv_find?, he]
      rfl
    · rw [List.find?_cons, ih]
      cases ci.name == key <;> rfl

theorem indexedView_eq (base env : Env md) :
    indexedView (mkFEnv base) env = ⟨env.find?, env.findProj?⟩ := by
  simp only [indexedView, findPrefix?_eq]
  rfl

theorem indexedFns_eq (mode : CheckMode) (base : Env md) :
    indexedFns mode (mkFEnv base) = fun env => pureFns mode env checkFuel := by
  funext env
  rw [indexedFns, indexedView_eq, indexed_coreKnot_eq]
  rfl

theorem indexedOps_eq (mode : CheckMode) (base : Env md) :
    indexedOps mode (mkFEnv base) = pureOps mode := by
  unfold indexedOps
  rw [indexedFns_eq]
  rfl

theorem checkIndDeclUFC_run (mode : CheckMode) (ev : Evidences md)
    {env : Env md} {block : List (ConstantInfo md)} {nP : Nat} {recs? : Option (BlockRecords md)}
    {s s' : CState md} {fe' : FEnv md}
    (h : checkIndDeclUFC mode (mkFEnv env) block nP recs? s = .ok (fe', s')) :
    CSOKF s' ∧ fe' = mkFEnv fe'.env ∧
      checkDeclU mode (fueledOps mode checkFuel) ev env (.indDecl block nP) recs? = .ok fe'.env := by
  unfold checkIndDeclUFC at h
  dsimp only at h
  rw [indexedOps_eq] at h
  cases hb : checkIndDeclUF (pureOps mode) (mkFEnv env) block nP recs?
      (checkFieldLevel s.reset.core) with
  | error e => rw [hb] at h; cases h
  | ok result =>
    rw [hb] at h
    cases h
    have hs := indDecl (pureOps mode) (checkFieldLevel s.reset.core)
      (fieldLevel_ok mode s.reset.core) (mkFEnv env) block nP recs? fe' hb
    rw [checkIndDeclUF_eq (fun _ _ => rfl) mode _ ev] at hs
    cases hr : checkDeclU mode (pureOps mode) ev env (.indDecl block nP) recs? with
    | error e => rw [hr] at hs; cases hs
    | ok env' =>
      rw [hr] at hs
      cases hs
      exact ⟨CSOKF.reset s, rfl, hr⟩

end Ix.Kernel.Cached
