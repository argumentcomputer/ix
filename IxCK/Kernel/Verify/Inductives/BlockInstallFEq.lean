module

public import IxCK.Kernel.Inductives.BlockInstallF
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Verify.CheckerF
public import IxCK.Kernel.Verify.FastOps

public section

/-!
# The uniform installer's index twins agree with its stages

Every `F` stage of `IxCK/Kernel/Inductives/BlockInstallF.lean`, run at
`mkFEnv env`, is the pure stage of `BlockInstall.lean`/`BlockTail.lean` at
`env`.  The stages that only read the environment are equal outright; the
stages that extend it return `mkFEnv` of the pure stage's environment
(`checkBlockIndsF_eq`, `checkBlockTablesF_eq`, and the conses; the rule-less
recursors' cons is `consBlockRecsBareF_mkFEnv`, `RecStage.lean`).

The constructor stage reads its field sorts and parameter pins through the
array forms `checkStructFieldSortsIFA`/`checkStructDomsAtFA` where the pure
stage uses the list forms; `checkStructFieldSortsIFA_eq` and
`checkStructDomsAtFA_eq` identify them.

The extending stages are stated over any lawful monad in which a thrown error
absorbs the rest of the program (`hth`), as it does at the executed monad
`CheckM md` (by `rfl`).
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## The conses -/

/-- `consBlockIndsF` at `mkFEnv` is `mkFEnv` of `consBlockInds`. -/
theorem consBlockIndsF_mkFEnv (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvs : List (ConstantVal md)) (i : Nat) (env : Env md),
      consBlockIndsF p₁ isRec cvs i (mkFEnv env) = mkFEnv (consBlockInds p₁ isRec cvs i env)
  | [], _, _ => rfl
  | cv :: rest, i, env => by
    simp only [consBlockIndsF, consBlockInds, push_mkFEnv,
      consBlockIndsF_mkFEnv p₁ isRec rest (i + 1)]

/-- `consBlockCtorsF` at `mkFEnv` is `mkFEnv` of `consBlockCtors`. -/
theorem consBlockCtorsF_mkFEnv (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (env : Env md),
      consBlockCtorsF nP css (mkFEnv env) = mkFEnv (consBlockCtors nP css env)
  | [], _ => rfl
  | cs :: rest, env => by
    simp only [consBlockCtorsF, consBlockCtors, consSumCtorsF_mkFEnv,
      consBlockCtorsF_mkFEnv nP rest]

/-- `consBlockRecsF` at `mkFEnv` is `mkFEnv` of `consBlockRecs`. -/
theorem consBlockRecsF_mkFEnv (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (nP : Nat) :
    ∀ (m : Nat) (rs : List (ConstantVal md × List (Expr md) × Nat × List (ConstantVal md × Nat)))
      (env : Env md),
      consBlockRecsF find? p nP m rs (mkFEnv env) = mkFEnv (consBlockRecs find? p nP m rs env)
  | _, [], _ => rfl
  | m, (cvRa, rhss, nIdx, ctorsA) :: rest, env => by
    simp only [consBlockRecsF, consBlockRecs, push_mkFEnv,
      consBlockRecsF_mkFEnv find? p nP (m + 1) rest]

section Mirrors

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-! ## The stages that only read the environment -/

/-- `checkSumTeleF` at `mkFEnv` is `checkSumTele`, at any monad. -/
theorem checkSumTeleF_mkFEnv (ops : CheckerOps md m) (env : Env md) (cv : ConstantVal md)
    (n : Nat) (cvTa₀ : ConstantVal md) :
    checkSumTeleF ops (mkFEnv env) cv n cvTa₀ = checkSumTele ops env cv n cvTa₀ := by
  unfold checkSumTeleF checkSumTele
  cases hst : cvTa₀.type.stripPis n with
  | none => simp only [checkConstantValF_eq, mkFEnv_env]
  | some q =>
    obtain ⟨bs, body⟩ := q
    cases body <;> simp only [checkConstantValF_eq, mkFEnv_env]

theorem checkBlockTeleF_eq (ops : CheckerOps md m) (env : Env md) (nP : Nat)
    (ms : MemberShape md) :
    checkBlockTeleF ops (mkFEnv env) nP ms = checkBlockTele ops env nP ms := by
  simp only [checkBlockTeleF, checkBlockTele, checkConstantValF_eq, checkSumTeleF_mkFEnv]

theorem checkBlockTelesF_eq (ops : CheckerOps md m) (env : Env md) (nP : Nat) :
    ∀ (mss : List (MemberShape md)),
      checkBlockTelesF ops (mkFEnv env) nP mss = checkBlockTeles ops env nP mss
  | [] => rfl
  | ms :: rest => by
    simp only [checkBlockTelesF, checkBlockTeles, checkBlockTeleF_eq,
      checkBlockTelesF_eq ops env nP rest]

theorem checkBlockDomsAtF_eq (ops : CheckerOps md m) (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ (j : Nat),
      checkBlockDomsAtF ops (mkFEnv env) off fvs doms j = checkBlockDomsAt ops env off fvs doms j
  | 0 => rfl
  | j + 1 => by
    simp only [checkBlockDomsAtF, checkBlockDomsAt, mkFEnv_env,
      checkBlockDomsAtF_eq ops env off fvs doms j]

theorem checkBlockAgreeF_eq (ops : CheckerOps md m) (env : Env md) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ (cvs : List (ConstantVal md × Level)),
      checkBlockAgreeF ops (mkFEnv env) nP cvTa0 s0 cvs = checkBlockAgree ops env nP cvTa0 s0 cvs
  | [] => rfl
  | (cvTa, s) :: rest => by
    simp only [checkBlockAgreeF, checkBlockAgree, checkBlockDomsAtF_eq,
      checkBlockAgreeF_eq ops env nP cvTa0 s0 rest]

/-- **The constructor stage through the index is `checkDeclCtor`.** -/
theorem checkDeclCtorF_eq (ops : CheckerOps md m) (env₀ env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    checkDeclCtorF ops (mkFEnv env₀) (mkFEnv env) T lps nP nIdx resSort isProp large cvC nF cvTa
      = checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa := by
  simp only [checkDeclCtorF, checkDeclCtor, checkConstantValF_eq,
    checkStructDomsAtFA_eq, checkStructDomsAtF_eq, openPisAtFvarsF_eq,
    checkStructFieldSortsIFA_eq, checkStructFieldSortsIF_eq, constsResolveF_eq]

theorem checkDeclCtorsF_eq (ops : CheckerOps md m) (env₀ env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      checkDeclCtorsF ops (mkFEnv env₀) (mkFEnv env) T lps nP nIdx resSort isProp large cvTa cs
        = checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
  | [] => rfl
  | c :: cs => by
    simp only [checkDeclCtorsF, checkDeclCtors, checkDeclCtorF_eq,
      checkDeclCtorsF_eq ops env₀ env T lps nP nIdx resSort isProp large cvTa cs]

/-- **The block's constructor stage through the index is `checkBlockCtors`.** -/
theorem checkBlockCtorsF_eq (ops : CheckerOps md m) (env₀ env : Env md) (p : BlockShape md) :
    ∀ (xs : List (MemberShape md × ConstantVal md)),
      checkBlockCtorsF ops (mkFEnv env₀) (mkFEnv env) p xs = checkBlockCtors ops env₀ env p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    simp only [checkBlockCtorsF, checkBlockCtors, checkDeclCtorsF_eq,
      checkBlockCtorsF_eq ops env₀ env p rest]

theorem checkBlockIdxSortsF_eq (ops : CheckerOps md m) (env₁ : Env md) (p : BlockShape md) :
    ∀ (xs : List (MemberShape md × ConstantVal md)),
      checkBlockIdxSortsF ops (mkFEnv env₁) p xs = checkBlockIdxSorts ops env₁ p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    simp only [checkBlockIdxSortsF, checkBlockIdxSorts, checkStructFieldSortsIF_eq,
      checkBlockIdxSortsF_eq ops env₁ p rest]

/-! ## The stages that extend the environment -/

variable [LawfulMonad m]

/-- **The formers' stage through the index** returns `mkFEnv` of the pure
stage's environment, with the same formers and shape. -/
theorem checkBlockIndsF_eq (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e) (ops : CheckerOps md m) (env : Env md)
    (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsF ops (mkFEnv env) p isRec
      = checkBlockInds ops env p isRec >>= fun r => pure (mkFEnv r.1, r.2) := by
  unfold checkBlockIndsF checkBlockInds
  cases hm : p.members with
  | nil => simp only [hth]
  | cons ms0 rest =>
    dsimp only
    rw [checkBlockTeleF_eq, bind_assoc]
    refine bind_congr fun ⟨cvTa0, s0⟩ => ?_
    dsimp only
    rw [checkBlockTelesF_eq, bind_assoc]
    refine bind_congr fun cvs => ?_
    rw [checkBlockAgreeF_eq, bind_assoc]
    refine bind_congr fun _ => ?_
    rw [pure_bind, consBlockIndsF_mkFEnv]

/-- `checkStructProjTableF` at the plain walkers and `mkFEnv` returns `mkFEnv`
of `checkStructProjTable`'s environment, at any monad. -/
theorem checkStructProjTableF_mkFEnv (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e) (T C : Key md)
    (lps : List LevelParam) (nP nF : Nat) (rs : Level) (guards : List Level) (off : Nat)
    (cvCa : ConstantVal md) (env : Env md) :
    (checkStructProjTableF (m := m) .plain T C lps nP nF rs guards off cvCa (mkFEnv env))
      = checkStructProjTable (m := m) T C lps nP nF rs guards off cvCa env
          >>= fun e => pure (mkFEnv e) := by
  unfold checkStructProjTableF checkStructProjTable unwrapOr
  simp only [StructWalkers.plain, constsResolveF_eq, mkFEnv_find?, push_mkFEnv, bind_assoc]
  cases structProjBodies T nP nF cvCa.type with
  | none => simp only [hth]
  | some bodies =>
    simp only [pure_bind]
    repeat' (first | split | simp only [hth, pure_bind])

/-- **The projection tables through the index**, at the plain walkers,
return `mkFEnv` of `checkBlockTables`' environment. -/
theorem checkBlockTablesF_eq (hth : ∀ {α β : Type} (e : CheckError md) (k : α → m β), (throw e : m α) >>= k = throw e) (p : BlockShape md) :
    ∀ (xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level))
      (env : Env md),
      checkBlockTablesF (m := m) .plain p xs (mkFEnv env)
        = checkBlockTables (m := m) p xs env >>= fun e => pure (mkFEnv e)
  | [], _ => by simp only [checkBlockTablesF, checkBlockTables, pure_bind]
  | (ms, ctorsA, sortss, _) :: rest, env => by
    simp only [checkBlockTablesF, checkBlockTables, bind_assoc]
    split
    · split
      · rw [checkStructProjTableF_mkFEnv hth, bind_assoc]
        refine bind_congr fun e => ?_
        rw [pure_bind, checkBlockTablesF_eq hth p rest]
      · simp only [pure_bind, checkBlockTablesF_eq hth p rest]
    · simp only [pure_bind, checkBlockTablesF_eq hth p rest]

end Mirrors

end Ix.Kernel
