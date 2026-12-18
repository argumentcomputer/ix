module

public import IxCK.Kernel.Inductives.BlockTail
import IxCK.Kernel.Verify.CheckerF

public section

/-!
# The index mirror of the uniform inductive installer (`BlockMirror`)

Agreement between the `FEnv`-indexed stages (`Inductives/BlockInstallF.lean`,
`Inductives/BlockTail.lean`) and the pure `Env` stages
(`Inductives/BlockInstall.lean`, `Inductives/BlockTail.lean`) at canonical
indices `mkFEnv env`:

* Pure environment-extending stages (`consBlockIndsF`, `consBlockCtorsF`,
  `FEnv.pushAll ∘ blockRecInfosT`): unconditional equalities with `mkFEnv`.
* Non-extending monadic stages (`checkSumTeleF`, `checkBlockTeleF`,
  `checkBlockTelesF`, `checkBlockDomsAtF`, `checkBlockAgreeF`,
  `checkBlockFieldSortsF`, `checkBlockCtorF`, `checkBlockMemberCtorsF`,
  `checkBlockCtorsF`, `checkBlockIdxSortsF`): plain equalities for any
  `[Monad m] [MonadExcept (CheckError md) m]`.
* Extending monadic stages (`checkBlockIndsF`, `checkBlockPassF`,
  `checkStructProjTableF`, `checkBlockTablesF`, `checkBlockTailS`,
  `checkBlockF`): `*_mkFEnv_gen` for any `[Monad m] [LawfulMonad m]
  [MonadExcept (CheckError md) m]` whose `throw` absorbs bind (`throw e >>= f = throw e`),
  and `*_mkFEnv` specialized at `m := CheckM md` (where `throw` absorption is `rfl`).
-/

namespace Ix.Kernel

/-! ## Pure environment-extending mirrors -/

/-- Consing the block's type formers through the index is `mkFEnv` of the pure
cons. -/
theorem consBlockIndsF_mkFEnv (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (env : Env md),
      consBlockIndsF p₁ isRec cvTas i (mkFEnv env) =
        mkFEnv (consBlockInds p₁ isRec cvTas i env)
  | [], _, _ => rfl
  | cvTa :: rest, i, env => by
    simp only [consBlockIndsF, consBlockInds, push_mkFEnv]
    exact consBlockIndsF_mkFEnv p₁ isRec rest (i + 1) _

/-- Consing the block's constructors through the index is `mkFEnv` of the pure
cons. -/
theorem consBlockCtorsF_mkFEnv (nP : Nat) :
    ∀ (ctorsAs : List (List (ConstantVal md × Nat))) (env : Env md),
      consBlockCtorsF nP ctorsAs (mkFEnv env) =
        mkFEnv (consBlockCtors nP ctorsAs env)
  | [], _ => rfl
  | ctorsA :: rest, env => by
    simp only [consBlockCtorsF, consBlockCtors, consSumCtorsF_mkFEnv]
    exact consBlockCtorsF_mkFEnv nP rest _

/-- Pushing the generated recursor records via `FEnv.pushAll ∘ blockRecInfosT`
is `mkFEnv` of `consBlockRecsT`. -/
theorem pushAll_blockRecInfosT_mkFEnv (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      FEnv.pushAll (blockRecInfosT find? resolves p m out) (mkFEnv env) =
        mkFEnv (consBlockRecsT find? resolves p m out env)
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, env => by
    simp only [blockRecInfosT, FEnv.pushAll, consBlockRecsT, push_mkFEnv]
    exact pushAll_blockRecInfosT_mkFEnv find? resolves p (m + 1) rest _

/-- `pushAll_blockRecInfosT_mkFEnv` at the canonical index's lookup and
`StructWalkers.plain`'s constant-resolution walk. -/
theorem pushAll_blockRecInfosT_plain_mkFEnv (p : BlockShape md) (m : Nat)
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md) :
    FEnv.pushAll (blockRecInfosT (mkFEnv env).find? (StructWalkers.plain.resolve (mkFEnv env)) p m out)
        (mkFEnv env) =
      mkFEnv (consBlockRecsT env.find? (·.constsResolve env) p m out env) := by
  rw [mkFEnv_find?_fun]
  have hres : StructWalkers.plain.resolve (mkFEnv env) = (·.constsResolve env) :=
    funext (constsResolveF_eq env)
  rw [hres]
  exact pushAll_blockRecInfosT_mkFEnv env.find? (·.constsResolve env) p m out env

/-! ## Non-extending monadic stage mirrors -/

section NonExtending

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

theorem checkSumTeleF_eq (ops : (CheckerOps md) m) (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    checkSumTeleF ops (mkFEnv env) cv n cvTa₀ = checkSumTele ops env cv n cvTa₀ := by
  unfold checkSumTeleF checkSumTele
  cases hst : cvTa₀.type.stripPis n with
  | none => simp only [checkConstantValF_eq, mkFEnv_env]
  | some q =>
    obtain ⟨bs, body⟩ := q
    cases body <;> simp only [checkConstantValF_eq, mkFEnv_env]

theorem checkBlockTeleF_eq (ops : (CheckerOps md) m) (env : Env md) (nP : Nat)
    (ms : MemberShape md) :
    checkBlockTeleF ops (mkFEnv env) nP ms = checkBlockTele ops env nP ms := by
  simp only [checkBlockTeleF, checkBlockTele, checkConstantValF_eq, checkSumTeleF_eq]

theorem checkBlockTelesF_eq (ops : (CheckerOps md) m) (env : Env md) (nP : Nat) :
    ∀ (ms : List (MemberShape md)),
      checkBlockTelesF ops (mkFEnv env) nP ms = checkBlockTeles ops env nP ms
  | [] => rfl
  | ms :: rest => by
    simp only [checkBlockTelesF, checkBlockTeles, checkBlockTeleF_eq,
      checkBlockTelesF_eq ops env nP rest]

theorem checkBlockDomsAtF_eq (ops : (CheckerOps md) m) (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ (j : Nat),
      checkBlockDomsAtF ops (mkFEnv env) off fvs doms j =
        checkBlockDomsAt ops env off fvs doms j
  | 0 => rfl
  | j + 1 => by
    simp only [checkBlockDomsAtF, checkBlockDomsAt, mkFEnv_env,
      checkBlockDomsAtF_eq ops env off fvs doms j]

theorem checkBlockAgreeF_eq (ops : (CheckerOps md) m) (env : Env md) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ (cvs : List (ConstantVal md × Level)),
      checkBlockAgreeF ops (mkFEnv env) nP cvTa0 s0 cvs =
        checkBlockAgree ops env nP cvTa0 s0 cvs
  | [] => rfl
  | (cvTa, s) :: rest => by
    simp only [checkBlockAgreeF, checkBlockAgree, checkBlockDomsAtF_eq,
      checkBlockAgreeF_eq ops env nP cvTa0 s0 rest]

theorem checkBlockFieldSortsF_eq (ops : (CheckerOps md) m) (env : Env md) (isProp : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ (j : Nat),
      checkBlockFieldSortsF ops (mkFEnv env) isProp s nP fvs idxArgs j =
        checkBlockFieldSorts ops env isProp s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    simp only [checkBlockFieldSortsF, checkBlockFieldSorts, mkFEnv_env,
      checkBlockFieldSortsF_eq ops env isProp s nP fvs idxArgs j]

theorem checkBlockCtorF_eq (ops : (CheckerOps md) m) (env₀ env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) :
    checkBlockCtorF ops StructWalkers.plain (mkFEnv env₀) (mkFEnv env₁) p ms cvTa cvC nF =
      checkBlockCtor ops env₀ env₁ p ms cvTa cvC nF := by
  simp only [checkBlockCtorF, checkBlockCtor, checkConstantValF_eq, checkStructDomsAtF_eq,
    StructWalkers.plain, constsResolveF_eq, checkBlockFieldSortsF_eq]

theorem checkBlockMemberCtorsF_eq (ops : (CheckerOps md) m) (env₀ env₁ : Env md)
    (p : BlockShape md) (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      checkBlockMemberCtorsF ops StructWalkers.plain (mkFEnv env₀) (mkFEnv env₁) p ms cvTa cs =
        checkBlockMemberCtors ops env₀ env₁ p ms cvTa cs
  | [] => rfl
  | c :: cs => by
    simp only [checkBlockMemberCtorsF, checkBlockMemberCtors, checkBlockCtorF_eq,
      checkBlockMemberCtorsF_eq ops env₀ env₁ p ms cvTa cs]

theorem checkBlockCtorsF_eq (ops : (CheckerOps md) m) (env₀ env₁ : Env md) (p : BlockShape md) :
    ∀ (l : List (MemberShape md × ConstantVal md)),
      checkBlockCtorsF ops StructWalkers.plain (mkFEnv env₀) (mkFEnv env₁) p l =
        checkBlockCtors ops env₀ env₁ p l
  | [] => rfl
  | (ms, cvTa) :: rest => by
    simp only [checkBlockCtorsF, checkBlockCtors, checkBlockMemberCtorsF_eq,
      checkBlockCtorsF_eq ops env₀ env₁ p rest]

theorem checkBlockIdxSortsF_eq (ops : (CheckerOps md) m) (env₁ : Env md) (p : BlockShape md) :
    ∀ (l : List (MemberShape md × ConstantVal md)),
      checkBlockIdxSortsF ops (mkFEnv env₁) p l = checkBlockIdxSorts ops env₁ p l
  | [] => rfl
  | (ms, cvTa) :: rest => by
    simp only [checkBlockIdxSortsF, checkBlockIdxSorts, checkStructFieldSortsIF_eq,
      checkBlockIdxSortsF_eq ops env₁ p rest]

end NonExtending

/-! ## Extending monadic stage mirrors (generic over lawful throw-absorbing monads) -/

private theorem ite_bind_m {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (a b : m α) (f : α → m β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

section ExtendingGen

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]

theorem checkBlockIndsF_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (ops : (CheckerOps md) m) (env : Env md) (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsF ops (mkFEnv env) p isRec =
      checkBlockInds ops env p isRec >>= fun q => pure (mkFEnv q.1, q.2) := by
  unfold checkBlockIndsF checkBlockInds
  cases p.members with
  | nil => rw [hthrow]
  | cons ms0 rest =>
    simp only [checkBlockTeleF_eq, checkBlockTelesF_eq, checkBlockAgreeF_eq,
      consBlockIndsF_mkFEnv, bind_assoc, pure_bind]

theorem checkBlockPassF_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (ops : (CheckerOps md) m) (env : Env md) (p₀ : BlockParts md) (isRec : Bool) :
    checkBlockPassF ops StructWalkers.plain (mkFEnv env) p₀ isRec =
      checkBlockPass ops env p₀ isRec >>= fun q => pure { q with env₁ := mkFEnv q.env₁ } := by
  unfold checkBlockPassF checkBlockPass
  rw [checkBlockIndsF_mkFEnv_gen hthrow]
  simp only [bind_assoc, pure_bind, checkBlockCtorsF_eq, mkFEnv_find?_fun, mkFEnv_env]

theorem checkStructProjTableF_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (T C : Key md) (lps : List LevelParam) (nP nF : Nat) (resSort : Level)
    (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    checkStructProjTableF (m := m) StructWalkers.plain T C lps nP nF resSort guards off cvCa
        (mkFEnv env) =
      checkStructProjTable (m := m) T C lps nP nF resSort guards off cvCa env >>=
        fun e => pure (mkFEnv e) := by
  unfold checkStructProjTableF checkStructProjTable
  simp only [StructWalkers.plain, constsResolveF_eq, mkFEnv_find?, push_mkFEnv]
  cases structProjBodies T nP nF cvCa.type with
  | none => simp only [unwrapOr, hthrow]
  | some bodies =>
    simp only [unwrapOr, pure_bind, ite_bind_m, hthrow]

theorem checkBlockTablesF_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))) (env : Env md),
      checkBlockTablesF (m := m) StructWalkers.plain p l (mkFEnv env) =
        checkBlockTables (m := m) p l env >>= fun e => pure (mkFEnv e)
  | [], env => by simp only [checkBlockTablesF, checkBlockTables, pure_bind]
  | (ms, ctorsA, sortss) :: rest, env => by
    unfold checkBlockTablesF checkBlockTables
    match ctorsA, sortss with
    | [cA], [sorts] =>
      by_cases hidx : (ms.nIdx == 0) = true
      · simp only [hidx, ↓reduceIte, checkStructProjTableF_mkFEnv_gen hthrow,
          bind_assoc, pure_bind, checkBlockTablesF_mkFEnv_gen hthrow p rest]
      · simp only [hidx, Bool.false_eq_true, ↓reduceIte, pure_bind,
          checkBlockTablesF_mkFEnv_gen hthrow p rest]
    | [], _ =>
      simp only [pure_bind, checkBlockTablesF_mkFEnv_gen hthrow p rest]
    | _ :: _ :: _, _ =>
      simp only [pure_bind, checkBlockTablesF_mkFEnv_gen hthrow p rest]
    | [_], [] =>
      simp only [pure_bind, checkBlockTablesF_mkFEnv_gen hthrow p rest]
    | [_], _ :: _ :: _ =>
      simp only [pure_bind, checkBlockTablesF_mkFEnv_gen hthrow p rest]

theorem checkBlockTailS_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (ops : (CheckerOps md) m) (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) :
    checkBlockTailS (ShadowOps.ofOps ops) block { q with env₁ := mkFEnv q.env₁ } =
      checkBlockTail ops block q >>= fun e => pure (mkFEnv e) := by
  unfold checkBlockTailS checkBlockTail checkBlockRec
  simp only [ShadowOps.ofOps, checkBlockIdxSortsF_eq, consBlockCtorsF_mkFEnv,
    pushAll_blockRecInfosT_plain_mkFEnv, checkBlockTablesF_mkFEnv_gen hthrow,
    bind_assoc, pure_bind]

/-- **The uniform installer through the index**, generically for any lawful
monad whose `throw` absorbs bind (`throw e >>= f = throw e`). -/
theorem checkBlockF_mkFEnv_gen
    (hthrow : ∀ {α β : Type} (e : CheckError md) (f : α → m β), (throw e : m α) >>= f = throw e)
    (ops : (CheckerOps md) m) (env : Env md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) :
    checkBlockF ops (mkFEnv env) block p₀ =
      checkBlock ops env block p₀ >>= fun e => pure (mkFEnv e) := by
  unfold checkBlockF checkBlock
  simp only [bind_assoc, ite_bind_m, pure_bind, hthrow,
    checkBlockPassF_mkFEnv_gen hthrow, checkBlockTailS_mkFEnv_gen hthrow]

end ExtendingGen

/-! ## Specializations at `CheckM md` -/

section CheckMSpec

theorem checkBlockIndsF_mkFEnv (ops : (CheckerOps md) (CheckM md)) (env : Env md)
    (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsF ops (mkFEnv env) p isRec =
      checkBlockInds ops env p isRec >>= fun q => pure (mkFEnv q.1, q.2) :=
  checkBlockIndsF_mkFEnv_gen (fun _ _ => rfl) ops env p isRec

theorem checkBlockPassF_mkFEnv (ops : (CheckerOps md) (CheckM md)) (env : Env md)
    (p₀ : BlockParts md) (isRec : Bool) :
    checkBlockPassF ops StructWalkers.plain (mkFEnv env) p₀ isRec =
      checkBlockPass ops env p₀ isRec >>= fun q => pure { q with env₁ := mkFEnv q.env₁ } :=
  checkBlockPassF_mkFEnv_gen (fun _ _ => rfl) ops env p₀ isRec

theorem checkStructProjTableF_mkFEnv (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    checkStructProjTableF (m := CheckM md) StructWalkers.plain T C lps nP nF resSort guards off cvCa
        (mkFEnv env) =
      checkStructProjTable (m := CheckM md) T C lps nP nF resSort guards off cvCa env >>=
        fun e => pure (mkFEnv e) :=
  checkStructProjTableF_mkFEnv_gen (fun _ _ => rfl) T C lps nP nF resSort guards off cvCa env

theorem checkBlockTablesF_mkFEnv (p : BlockShape md)
    (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))) (env : Env md) :
    checkBlockTablesF (m := CheckM md) StructWalkers.plain p l (mkFEnv env) =
      checkBlockTables (m := CheckM md) p l env >>= fun e => pure (mkFEnv e) :=
  checkBlockTablesF_mkFEnv_gen (fun _ _ => rfl) p l env

theorem checkBlockTailS_mkFEnv (ops : (CheckerOps md) (CheckM md))
    (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) :
    checkBlockTailS (ShadowOps.ofOps ops) block { q with env₁ := mkFEnv q.env₁ } =
      checkBlockTail ops block q >>= fun e => pure (mkFEnv e) :=
  checkBlockTailS_mkFEnv_gen (fun _ _ => rfl) ops block q

/-- **The uniform installer through the index**, at `CheckM md`. -/
theorem checkBlockF_mkFEnv (ops : (CheckerOps md) (CheckM md)) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    checkBlockF ops (mkFEnv env) block p₀ =
      checkBlock ops env block p₀ >>= fun e => pure (mkFEnv e) :=
  checkBlockF_mkFEnv_gen (fun _ _ => rfl) ops env block p₀

end CheckMSpec

end Ix.Kernel
