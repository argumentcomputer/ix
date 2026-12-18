module

public import IxCK.Kernel.Verify.BlockFastBase

public section

/-!
# The uniform installer's first-order copy: the formers, the constructors, the index sorts

Each first-order stage of `IxCK/Kernel/Checker/BlockFastInds.lean` equals the monadic stage of
`IxCK/Kernel/Inductives/BlockInstall.lean` at `fastOpsSilentNat natOps fastCheckFuel false`.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

section WithNatOps
variable (natOps : Bool)

theorem checkBlockTeleFO_eq (env : Env md) (nP : Nat) (ms : MemberShape md) :
    checkBlockTeleFO (mkTrieOfEnv env) nP ms natOps =
      checkBlockTele (fastOpsSilentNat natOps fastCheckFuel false) env nP ms := by
  unfold checkBlockTeleFO checkBlockTele
  rw [silentM_bind_eq, ← checkConstantValFast_eq natOps]
  cases checkConstantValFast (mkTrieOfEnv env) ms.cvT natOps with
  | error u => cases u; rfl
  | ok cvTa₀ =>
    dsimp only
    rw [silentM_bind_eq, ← checkSumTeleFast_eq natOps]
    cases checkSumTeleFast (mkTrieOfEnv env) ms.cvT (nP + ms.nIdx) cvTa₀ natOps with
    | error u => cases u; rfl
    | ok q =>
      rcases q with ⟨cvTa, s⟩
      dsimp only
      rw [stripPisFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
      cases cvTa.type.stripPis (nP + ms.nIdx) with
      | none => rfl
      | some r =>
        rcases r with ⟨_, tbody⟩
        dsimp only
        rw [exprEqFO_eq]
        cases (tbody == Expr.sort s) <;> rfl

theorem checkBlockTelesFO_eq (env : Env md) (nP : Nat) :
    ∀ mss : List (MemberShape md),
      checkBlockTelesFO (mkTrieOfEnv env) nP natOps mss =
        checkBlockTeles (fastOpsSilentNat natOps fastCheckFuel false) env nP mss
  | [] => rfl
  | ms :: rest => by
    unfold checkBlockTelesFO checkBlockTeles
    rw [silentM_bind_eq, ← checkBlockTeleFO_eq natOps]
    cases checkBlockTeleFO (mkTrieOfEnv env) nP ms natOps with
    | error u => cases u; rfl
    | ok r =>
      dsimp only
      rw [silentM_bind_eq, ← checkBlockTelesFO_eq env nP rest]
      cases checkBlockTelesFO (mkTrieOfEnv env) nP natOps rest with
      | error u => cases u; rfl
      | ok _ => rfl

theorem checkBlockDomsAt_eq_structDoms (env : Env md) (off : Nat) (fvs doms : List (Expr md)) :
    ∀ n : Nat,
      checkBlockDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env off fvs doms n =
        checkStructDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkBlockDomsAt checkStructDomsAt
    simp only [silentM_throw_eq, silentM_unwrapOr_eq, checkBlockDomsAt_eq_structDoms env off fvs doms j]

theorem checkBlockAgreeFO_eq (env : Env md) (nP : Nat) (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ cvs : List (ConstantVal md × Level),
      checkBlockAgreeFO (mkTrieOfEnv env) nP cvTa0 s0 natOps cvs =
        checkBlockAgree (fastOpsSilentNat natOps fastCheckFuel false) env nP cvTa0 s0 cvs
  | [] => rfl
  | (cvTa, s) :: rest => by
    unfold checkBlockAgreeFO checkBlockAgree
    rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
    cases openPisAtFvars nP cvTa0.type 0 with
    | none => rfl
    | some tq0 =>
      dsimp only
      rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
      cases openPisAtFvars nP cvTa.type 0 with
      | none => rfl
      | some tq =>
        dsimp only
        rw [natBeq_eq_beq]
        cases (tq.1.length == tq0.1.length) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [silentM_bind_eq, checkBlockDomsAt_eq_structDoms natOps, mapFvarTypeD_eq,
            ← checkStructDomsAtFast_eq natOps]
          cases checkStructDomsAtFast (mkTrieOfEnv env) 0 tq.1 (tq0.1.map Expr.fvarTypeD) natOps
              nP with
          | error u => cases u; rfl
          | ok _ =>
            dsimp only
            unfold liftFueled
            rw [silentM_bind_eq]
            cases Level.isEquiv s s0 with
            | none => rfl
            | some b =>
              cases b with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  silentM_pure_eq, boolEqFO_eq, levelIsEquivZeroFO_eq]
                cases ((Level.isEquiv s .zero == some true) ==
                    (Level.isEquiv s0 .zero == some true)) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact checkBlockAgreeFO_eq env nP cvTa0 s0 rest

theorem checkBlockIndsFO_eq (env : Env md) (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsFO env p isRec natOps =
      checkBlockInds (fastOpsSilentNat natOps fastCheckFuel false) env p isRec := by
  unfold checkBlockIndsFO checkBlockInds
  cases p.members with
  | nil => rfl
  | cons ms0 rest =>
    dsimp only
    rw [silentM_bind_eq, ← checkBlockTeleFO_eq natOps]
    cases checkBlockTeleFO (mkTrieOfEnv env) p.nP ms0 natOps with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨cvTa0, s0⟩
      dsimp only
      rw [silentM_bind_eq, ← checkBlockTelesFO_eq natOps]
      cases checkBlockTelesFO (mkTrieOfEnv env) p.nP natOps rest with
      | error u => cases u; rfl
      | ok cvs =>
        dsimp only
        rw [silentM_bind_eq, ← checkBlockAgreeFO_eq natOps]
        cases checkBlockAgreeFO (mkTrieOfEnv env) p.nP cvTa0 s0 natOps cvs with
        | error u => cases u; rfl
        | ok _ => simp only [listMapFst_eq, listMapSnd_eq]; rfl

theorem checkDeclCtorFO_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    checkDeclCtorFO trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvC nF cvTa
        natOps =
      checkDeclCtor (fastOpsSilentNat natOps fastCheckFuel false) env₀ env T lps nP nIdx resSort
        isProp large cvC nF cvTa := by
  unfold checkDeclCtorFO checkDeclCtor
  rw [silentM_bind_eq, ← checkConstantValFast_eq natOps]
  cases checkConstantValFast (mkTrieOfEnv env) cvC natOps with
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
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          silentM_pure_eq]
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
            cases checkStructDomsAtFast (mkTrieOfEnv env) 0 cq.1 (tq.1.map Expr.fvarTypeD) natOps
                nP with
            | error u => cases u; rfl
            | ok _ =>
              dsimp only
              rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
              cases openPisAtFvars nF cq.2 nP with
              | none => rfl
              | some xq =>
                dsimp only
                rw [Expr.getAppArgsFast_eq, exprEqFO_eq, exprListEqFO_eq, natBeq_eq_beq,
                  levelParamsToLevels_eq, allFvarTypeDResolveIdx_eq hag₀,
                  allExprResolveIdx_eq hag₀]
                cases (xq.2.getAppFn == Expr.const T (lps.map Level.param) &&
                    xq.2.getAppArgs.take nP == cq.1 && xq.2.getAppArgs.length == nP + nIdx) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases xq.1.all (fun x => x.fvarTypeD.constsResolve env₀) with
                  | false => rfl
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases (xq.2.getAppArgs.drop nP).all (fun e => e.constsResolve env₀) with
                    | false => rfl
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [silentM_bind_eq, ← checkStructFieldSortsIFast_eq natOps]
                      cases checkStructFieldSortsIFast (mkTrieOfEnv env) isProp large resSort
                          nP xq.1 (xq.2.getAppArgs.drop nP) natOps nF with
                      | error u => cases u; rfl
                      | ok _ => rfl

theorem checkDeclCtorsFO_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      checkDeclCtorsFO trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvTa natOps cs =
        checkDeclCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env T lps nP nIdx
          resSort isProp large cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkDeclCtorsFO checkDeclCtors
    rw [silentM_bind_eq, ← checkDeclCtorFO_eq natOps hag₀]
    cases checkDeclCtorFO trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large c.1 c.2
        cvTa natOps with
    | error u => cases u; rfl
    | ok p =>
      dsimp only
      rw [silentM_bind_eq,
        ← checkDeclCtorsFO_eq hag₀ env T lps nP nIdx resSort isProp large cvTa cs]
      cases checkDeclCtorsFO trie₀ (mkTrieOfEnv env) T lps nP nIdx resSort isProp large cvTa
          natOps cs with
      | error u => cases u; rfl
      | ok _ => rfl

theorem checkBlockCtorsFO_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env : Env md) (p : BlockShape md) :
    ∀ xs : List (MemberShape md × ConstantVal md),
      checkBlockCtorsFO trie₀ (mkTrieOfEnv env) p natOps xs =
        checkBlockCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsFO checkBlockCtors
    rw [silentM_bind_eq, ← checkDeclCtorsFO_eq natOps hag₀]
    cases checkDeclCtorsFO trie₀ (mkTrieOfEnv env) ms.cvT.name p.lps p.nP ms.nIdx p.resSort
        p.isProp p.large cvTa natOps ms.ctors with
    | error u => cases u; rfl
    | ok r =>
      rcases r with ⟨ctorsA, sortss⟩
      dsimp only
      rw [silentM_bind_eq, ← checkBlockCtorsFO_eq hag₀ env p rest]
      cases checkBlockCtorsFO trie₀ (mkTrieOfEnv env) p natOps rest with
      | error u => cases u; rfl
      | ok _ => rfl

theorem checkBlockIdxSortsFO_eq (env : Env md) (p : BlockShape md) :
    ∀ xs : List (MemberShape md × ConstantVal md),
      checkBlockIdxSortsFO (mkTrieOfEnv env) p natOps xs =
        checkBlockIdxSorts (fastOpsSilentNat natOps fastCheckFuel false) env p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockIdxSortsFO checkBlockIdxSorts
    rw [openPisAtFvarsFO_eq, silentM_unwrapOr_eq, silentM_bind_eq]
    cases openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0 with
    | none => rfl
    | some tq =>
      dsimp only
      rw [silentM_bind_eq, ← checkStructFieldSortsIFast_eq natOps]
      cases checkStructFieldSortsIFast (mkTrieOfEnv env) true false p.resSort p.nP
          (tq.1.drop p.nP) [] natOps ms.nIdx with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [silentM_bind_eq, ← checkBlockIdxSortsFO_eq env p rest]
        cases checkBlockIdxSortsFO (mkTrieOfEnv env) p natOps rest with
        | error u => cases u; rfl
        | ok _ => rfl

end WithNatOps

end Ix.Kernel.BlockFast
