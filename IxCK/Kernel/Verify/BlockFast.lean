module

public import IxCK.Kernel.Verify.BlockFastInds
public import IxCK.Kernel.Verify.BlockFastTail
public import IxCK.Kernel.Verify.BlockFastGen
public import IxCK.Kernel.Verify.BlockFastGate

public section

/-!
# The uniform installer's first-order copy equals the gated installer

`checkBlockFO_eq`: `checkBlockFO recs? natOps env block p₀` (`IxCK/Kernel/Checker/BlockFast.lean`)
is `checkBlock recs? (blockFastOps natOps) env block p₀`, the gated uniform installer at the
first-order checker operations.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

theorem silentM_bind_assoc {α β γ : Type} (x : SilentM md α) (f : α → SilentM md β)
    (g : β → SilentM md γ) : ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x with
  | error u => cases u; rfl
  | ok a => rfl

theorem ite_not_decide_and {α : Sort _} {A B : Prop} [Decidable A] [Decidable B] (x y : α) :
    (if (!(decide A && decide B)) = true then x else y) = (if A ∧ B then y else x) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem gateDeclaredFO_eq (p₀ : BlockParts md) :
    gateDeclaredFO p₀ = gateDeclared (m := SilentM md) p₀ := by
  unfold gateDeclaredFO gateDeclared
  rw [ctorTypesFO_eq, memberNamesFO_eq, blockLpsFO_eq]
  dsimp only
  cases Inductives.Gate.uniformOccs p₀.memberNames p₀.lps.length p₀.nP
      (p₀.allCtors.map (·.1.type)) with
  | reject _ => rfl
  | decline _ => rfl
  | ok =>
    cases p₀.members with
    | nil => rfl
    | cons ms0 _ =>
      dsimp only [List.head?_cons]
      generalize Inductives.Gate.paramsSyntactic _ _ _ = v
      cases v <;> rfl

theorem gateRawRecFO_eq (p₀ : BlockParts md) (isRec : Bool) :
    gateRawRecFO p₀ isRec = gateRawRec (m := SilentM md) p₀ isRec := by
  unfold gateRawRecFO gateRawRec
  rw [ctorTypesFO_eq, memberNamesFO_eq]
  cases isRec == Inductives.Gate.rawIsRec p₀.memberNames (p₀.allCtors.map (·.1.type)) <;> rfl

theorem rawRecCtorsFO_eq (names : List (Key md)) :
    ∀ cs : List (ConstantVal md × Nat),
      rawRecCtorsFO names cs = cs.any fun c => c.1.type.piDomsMentionAny names
  | [] => rfl
  | c :: rest => by rw [rawRecCtorsFO, rawRecCtorsFO_eq names rest, List.any_cons]

theorem rawRecMembersFO_eq (names : List (Key md)) :
    ∀ ms : List (MemberShape md),
      rawRecMembersFO names ms = ms.any fun m => m.ctors.any fun c => c.1.type.piDomsMentionAny names
  | [] => rfl
  | m :: rest => by
    rw [rawRecMembersFO, rawRecCtorsFO_eq, rawRecMembersFO_eq names rest, List.any_cons]

theorem blockRawRecFO_eq (p : BlockParts md) : blockRawRecFO p = blockRawRec p := by
  unfold blockRawRecFO blockRawRec
  rw [memberNamesFO_eq, rawRecMembersFO_eq]

theorem checkBlockFO_eq (recs? : Option (BlockRecords md)) (natOps : Bool) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    checkBlockFO recs? natOps env block p₀ =
      checkBlock recs? (blockFastOps natOps) env block p₀ := by
  have hctors : ∀ (env₁ : Env md) (p : BlockShape md) xs,
      checkBlockCtorsFO (mkTrieOfEnv env₁) (mkTrieOfEnv env₁) p natOps xs =
        checkBlockCtors (blockFastOps natOps) env₁ env₁ p xs :=
    fun env₁ p xs => checkBlockCtorsFO_eq natOps (mkTrieOfEnv_agree env₁) env₁ p xs
  have hstored : ∀ (e : Env md) (p : BlockShape md) rd block out,
      checkStoredRecsFO (mkTrieOfEnv e) p rd block out = checkStoredRecs e.find? p rd block out :=
    fun e p rd block out => checkStoredRecsFO_eq (mkTrieOfEnv_agree e) p rd block out
  have hfire : ∀ (e : Env md) (p : BlockShape md) i out,
      checkTgtRulesFireFO (mkTrieOfEnv e) p i out =
        checkTgtRulesFire e.find? (·.constsResolve e) p i out :=
    fun e p i out => checkTgtRulesFireFO_eq (mkTrieOfEnv_agree e) p i out
  have hcons : ∀ (e : Env md) (p : BlockShape md) i out e',
      consBlockRecsTFO (mkTrieOfEnv e) p i out e' =
        consBlockRecsT e.find? (·.constsResolve e) p i out e' :=
    fun e p i out e' => consBlockRecsTFO_eq (mkTrieOfEnv_agree e) p i out e'
  have htables : ∀ (p : BlockShape md) xs e,
      checkBlockTablesFO (blockLpsFO p.members) p.nP xs e = checkBlockTables p xs e :=
    fun p xs e => by rw [blockLpsFO_eq]; exact checkBlockTablesFO_eq p xs e
  have hclasses : ∀ (env₁ : Env md) (p : BlockShape md) params ctorsAs,
      checkBlockClassesFO (mkTrieOfEnv env₁) p params ctorsAs natOps =
        checkBlockClasses (blockFastOps natOps) (mkFEnv env₁) env₁ p params ctorsAs :=
    fun env₁ p params ctorsAs => checkBlockClassesFO_eq natOps env₁ p params ctorsAs
  unfold checkBlockFO checkBlock checkBlockGated checkBlockPass checkBlockTail leanGate
  simp only [keyListNodupFO_eq, ctorNamesFO_allCtors, memberNamesFO_eq, gateDeclaredFO_eq,
    gateRawRecFO_eq, blockRawRecFO_eq, ite_not_decide_and, silentM_bind_assoc,
    silentM_pure_bind, checkBlockIndsFO_eq, hctors, hclasses, blockNestCtxFO_eq, checkBlockPositivityFO_eq, checkBlockRecFO_eq natOps,
    checkBlockIdxSortsFO_eq, hstored, hfire, hcons,
    htables]
  simp only [blockFastOps]
  split
  · simp only [silentM_bind_eq]
    rcases gateDeclared (m := SilentM md) p₀ with u | _
    · cases u; rfl
    dsimp only
    rcases gateRawRec (m := SilentM md) p₀ (blockRawRec p₀) with u | _
    · cases u; rfl
    dsimp only
    rcases checkBlockInds (fastOpsSilentNat natOps fastCheckFuel false) env p₀ (blockRawRec p₀)
      with u | ⟨env₁, cvTas, p₁⟩
    · cases u; rfl
    dsimp only
    rcases checkBlockCtors (fastOpsSilentNat natOps fastCheckFuel false) env₁ env₁
      (p₀.complete p₁).toBlockShape ((p₀.complete p₁).members.zip cvTas) with u | ⟨ctorsAs, sortsss⟩
    · cases u; rfl
    dsimp only
    rcases hb : blockNestCtx (m := SilentM md) (p₀.complete p₁).toBlockShape cvTas env₁.find?
      with u | ⟨ctx, holes⟩
    · cases u; rfl
    have hf : ∀ k, indexedFind? (mkTrieOfEnv env₁) 0 k = ctx.find? k := by
      rw [blockNestCtx_find _ _ _ hb]
      exact mkTrieOfEnv_agree env₁
    dsimp only
    simp only [ofCtx_params, classSeedsFO_eq, nestSeedsFO_eq natOps hf]
    rcases checkBlockClasses (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) env₁
      (p₀.complete p₁).toBlockShape ctx.params ctorsAs with u | ⟨rd, Ms⟩
    · cases u; rfl
    dsimp only
    rcases checkBlockPositivity (fastOpsSilentNat natOps fastCheckFuel false) env₁ env₁.find?
      (p₀.complete p₁) cvTas ctorsAs with u | ⟨kinds, nfs, pos⟩
    · cases u; rfl
    dsimp only
    rcases nestSeeds (fastOpsSilentNat natOps fastCheckFuel false) env₁ ctx
      (classSeeds ctx holes Ms) pos with u | st
    · cases u; rfl
    dsimp only
    rw [gatePassFO_eq recs? natOps block env₁ cvTas (p₀.complete p₁) ctorsAs sortsss kinds nfs
      ctx.params rd Ms st.ctorNfs]
    rcases gatePass recs? (fastOpsSilentNat natOps fastCheckFuel false) block
      { env₁ := env₁, cvTas := cvTas, p := p₀.complete p₁, ctorsAs := ctorsAs, sortsss := sortsss,
        kinds := kinds, nfs := nfs, params := ctx.params, rd := rd, cls := Ms,
        tbl := st.ctorNfs } with u | _
    · cases u; rfl
    dsimp only
    rcases checkBlockIdxSorts (fastOpsSilentNat natOps fastCheckFuel false) env₁
      (p₀.complete p₁).toBlockShape ((p₀.complete p₁).members.zip cvTas) with u | _
    · cases u; rfl
    dsimp only
    rcases checkBlockRec (fastOpsSilentNat natOps fastCheckFuel false)
      (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁) (p₀.complete p₁)
      (blockNestedBit (p₀.complete p₁).toBlockShape kinds) ctx.params st.ctorNfs.toList rd Ms
      block cvTas with u | out
    · cases u; rfl
    dsimp only
    rcases checkStoredRecs (m := SilentM md) (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
      (p₀.complete p₁).toBlockShape rd block out with u | out'
    · cases u; rfl
    dsimp only
    rcases checkTgtRulesFire (m := SilentM md)
      (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
      (fun x => Expr.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁) x)
      (p₀.complete p₁).toBlockShape 0 out' with u | _
    · cases u; rfl
    dsimp only
    rcases checkBlockTables (m := SilentM md) (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip (ctorsAs.zip (sortsss.zip (p₀.complete p₁).memberSorts)))
      (consBlockRecsT (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
        (fun x => Expr.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁) x)
        (p₀.complete p₁).toBlockShape 0 out' (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁))
      with u | env'
    · cases u; rfl
    dsimp only
    have hI := gateInstalledFO_eq (mkTrieOfEnv_agree env')
      (fastOpsSilentNat natOps fastCheckFuel false) block
      ⟨env₁, cvTas, p₀.complete p₁, ctorsAs, sortsss, kinds, nfs, ctx.params, rd, Ms, st.ctorNfs⟩
    dsimp only at hI
    rw [hI]
    rcases gateInstalled (fastOpsSilentNat natOps fastCheckFuel false) block
      { env₁ := env₁, cvTas := cvTas, p := p₀.complete p₁, ctorsAs := ctorsAs, sortsss := sortsss,
        kinds := kinds, nfs := nfs, params := ctx.params, rd := rd, cls := Ms,
        tbl := st.ctorNfs } env' with u | _
    · cases u; rfl
    rfl
  · rfl

end Ix.Kernel.BlockFast
