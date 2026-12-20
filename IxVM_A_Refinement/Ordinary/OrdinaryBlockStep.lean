import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxVM_A_Refinement.Ordinary.FormersRun
import IxVM_A_Refinement.Ordinary.CtorsRun
import IxVM_A_Refinement.Ordinary.PositivityAndClassesRun
import IxVM_A_Refinement.Ordinary.RecsAndTablesRun
import IxVM_A_Refinement.Decl.UniformFold

/-! # Assembling `DeclBlockRunJ rulesJ` and `Decl.Uniform.Inv` from the five stage bridges -/

namespace IxVM_A.Ordinary

open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model IxVM.Refinement.Decl.Uniform

set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem declBlockRunJ_of_stages
    {T : OracleTables} (hT : OracleSound T)
    {eqLvl : Level → Level → CheckM .anon Bool} (heqLvl : EqLvlSound (md := .anon) eqLvl)
    {rootFuel : Expr .anon → Nat} {seedFuel : NestKey .anon → Nat}
    {env env₁ env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {pos st : NestState .anon} {isorts : List (List Level)}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hctorsNd : (p₀.allCtors.map (·.1.name)).Nodup)
    (hmemsNd : p₀.memberNames.Nodup)
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hCtx : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas env₁.find? =
      .ok (ctx, holes))
    (hCls : checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
      ctx.params ctorsAs = .ok (rd, Ms))
    (hPos : checkBlockPositivityAt eqLvl rootFuel (oracleOps T) env₁ env₁.find? (p₀.complete p₁) cvTas ctorsAs =
      .ok (kinds, nfs, pos))
    (hSeeds : nestSeedsAt eqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st)
    (hIsRec : isRec = blockRawRec p₀)
    (hIdxSorts : checkBlockIdxSorts (oracleOps T) env₁ (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip cvTas) = .ok isorts)
    (hRec : checkBlockRec (oracleOps T) (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)
      (p₀.complete p₁) (blockNestedBit (p₀.complete p₁).toBlockShape kinds)
      ctx.params st.ctorNfs.toList rd Ms block cvTas = .ok out)
    (hStored : StoredRecsRun
      (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
      (p₀.complete p₁).toBlockShape rd block out out')
    (hFire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
          (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)) t.1
          ((p₀.complete p₁).toBlockShape.majorIdxAt j)
          ((p₀.complete p₁).toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert)
    (hTables : checkBlockTables (m := CheckM .anon) (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip (ctorsAs.zip (sortsss.zip (p₀.complete p₁).memberSorts)))
      (consBlockRecsT (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
        (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁))
        (p₀.complete p₁).toBlockShape 0 out'
        (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)) = .ok env₂)
    (hMemFree : Inductives.Gate.memberFree (p₀.complete p₁).memberNames nfs.flatten = .ok) :
    DeclBlockRunJ rulesJ env block p₀ env₂ :=
  ⟨hctorsNd, hmemsNd, oracleOps T, opsJudged_oracleOps hT, eqLvl, heqLvl, rootFuel, seedFuel,
    isRec, env₁, cvTas, p₁, p₀.complete p₁, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out',
    hInd, rfl, hCtors, hCtx, hCls, hPos, hSeeds, hIsRec, hIdxSorts, hRec, hStored, hFire,
    hTables, hMemFree⟩

theorem uniformInv_of_stages {V : Type _} [SetTheory V]
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    {p₀ : BlockParts .anon}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V env)
    (names : ∀ ci ∈ block, IxVM.Refinement.Decl.NonAuxKey ci.name)
    (unpinned : basisPinHit block = none)
    (hparts : blockParts? nP block = some p₀)
    (hrun : DeclBlockRunJ rulesJ env block p₀ env₂) :
    BlockRouteJ rulesJ env block nP env₂ ∧
    IxVM.Refinement.Decl.Uniform.Inv V env₂ ∧
    IxVM.Consistency.claimedEnv env₂ = env₂ ∧
    (∀ k, ¬ HasModel env₂ k) := by
  have route : BlockRouteJ rulesJ env block nP env₂ := ⟨p₀, hparts, hrun⟩
  have inv' := inv.install names unpinned route
  exact ⟨route, inv', inv'.clean.claimed, inv'.clean.noModel⟩

#guard_kernel_axioms IxVM_A.Ordinary.declBlockRunJ_of_stages [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_of_stages [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
