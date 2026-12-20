module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayFront
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayPos
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayRec
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayAdded
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJCtorStored

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# The uniform installer's route, replayed at another environment

`declBlockRunJ_replay`: a run of the uniform installer at `env` replays at `X`, installing the
same entries, whenever

* the operations can be translated (`transOps R`) along a relation `R` between the
  environments `added ++ env` and `added ++ X` that moves the package's relations;
* `X` simulates `env`'s lookups;
* every name the run tests for absence (the block's names, its formers' tables and its
  structure members' projection-function names) absent at `env` is absent at `X`.

`BlockRouteJ.weaken` is the instance along `EnvExt`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level ConstantVal ConstantInfo CheckerOps CheckM IndCaps EnvExt
  BlockShape BlockParts MemberShape TargetMajor NestCtx ClassRead NestState NestFieldKind
  projTableName projFnName consBlockInds consBlockCtors consBlockRecsT)

variable {md : Mode}

/-- The structure members' projection-function names are absent from `X`. -/
def BlockProjFnsFresh (X : Env md) (block : List (ConstantInfo md)) (nP : Nat) : Prop :=
  ∀ p₀, Ix.Kernel.blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members, ms.nIdx = 0 →
    ∀ c, ms.ctors = [c] → ∀ j < c.2, X.find? (projFnName ms.cvT.name j) = none

/-- The block's formers' names. -/
def BlockFormer (block : List (ConstantInfo md)) (cv : ConstantVal md) : Prop :=
  ∃ cv' caps', ConstantInfo.indInfo cv' caps' ∈ block ∧ cv'.name = cv.name

theorem fresh_appendAt {E E' : Env md} {n : Key md} (h : E.find? n = none → E'.find? n = none)
    {added : List (ConstantInfo md)} {F F' : Env md} (hF : F = ⟨added ++ E.consts⟩)
    (hF' : F' = ⟨added ++ E'.consts⟩) : F.find? n = none → F'.find? n = none := by
  subst hF hF'; exact fresh_append h added

/-- A structure member's table entry: its single constructor is the member's, with the same
field count. -/
theorem tables_ctor_of_mem {ms : List (MemberShape md)} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rest : List (List (List Level) × Level)}
    (hnC : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = (ms.zip cvTas).map (fun mc => mc.1.ctors.map (fun c => (c.1.name, c.2))))
    (hnT : cvTas.map (·.name) = ms.map (·.cvT.name))
    {e : MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level}
    (he : e ∈ ms.zip (ctorsAs.zip rest)) {cA : ConstantVal md × Nat} (hcA : e.2.1 = [cA]) :
    ∃ c, e.1.ctors = [c] ∧ c.2 = cA.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hlen : cvTas.length = ms.length := by simpa using congrArg List.length hnT
  simp only [List.length_zip] at hi
  have hi1 : i < ms.length := by omega
  have hi2 : i < ctorsAs.length := by omega
  have hi3 : i < cvTas.length := by omega
  simp only [List.getElem_zip] at hcA ⊢
  have hz : i < (ms.zip cvTas).length := by simp only [List.length_zip]; omega
  have hx := congrArg (·[i]?) hnC
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hz,
    Option.map_some, Option.some.injEq, List.getElem_zip, hcA, List.map_cons,
    List.map_nil] at hx
  generalize ms[i].ctors = l at hx ⊢
  match l, hx with
  | [c], hx =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hx
    exact ⟨c, rfl, hx.2.symm⟩
  | [], hx => simp at hx
  | _ :: _ :: _, hx => simp at hx

/-- **The uniform installer's record replays** at an environment simulating the first, along
translated operations, installing the same entries. -/
theorem declBlockRunJ_replay {J : Judgements md} {R : Env md → Env md → Prop}
    {env X env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hmove : ∀ {E₀ E : Env md}, R E₀ E → JudgementsMove J E₀ E)
    (hR : ∀ added : List (ConstantInfo md), AddedOk (BlockFormer block) added →
      R ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩)
    (hF : FindSim env.find? X.find?)
    (hfrB : ∀ ci ∈ block, env.find? ci.name = none → X.find? ci.name = none)
    (hfrT : ∀ cv caps, ConstantInfo.indInfo cv caps ∈ block →
      env.find? (projTableName cv.name) = none → X.find? (projTableName cv.name) = none)
    (hfrP : ∀ ms ∈ p₀.members, ms.nIdx = 0 → ∀ c, ms.ctors = [c] → ∀ j < c.2,
      env.find? (projFnName ms.cvT.name j) = none → X.find? (projFnName ms.cvT.name j) = none)
    (hp : Ix.Kernel.blockParts? nP block = some p₀)
    (h : DeclBlockRunJ J env block p₀ env₂) :
    ∃ added : List (ConstantInfo md), env₂ = ⟨added ++ env.consts⟩ ∧
      DeclBlockRunJ J X block p₀ ⟨added ++ X.consts⟩ := by
  obtain ⟨hnd1, hnd2, ops, hJ, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hpc, hCtors, hctx, hcls, hK, hst, hisRec,
    hsorts, hRec, hSt, hFire, hTbl, hmf⟩ := h
  have hOps : ∀ added, AddedOk (BlockFormer block) added →
      OpsEq ops (transOps R ops env X) ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩ :=
    fun added ha => opsEq_transOps (hR added ha)
  -- the formers
  obtain ⟨-, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨rfl, hInd'⟩ := blockIndsRunJ_replay
    (show OpsEq ops (transOps R ops env X) env X from hOps [] trivial) hF
    (hmove (show R env X from hR [] trivial))
    (fun ms hms hn => by
      obtain ⟨caps, hm⟩ := blockParts?_member_mem hp ms hms
      exact hfrB _ hm hn) hInd
  subst hpc
  have hmem : p₀.complete p₁ = ⟨p₁⟩ := rfl
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  have hrecs : (p₀.complete p₁).recs = p₀.recs := by rw [hp₁]; rfl
  have hnP : (p₀.complete p₁).nP = p₀.nP := by rw [hp₁]; rfl
  obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
  have hAIok : AddedOk (BlockFormer block) AI := by
    refine AddedOk.of_forall fun c hc => ?_
    obtain ⟨cv, hcv, caps, rfl⟩ := hAIm c hc
    refine ⟨ne_projTableName_of_shape (hfT cv hcv).2, fun cv' caps' he => ?_⟩
    obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj he
    have hn : cv.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hnT]; exact List.mem_map_of_mem hcv
    obtain ⟨ms, hms, hmn⟩ := List.mem_map.mp hn
    obtain ⟨caps₀, hm₀⟩ := blockParts?_member_mem hp ms hms
    exact ⟨ms.cvT, caps₀, hm₀, hmn⟩
  have hA1 : OpsEq ops (transOps R ops env X) (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockInds p₁ isRec cvTas 0 X) := by
    rw [hAI env, hAI X]; exact hOps AI hAIok
  have hF1 := FindSim.consBlockInds hF p₁ isRec cvTas 0
  -- the constructors
  obtain ⟨hnC, hfC⟩ := blockCtorsRunJ_freshAt hCtors
  have hM1 : JudgementsMove J (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockInds p₁ isRec cvTas 0 X) := by
    rw [hAI env, hAI X]; exact hmove (hR AI hAIok)
  have hCtors' := blockCtorsRunJ_replay hA1 hF1 hF1 hM1 (fun mc hmc c hc hn => by
      have hms : mc.1 ∈ p₀.members := by
        have := (List.of_mem_zip hmc).1; rwa [hmembers] at this
      obtain ⟨ci, hci, hcin⟩ := blockParts?_ctor_mem hp mc.1 hms c hc
      exact fresh_appendAt (by rw [← hcin]; exact hfrB ci hci) (hAI env) (hAI X) hn) hCtors
  -- the walk's context, the classes, the walk, the index sorts
  obtain ⟨-, hctx'⟩ := blockNestCtx_replay hF1 hctx
  have hcls' := checkBlockClasses_replay hA1 hF1 hcls
  obtain ⟨hK', hst'⟩ := declBlockPos_replay hA1 hF1 hctx hK hst
  have hsorts' := checkBlockIdxSorts_replay hA1 hsorts
  -- the generated recursors
  obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added (p₀.complete p₁).nP ctorsAs
  have hACni : ∀ c ∈ AC, ∀ cv caps, c ≠ ConstantInfo.indInfo cv caps := by
    intro c hc cv caps he
    obtain ⟨_, _, _, _, rfl⟩ := hACm c hc
    exact nomatch he
  have hE2 : ∀ E : Env md, consBlockCtors (p₀.complete p₁).nP ctorsAs
      (consBlockInds p₁ isRec cvTas 0 E) = ⟨(AC ++ AI) ++ E.consts⟩ := by
    intro E; rw [hAC, hAI E]; simp only [List.append_assoc]
  have hA2 : ∀ added : List (ConstantInfo md),
      (∀ c ∈ added, ∀ cv caps, c ≠ ConstantInfo.indInfo cv caps) →
      OpsEq ops (transOps R ops env X)
        ⟨added ++ (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).consts⟩
        ⟨added ++ (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 X)).consts⟩ := by
    intro added hna
    rw [hE2 env, hE2 X]
    have := hOps (added ++ (AC ++ AI)) ((hAIok.append_nonind hACni).append_nonind hna)
    simpa only [List.append_assoc] using this
  have hF2 := FindSim.consBlockCtors hF1 (p₀.complete p₁).nP ctorsAs
  have hRec' := checkBlockRec_replay hA2 hF2 (fun rc hrc hn => by
      rw [hrecs] at hrc
      obtain ⟨ci, hci, hcin⟩ := blockParts?_rec_mem hp rc hrc
      exact fresh_appendAt (by rw [← hcin]; exact hfrB ci hci) (hE2 env) (hE2 X) hn) hRec
  have hc : ∀ t ∈ out', ∀ c ∈ t.2.1.ctors, CtorStoredAt
      (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
      c.1.name := declBlockJ_ctorStored hnd1 hInd rfl hCtors hcls hRec hSt
  have hSt' := checkStoredRecs_replay_sim hF2 (fun t ht r hr => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨_, _, _, -, -, -, -, hall⟩ := Ix.Kernel.checkStoredRecs_inv hSt
      obtain ⟨-, x, -, hx, -, -, -, hM, -, -⟩ := hall i t hi
      rw [kShapeOk_sim hF2 (fun c hc' => hc x (List.mem_of_getElem? hx) c (by rw [hM]; exact hc'))]
      exact hr) hSt
  have hFire' := tgtStoredRules_fire_sim hF2 (fun e he => constsResolve_sim hF2 he) hc hFire
  -- the tables
  obtain ⟨AR, hAR, -⟩ := consBlockRecsT_added
    (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve
      (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  have hY : ∀ E : Env md, consBlockRecsT
      (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
      (·.constsResolve
        (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
      (p₀.complete p₁).toBlockShape 0 out'
      (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 E))
      = ⟨(AR ++ (AC ++ AI)) ++ E.consts⟩ := by
    intro E; rw [hAR, hE2 E]; simp only [List.append_assoc]
  rw [hY env] at hTbl
  have htf : TablesFresh ⟨(AR ++ (AC ++ AI)) ++ env.consts⟩ ⟨(AR ++ (AC ++ AI)) ++ X.consts⟩
      ((p₀.complete p₁).members.zip (ctorsAs.zip (sortsss.zip (p₀.complete p₁).memberSorts))) := by
    intro e he cA hcA hn0
    have hms : e.1 ∈ p₀.members := by
      have := (List.of_mem_zip he).1; rwa [hmembers] at this
    obtain ⟨caps, hm⟩ := blockParts?_member_mem hp e.1 hms
    refine ⟨fresh_append (hfrT _ _ hm) _, fun j hj => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := tables_ctor_of_mem hnC (by rw [hmembers]; exact hnT) he hcA
    exact fresh_append (hfrP e.1 hms hn0 c hc1 j (hc2 ▸ hj)) _
  obtain ⟨addedT, rfl, hTbl'⟩ := checkBlockTables_replay (hF.append _) htf hTbl
  refine ⟨addedT ++ (AR ++ (AC ++ AI)), ?_, hnd1, hnd2, transOps R ops env X,
    opsJudged_transOps hJ hmove, isRec, consBlockInds p₁ isRec cvTas 0 X, cvTas, p₁,
    p₀.complete p₁, ctorsAs, sortsss,
    { ctx with find? := (consBlockInds p₁ isRec cvTas 0 X).find? },
    holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd', rfl, hCtors', hctx', hcls', hK',
    hst', hisRec, hsorts', hRec', hSt', hFire', ?_, hmf⟩
  · simp only [List.append_assoc]
  · rw [consBlockRecsT_sim hF2 hc hFire, hY X]
    simpa only [List.append_assoc] using hTbl'

/-- **The uniform installer's route weakens** along an extension, installing the same
entries, when the block's names, its formers' tables and its structure members'
projection-function names are absent from the extension (the freshness stated field by
field, as `IndBlockFresh` states its first two fields). -/
theorem BlockRouteJ.weaken_of {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hx : EnvExt env X)
    (hmembers : ∀ ci ∈ block, X.find? ci.name = none)
    (hprojTables : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
      X.find? (Ix.Kernel.projTableName ci.name) = none)
    (hpf : BlockProjFnsFresh X block nP)
    (h : BlockRouteJ J env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ BlockRouteJ J X block nP ⟨added ++ X.consts⟩ := by
  obtain ⟨p₀, hp, hR⟩ := h
  obtain ⟨added, h1, h2⟩ := declBlockRunJ_replay (R := EnvExt) (fun hr => hJ.move hr)
    (fun _ ha => EnvExt.append_addedOk hx (fun cv ⟨_, _, hm, hn⟩ => by
      rw [← hn]; exact hprojTables _ hm ⟨_, _, rfl⟩) ha)
    (FindSim.of_envExt hx) (fun ci hci _ => hmembers ci hci)
    (fun _ _ hm _ => hprojTables _ hm ⟨_, _, rfl⟩)
    (fun ms hms hn c hc j hj _ => hpf p₀ hp ms hms hn c hc j hj) hp hR
  exact ⟨added, h1, p₀, hp, h2⟩

/-- **The uniform installer's route weakens** along an extension, installing the same
entries, when the block's names, its formers' tables and its structure members'
projection-function names are absent from the extension. -/
theorem BlockRouteJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hx : EnvExt env X)
    (hfresh : IndBlockFresh X block nP) (hpf : BlockProjFnsFresh X block nP)
    (h : BlockRouteJ J env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ BlockRouteJ J X block nP ⟨added ++ X.consts⟩ :=
  BlockRouteJ.weaken_of hJ hx hfresh.members hfresh.projTables hpf h

end Ix.Kernel.Semantics
