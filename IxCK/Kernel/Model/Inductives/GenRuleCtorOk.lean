module

public import IxCK.Kernel.Model.Inductives.GenRecAssembly
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Verify.EnvPreds
import IxCK.Kernel.Model.Inductives.GenNodeList
import IxCK.Kernel.Model.Inductives.TargetClass
import IxCK.Kernel.Model.Inductives.ContSem
import IxCK.Kernel.Model.Inductives.BlockCover
import IxCK.Kernel.Model.Cover
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.Inductives.NestedRuleSyn
import IxCK.Kernel.Verify.EnvBound
import IxCK.Kernel.Semantics.EnvFacts

public section

/-!
# The generated rules' constructor records

`genRuleCtorOk`: every rule the installer stores for a generated recursor
(`tgtRulesR`, the rules `consBlockRecsT` conses) satisfies `RuleCtorOk`
at the constructors' environment.

* The rule's constructor is stored at the major's parameter count and its
  own field count, and its type has that many binders before a residual
  headed by a constant: at a member major from the constructors' stage
  (`BlockCtorsCore`) and the block datum's ownership record (`LfpOwn`); at
  an outside major from the environment's container reading
  (`nestContainer`, which keeps only constructors whose residual is headed
  by the inductive) and the ownership record of the datum covering it.
* A `.plain` rule is plain by its firing mode's definition (`tgtFireOf`).
* A `.nested` rule's instantiations number the major's parameter count
  (`nestedRuleSyn_inv`).
* No rule is `.inert`: the installer's guard (`checkTgtRulesFire`,
  inverted by `checkBlockRec_gen`).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal BlockShape BlockParts TargetMajor
  ClassRead NestCtx NestCtorNf RecRule RecRuleFire)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

omit [SetTheory V] in
/-- A constructor entry of an inductive is the stored constructor, its
type stripping to a constant-headed residual at its own counts. -/
private theorem nestCtorEntry_tele {C : Key md} {ci : ConstantInfo md}
    {e : (ConstantVal md) × Nat × Nat} (h : Ix.Kernel.nestCtorEntry C ci = some e) :
    ci = .ctorInfo e.1 e.2.1 e.2.2 ∧ Expr.ctorTeleOk e.1.type (e.2.1 + e.2.2) = true := by
  unfold Ix.Kernel.nestCtorEntry at h
  split at h
  · rename_i cv nPc nF
    split at h
    · rename_i bs body hs
      split at h
      · rename_i n us hfn
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨rfl, ?_⟩
          unfold Expr.ctorTeleOk
          rw [hs]
          simp only [hfn]
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

omit [SetTheory V] in
/-- **A container's constructors, with their telescopes**: each is a
stored constructor whose type strips at its own counts to a
constant-headed residual. -/
private theorem nestContainer_tele {ctx : NestCtx md} {C : Key md} {nP : Nat}
    {L : List ((ConstantVal md) × Nat)} (h : Ix.Kernel.nestContainer ctx C = some (nP, L)) :
    ∀ x ∈ L, ∃ n nPc, ctx.find? n = some (.ctorInfo x.1 nPc x.2) ∧
      Expr.ctorTeleOk x.1.type (nPc + x.2) = true := by
  unfold Ix.Kernel.nestContainer at h
  split at h
  · rename_i caps _
    dsimp only at h
    generalize hcs : List.filterMap _ caps.ctors = cs at h
    have hall : ∀ y ∈ cs, ∃ n, ctx.find? n = some (.ctorInfo y.1 y.2.1 y.2.2) ∧
        Expr.ctorTeleOk y.1.type (y.2.1 + y.2.2) = true := by
      intro y hy
      rw [← hcs] at hy
      obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp hy
      cases hf : ctx.find? n with
      | none => rw [hf] at hn; exact nomatch hn
      | some ci =>
        rw [hf, Option.bind_some] at hn
        obtain ⟨rfl, ht⟩ := nestCtorEntry_tele hn
        exact ⟨n, hf, ht⟩
    cases cs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro x hx; exact nomatch hx
    | cons y0 rest =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨n, hn, ht⟩ := hall y hy
      exact ⟨n, y.2.1, hn, ht⟩
  · exact nomatch h

/-- **A covered inductive's constructors are stored at its reading's
parameter count**, each type a telescope of that many parameters and its
fields before a constant-headed residual: the datum covering the
inductive owns them (`LfpOwn.ctors`) at the container reading's count. -/
theorem coveredCtor_ok {env : Env md} {mp : EnvModelM V μ env} (hcov : LfpCover mp [])
    {I : Key md} (hq : I ≠ Ix.Kernel.quotName)
    (hsort : ∀ cv caps, env.find? I = some (.indInfo cv caps) → cv.HasInstSort)
    {nPc : Nat} {L : List ((ConstantVal md) × Nat)}
    (hnc : Ix.Kernel.nestContainer (envCtx env) I = some (nPc, L)) :
    ∀ cA ∈ L, env.find? cA.1.name = some (.ctorInfo cA.1 nPc cA.2) ∧
      Expr.ctorTeleOk cA.1.type (nPc + cA.2) = true := by
  intro cA hcA
  obtain ⟨cv, caps, hI⟩ := nestContainer_find hnc
  obtain ⟨D, hD, mm, hmm, hDm⟩ := hcov.cover I cv caps hI (hsort cv caps hI) List.not_mem_nil hq
  obtain ⟨nP', L', hL', -, hst⟩ := (hcov.own D hD).ctors mm hmm
  rw [hDm, hnc] at hL'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL')
  obtain ⟨j, hj, hjA⟩ := List.getElem_of_mem hcA
  have hf := hst j hj
  rw [hjA] at hf
  have hn : cA.1.name = D.ctorName mm j := by
    have := Ix.Kernel.Semantics.Env.find?_name hf
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using this
  rw [← hn] at hf
  refine ⟨hf, ?_⟩
  obtain ⟨n, nPc', hn', htele⟩ := nestContainer_tele hnc cA hcA
  have hnn : cA.1.name = n := by
    have := Ix.Kernel.Semantics.Env.find?_name (env := env) hn'
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using this
  have hn'' : env.find? cA.1.name = some (.ctorInfo cA.1 nPc' cA.2) := by
    rw [hnn]; exact hn'
  rw [hf] at hn''
  have hP : nPc = nPc' := by
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hn''
    exact hn''.2.1
  rw [hP]
  exact htele

set_option maxHeartbeats 1000000 in
/-- **THE GENERATED RULES' CONSTRUCTOR RECORDS**: every rule the installer
stores for a generated recursor (`tgtRulesR` at the constructors'
environment `envC`) satisfies `RuleCtorOk` there, given the generated
stage's context and the installer's recursor stage (whose guard makes
every stored rule fire). -/
theorem genRuleCtorOk {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {block : List (ConstantInfo md)} {envC envI : Env md}
    {pp : BlockParts md} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))}
    {out : List ((ConstantVal md) × TargetMajor md × List (Expr md))}
    {mpC : EnvModelM V μ envC} {dR : BlockData md V} {isRecR : Bool}
    {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : Ix.Kernel.NestState md} {J : Judgements md}
    (hctx : GenRecCtx V μ ops J block envC envI pp cvTasR ctorsAsR out mpC dR isRecR A kindsR nfsR
      posR)
    {nested : Bool} {params : List (Expr md)} {tbl : List (NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (hRec : Ix.Kernel.checkBlockRec ops envC pp nested params tbl rd Ms
      block cvTasR = .ok out) :
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (Ix.Kernel.tgtRs out)[j]? = some r →
      ∀ rl ∈ Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC) pp.toBlockShape
          (Ix.Kernel.tgtMajorsOf out) j r,
        Ix.Kernel.RuleCtorOk envC.find? r.1 (pp.toBlockShape.majorIdxAt j)
          (pp.toBlockShape.rulePrefixAt j) rl := by
  obtain ⟨-, -, -, -, hN, hS, hcore, hctorsAs, hdR, hlfp, hcov, -, -, ⟨R⟩, -⟩ := hctx
  have hfireAll := (Ix.Kernel.checkBlockRec_gen hRec).2
  intro j r hr rl hrl
  -- the stored recursor
  obtain ⟨t, ht, rfl⟩ : ∃ t, out[j]? = some t ∧ r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    simp only [Ix.Kernel.tgtRs, List.getElem?_map] at hr
    cases ho : out[j]? with
    | none => rw [ho] at hr; exact nomatch hr
    | some t => rw [ho] at hr; exact ⟨t, rfl, (Option.some.inj hr).symm⟩
  have hM : Ix.Kernel.tgtMajorsOf out j = t.2.1 := by
    simp [Ix.Kernel.tgtMajorsOf, List.getD_eq_getElem?_getD, ht]
  have hfire : rl.fire ≠ .inert :=
    hfireAll j t ht rl (by simpa [Ix.Kernel.tgtRulesR, hM] using hrl)
  obtain ⟨i, cA, rhs, hcA, -, rfl⟩ := Ix.Kernel.recRulesShape_tgt envC.find?
    (·.constsResolve envC) pp.toBlockShape out j _ hr rl hrl
  -- the major's constructors are stored, with their telescopes
  have hjl : j < out.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨rc, cls, cvG, rhss, M₀, nfs, -, -, -, -, -, ho, -, ⟨C⟩, -⟩ := genOut_cls R hjl
  rw [ht] at ho
  obtain rfl := Option.some.inj ho
  have hctorOk : ∀ cA ∈ M₀.ctors, envC.find? cA.1.name = some (.ctorInfo cA.1 M₀.nPc cA.2) ∧
      Expr.ctorTeleOk cA.1.type (M₀.nPc + cA.2) = true := by
    cases hmb : M₀.member with
    | none =>
      obtain ⟨sI, -, hq, hct, -, -, hinst, -⟩ := C.outside_of hmb
      have hnc : Ix.Kernel.nestContainer (envCtx envC) M₀.ind = some (M₀.nPc, M₀.ctors) := by
        rw [← hct]
        unfold Ix.Kernel.targetCtorsOf
        exact nestContainer_find_congr (fun n => (Ix.Kernel.mkFEnv_find? envC n).symm) _
      have hsort : ∀ cv caps, envC.find? M₀.ind = some (.indInfo cv caps) → cv.HasInstSort := by
        intro cv caps hf
        obtain ⟨cv', caps', hf', hs⟩ := targetOutsideInst_hasInstSort hinst
        rw [Ix.Kernel.mkFEnv_find?, hf] at hf'
        obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
        exact hs
      exact coveredCtor_ok hcov hq hsort hnc
    | some m =>
      obtain ⟨-, hct, -, -, hnpc, -, -⟩ := C.member_of hmb
      have hml : m < ctorsAsR.length := (List.getElem?_eq_some_iff.mp hct).1
      have hdm : M₀.ctors = dR.ctorsM m := Option.some.inj (hct.symm.trans (hctorsAs m hml))
      have hnP : dR.nP = pp.nP := by
        obtain ⟨pk, uOfD, ppsOf, rfl⟩ := hdR
        rfl
      intro cA hcA
      obtain ⟨jj, hjj, hjA⟩ := List.getElem_of_mem hcA
      have hj' : (dR.ctorsM m)[jj]? = some cA := by
        rw [← hdm, List.getElem?_eq_getElem hjj, hjA]
      have hmk : m < dR.k := by rw [← hN.2.2]; exact hN.2.1 m jj cA hj'
      have hf := (hcore.2.2.2 m hmk jj cA hj').1
      rw [hnpc, show pp.toBlockShape.nP = dR.nP from hnP.symm]
      refine ⟨hf, ?_⟩
      obtain ⟨cv, nPc, nF, hf', bs, args, hst, -⟩ := (hcov.own _ hlfp).ctorConcl m hmk jj
        (by show jj < (dR.ctorsM m).length; rw [← hdm]; exact hjj)
      have hname : dR.toLfp.ctorName m jj = cA.1.name := by
        show ((dR.ctorsM m).getD jj default).1.name = _
        rw [List.getD_eq_getElem?_getD, hj', Option.getD_some]
      rw [hname, hf] at hf'
      simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hf'
      obtain ⟨rfl, rfl, rfl⟩ := hf'
      unfold Expr.ctorTeleOk
      rw [hst]
      simp [getAppFn_mkAppN_const]
  obtain ⟨hfA, htele⟩ := hctorOk cA (List.mem_of_getElem? hcA)
  refine ⟨cA.1, ?_, ?_, ?_, hfire, ?_⟩
  · simpa [Ix.Kernel.recRuleBits, hM] using hfA
  · intro hpl
    show Expr.recRulePlain _ _ _ _ _ = true
    change Ix.Kernel.tgtFireOf _ _ _ _ _ _ = .plain at hpl
    unfold Ix.Kernel.tgtFireOf at hpl
    split at hpl
    · simp only [Ix.Kernel.auxRuleFireR] at hpl
      split at hpl <;> exact nomatch hpl
    · split at hpl
      · assumption
      · exact nomatch hpl
  · intro lvls pins hn
    change Ix.Kernel.tgtFireOf _ _ _ _ _ _ = .nested lvls pins at hn
    unfold Ix.Kernel.tgtFireOf at hn
    split at hn
    · simp only [Ix.Kernel.auxRuleFireR] at hn
      split at hn
      · rename_i lv ps hsyn
        simp only [RecRuleFire.nested.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        obtain ⟨-, -, -, _, _, _, _, _, -, -, -, hlen⟩ := Ix.Kernel.nestedRuleSyn_inv hsyn
        exact hlen
      · exact nomatch hn
    · split at hn <;> exact nomatch hn
  · simpa [Ix.Kernel.recRuleBits, hM] using htele

end Ix.Kernel.Model
