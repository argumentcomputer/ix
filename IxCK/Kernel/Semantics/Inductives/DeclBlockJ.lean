module

public import IxCK.Kernel.Semantics.Inductives.DeclBlock
public import IxCK.Kernel.Semantics.DeclJ
public import IxCK.Kernel.Semantics.Inductives.DeclNativeJ
public import IxCK.Kernel.Verify.Inductives.BlockGateInv
public import IxCK.Kernel.Verify.Inductives.NestContInv
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
import IxCK.Kernel.Verify.Inductives.BlockInvAt
import IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# `DeclBlockRunJ`: the uniform inductive route over a judgement package

`DeclBlockRun μ F` (`Semantics/Inductives/DeclBlock.lean`) records the stage runs of the
uniform installer at the kernel's reference operations `fueledOps μ F`. This module states the
same record over a judgement package `J` (`Judgements`, `Semantics/DeclJ.lean`):

* every stage that calls the checker's operations is the SAME executed stage, run at an
  operations record `ops` whose every success is a judgement of `J` (`OpsJudged ops J`): an
  annotation is `J.annot`, an inferred type `J.infer`, a definitional equality `J.defeq`, a
  sort `J.sort`, a weak-head normal form `J.whnf`, a level comparison true at every
  assignment. One record serves every stage, so the stages read one another's results
  as the run does (the positivity walk's table, its normal forms and its kinds are the ones
  the recursor stage reads);
* the stages that call no operation (the walk's context, the stored recursors' comparison,
  the firing guard, the projection tables) are the executed functions themselves, as in
  `DeclBlockRun`;
* the run's verdicts that a model proof needs and that no package gives are carried as the
  executed equations: the member-freeness scan of the walked normal forms
  (`Inductives.Gate.memberFree`, `BlockGateLean.lean`). The kernel's `whnf` introduces no
  member constant (`Verify/Inductives/NfMemberFree.lean`); a package's reduction can
  (`Fixtures/RulesTierRed.lean`), so over a package the model reads the scan's verdict.

Because every stage is stated through the executed function's name, a change to a stage's
code changes the proofs about it, not this statement. The positivity walk's derivation over a
package (`PosD`, `Verify/Inductives/PosDeriv.lean`) is read off the walk's run at `ops`
(`checkBlockPositivity_deriv`, `nestSeeds_deriv`, at the package `opsJ ops`) and moved to `J`
(`PosD.map`), with the run's own table.

The kernel's runs are an instance: `OpsJudged (fueledOps μ F) (runJ μ F)` holds
(`opsJudged_fueledOps`), and an accepted run of the executed entry `checkBlock` at any
operations gives the record at those operations (`declBlockRunJ_of_checkBlock`).
-/

namespace Ix.Kernel.Semantics

variable {md : Mode}

open Ix.Kernel (Env Expr Key Level LevelParam CheckMode ConstantVal ConstantInfo CheckerOps
  BlockShape BlockParts MemberShape NestFieldKind fueledOps
  checkBlockInds checkBlockTele checkBlockTeles openPisAtFvars consBlockInds
  checkBlockCtors checkBlockPositivity checkBlockIdxSorts
  checkBlockRec checkStoredRecs StoredRecsRun storedRecsRun_of_checkStoredRecs
  tgtStoredRules checkBlockTables
  consBlockCtors consBlockRecsT blockNestedBit blockRawRec TargetMajor NestState)

/-- **Checker operations whose every success is a judgement of `J`**: an annotation, an
inferred type, a definitional equality, a sort, a weak-head normal form, and a level
comparison that holds at every assignment. The kernel's operations at fuel `F` are such
operations for its run package (`opsJudged_fueledOps`). -/
structure OpsJudged (ops : CheckerOps md (CheckM md)) (J : Judgements md) : Prop where
  annot : ∀ env d e e', ops.annotate env d e = .ok e' → J.annot env d e e'
  infer : ∀ env d e t, ops.inferType env d e = .ok t → J.infer env d e t
  defeq : ∀ env d a b, ops.isDefEq env d a b = .ok true → J.defeq env d a b
  sort : ∀ env d t u, ops.ensureSort env d t = .ok u → J.sort env d t u
  whnf : ∀ env d e w, ops.whnf env d e = .ok w → J.whnf env d e w
  leq : ∀ l r, ops.leqLevel l r = .ok true → ∀ φ : LevelParam → Nat,
    Level.eval φ l ≤ Level.eval φ r

/-- `ConstantValCheckJ` is monotone in the judgement package. -/
theorem ConstantValCheckJ.mono {J₁ J₂ : Judgements md} {env : Env md} {cv cv' : ConstantVal md}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : ConstantValCheckJ J₁ env cv cv') :
    ConstantValCheckJ J₂ env cv cv' := by
  obtain ⟨type', ⟨h1, h2, h3, h4, h5, h6, hann, h7, h8, stype, u, hinf, hsrt⟩, rfl⟩ := h
  exact ⟨type', ⟨h1, h2, h3, h4, h5, h6, hannot _ _ _ _ hann, h7, h8,
    stype, u, hinfer _ _ _ _ hinf, hsort _ _ _ _ hsrt⟩, rfl⟩

/-- `FieldSortsJ` is monotone in the judgement package. -/
theorem FieldSortsJ.mono {J₁ J₂ : Judgements md} {env : Env md} {isProp large : Bool} {s : Level}
    {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level}
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : FieldSortsJ J₁ env isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J₂ env isProp large s nP fvs idxArgs n sorts := by
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hsrt, hnp, hp⟩ := hall i hi
  exact ⟨fv, ty, u, hfv, hu, hinfer _ _ _ _ hinf, hsort _ _ _ _ hsrt, hnp, hp⟩

/-- **One member's former (`checkBlockTele`) over a judgement package**: some constant with
the member's name and level parameters passes `ConstantValCheckJ`, and its annotated type
strips at the parameters and indices to the member's result sort. -/
def BlockTeleRunJ (J : Judgements md) (env : Env md) (nP : Nat) (ms : MemberShape md)
    (cvTa : ConstantVal md) (s : Level) : Prop :=
  ∃ (cvT : ConstantVal md) (bs : List (Expr md × Ix.Kernel.BinderMeta)),
    cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
    ConstantValCheckJ J env cvT cvTa ∧
    cvTa.type.stripPis (nP + ms.nIdx) = some (bs, .sort s)

/-- **The remaining members' formers (`checkBlockTeles`) over a judgement package**,
positionally. -/
def BlockTelesRunJ (J : Judgements md) (env : Env md) (nP : Nat)
    (mss : List (MemberShape md)) (cvs : List (ConstantVal md × Level)) : Prop :=
  cvs.length = mss.length ∧
  ∀ (i : Nat) (ms : MemberShape md), mss[i]? = some ms →
    ∃ q, cvs[i]? = some q ∧ BlockTeleRunJ J env nP ms q.1 q.2

/-- An accepted run of `checkBlockTele` at judged operations satisfies `BlockTeleRunJ`. -/
theorem blockTeleRunJ_of_checkBlockTele {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env : Env md} {nP : Nat} {ms : MemberShape md}
    {cvTa : ConstantVal md} {s : Level}
    (h : checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    BlockTeleRunJ J env nP ms cvTa s := by
  obtain ⟨cvT, hn, hl, hccv, bs, hstrip⟩ := Ix.Kernel.checkBlockTele_shapeAt h
  exact ⟨cvT, bs, hn, hl, constantValCheckJ_of_ops hJ.annot hJ.infer hJ.sort hccv, hstrip⟩

/-- An accepted run of `checkBlockTeles` at judged operations satisfies `BlockTelesRunJ`. -/
theorem blockTelesRunJ_of_checkBlockTeles {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env : Env md} {nP : Nat} {mss : List (MemberShape md)}
    {cvs : List (ConstantVal md × Level)}
    (h : checkBlockTeles ops env nP mss = .ok cvs) :
    BlockTelesRunJ J env nP mss cvs := by
  obtain ⟨hlen, hall⟩ := Ix.Kernel.checkBlockTeles_invAt h
  refine ⟨hlen, fun i ms hms => ?_⟩
  obtain ⟨q, hq, hrun⟩ := hall i ms hms
  exact ⟨q, hq, blockTeleRunJ_of_checkBlockTele hJ hrun⟩

/-- `BlockTeleRunJ` is monotone in the judgement package. -/
theorem BlockTeleRunJ.mono {J₁ J₂ : Judgements md} {env : Env md} {nP : Nat} {ms : MemberShape md}
    {cvTa : ConstantVal md} {s : Level}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : BlockTeleRunJ J₁ env nP ms cvTa s) :
    BlockTeleRunJ J₂ env nP ms cvTa s := by
  obtain ⟨cvT, bs, hn, hl, hccv, hstrip⟩ := h
  exact ⟨cvT, bs, hn, hl, hccv.mono hannot hinfer hsort, hstrip⟩

/-- `BlockTelesRunJ` is monotone in the judgement package. -/
theorem BlockTelesRunJ.mono {J₁ J₂ : Judgements md} {env : Env md} {nP : Nat}
    {mss : List (MemberShape md)} {cvs : List (ConstantVal md × Level)}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : BlockTelesRunJ J₁ env nP mss cvs) :
    BlockTelesRunJ J₂ env nP mss cvs := by
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun i ms hms => ?_⟩
  obtain ⟨q, hq, hrun⟩ := hall i ms hms
  exact ⟨q, hq, hrun.mono hannot hinfer hsort⟩

/-- **Stage 1 (the `k` formers) over a judgement package**: each member's former is checked at
the pre-block environment via `BlockTeleRunJ`, every later member's result sort has the same
semantic value and `Prop` decision as member 0's and its parameter domains agree with member 0's
(either directly via `StructDomsJ` or in member 0's variable annotations via `SharedStructDomsJ`),
and all `k` formers are consed at once. -/
def BlockIndsRunJ (J : Judgements md)
    (env : Env md) (p₀ : BlockParts md) (isRec : Bool)
    (env₁ : Env md) (cvTas : List (ConstantVal md)) (p₁ : BlockShape md) : Prop :=
  ∃ (ms0 : MemberShape md) (rest : List (MemberShape md))
    (cvTa0 : ConstantVal md) (s0 : Level) (cvs : List (ConstantVal md × Level)),
    p₀.members = ms0 :: rest ∧
    BlockTeleRunJ J env p₀.nP ms0 cvTa0 s0 ∧
    BlockTelesRunJ J env p₀.nP rest cvs ∧
    (∀ q ∈ cvs,
      (∀ φ : LevelParam → Nat, Level.eval φ q.2 = Level.eval φ s0) ∧
      (Level.isEquiv q.2 .zero == some true) = (Level.isEquiv s0 .zero == some true) ∧
      ∃ (tfvs0 : List (Expr md)) (trest0 : Expr md) (tfvs : List (Expr md)) (trest : Expr md),
        openPisAtFvars p₀.nP cvTa0.type 0 = some (tfvs0, trest0) ∧
        openPisAtFvars p₀.nP q.1.type 0 = some (tfvs, trest) ∧
        tfvs.length = tfvs0.length ∧
        (StructDomsJ J env 0 tfvs (tfvs0.map Expr.fvarTypeD) p₀.nP ∨
          SharedStructDomsJ J env tfvs tfvs0 p₀.nP)) ∧
    p₁ = p₀.toBlockShape.withSorts s0 (s0 :: cvs.map (·.2)) ∧
    cvTas = cvTa0 :: cvs.map (·.1) ∧
    env₁ = consBlockInds p₁ isRec cvTas 0 env

/-- An accepted run of `checkBlockInds` at judged operations satisfies `BlockIndsRunJ`. -/
theorem blockIndsRunJ_of_checkBlockInds {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env env₁ : Env md} {p₀ : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : checkBlockInds ops env p₀ isRec = .ok (env₁, cvTas, p₁)) :
    BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁ := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hmem, hcvTas, hp₁, henv₁, htele0, hteles, hagree⟩ :=
    Ix.Kernel.checkBlockInds_shapeAt h
  refine ⟨ms0, rest, cvTa0, s0, cvs, hmem,
    blockTeleRunJ_of_checkBlockTele hJ htele0,
    blockTelesRunJ_of_checkBlockTeles hJ hteles, ?_, hp₁, hcvTas, henv₁⟩
  intro q hq
  obtain ⟨hiso, tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, hdoms⟩ :=
    Ix.Kernel.checkBlockAgree_invAt hagree q hq
  have hzero := Ix.Kernel.checkBlockAgree_zeroAt hagree q hq
  refine ⟨Level.isEquiv_sound (beq_iff_eq.mp hiso), hzero,
    tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, .inl ?_⟩
  intro i hi
  obtain ⟨a, b, ha, hb, hdeq⟩ := Ix.Kernel.checkBlockDomsAt_invAt hdoms i hi
  exact ⟨a, b, ha, hb, hJ.defeq _ _ _ _ hdeq⟩

/-- `BlockIndsRunJ` is monotone in the judgement package. -/
theorem BlockIndsRunJ.mono {J₁ J₂ : Judgements md}
    {env env₁ : Env md} {p₀ : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : BlockIndsRunJ J₁ env p₀ isRec env₁ cvTas p₁) :
    BlockIndsRunJ J₂ env p₀ isRec env₁ cvTas p₁ := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hmem, htele0, hteles, hagree, hp₁, hcvTas, henv₁⟩ := h
  refine ⟨ms0, rest, cvTa0, s0, cvs, hmem,
    htele0.mono hannot hinfer hsort, hteles.mono hannot hinfer hsort, ?_, hp₁, hcvTas, henv₁⟩
  intro q hq
  obtain ⟨heval, hzero, tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, hdoms⟩ := hagree q hq
  refine ⟨heval, hzero, tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, ?_⟩
  rcases hdoms with hd | hs
  · refine .inl fun i hi => ?_
    obtain ⟨a, b, ha, hb, hdeq⟩ := hd i hi
    exact ⟨a, b, ha, hb, hdefeq _ _ _ _ hdeq⟩
  · refine .inr fun i hi => ?_
    obtain ⟨a, b, a', ha, hb, heq, hdeq, hleaves⟩ := hs i hi
    exact ⟨a, b, a', ha, hb, heq, hdefeq _ _ _ _ hdeq, hleaves⟩

/-- **One constructor's stage (`checkDeclCtor`) over a judgement package**: the declared
constructor is checked at the environment holding all `k` formers via `ConstantValCheckJ`, its
stripped residual has the family's shape, its opened parameter domains agree with the former's
(either directly via `StructDomsJ` or in the former's variable annotations via
`SharedStructDomsJ`), its opened fields and index expressions resolve at `env₀`, and its fields'
sorts satisfy `FieldSortsJ`. -/
def DeclCtorRunJ (J : Judgements md)
    (env₀ env : Env md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa cvCa : ConstantVal md) (sorts : List Level) : Prop :=
  ConstantValCheckJ J env cvC cvCa ∧
  (∃ (cbs : List (Expr md × Ix.Kernel.BinderMeta)) (cbody : Expr md),
    cvCa.type.stripPis (nP + nF) = some (cbs, cbody) ∧
    Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true) ∧
  ∃ (fvsP : List (Expr md)) (crest : Expr md) (tfvs : List (Expr md)) (trest : Expr md)
    (xFvs : List (Expr md)) (idxArgs : List (Expr md)),
    openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
    (StructDomsJ J env 0 fvsP (tfvs.map Expr.fvarTypeD) nP ∨
      SharedStructDomsJ J env fvsP tfvs nP) ∧
    openPisAtFvars nF crest nP
      = some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)) ∧
    idxArgs.length = nIdx ∧
    (∀ x ∈ xFvs, x.fvarTypeD.constsResolve env₀ = true) ∧
    (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
    FieldSortsJ J env isProp large resSort nP xFvs idxArgs nF sorts

/-- **A member's constructors (`checkDeclCtors`) over a judgement package**, positionally. -/
def DeclCtorsRunJ (J : Judgements md)
    (env₀ env : Env md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) (cs ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) : Prop :=
  ctorsA.length = cs.length ∧ sortss.length = cs.length ∧
  ∀ (j : Nat) (c cA : ConstantVal md × Nat), cs[j]? = some c → ctorsA[j]? = some cA →
    cA.2 = c.2 ∧ ∃ sorts, sortss[j]? = some sorts ∧
      DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large c.1 c.2 cvTa cA.1 sorts

/-- **Stage 2 (every member's constructors, `checkBlockCtors`) over a judgement package**,
positionally. -/
def BlockCtorsRunJ (J : Judgements md)
    (env₀ env : Env md) (q : BlockShape md)
    (l : List (MemberShape md × ConstantVal md))
    (ctorsAs : List (List (ConstantVal md × Nat)))
    (sortsss : List (List (List Level))) : Prop :=
  ctorsAs.length = l.length ∧ sortsss.length = l.length ∧
  ∀ (i : Nat) (mc : MemberShape md × ConstantVal md), l[i]? = some mc →
    ∃ ctorsA sortss, ctorsAs[i]? = some ctorsA ∧ sortsss[i]? = some sortss ∧
      DeclCtorsRunJ J env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx
        q.resSort q.isProp q.large mc.2 mc.1.ctors ctorsA sortss

/-- An accepted run of `checkDeclCtor` at judged operations satisfies `DeclCtorRunJ`. -/
theorem declCtorRunJ_of_checkDeclCtor {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  have hshape := Ix.Kernel.checkDeclCtor_shapeAt h
  obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, h1, h2, hdoms, h3, h4, h5, h6, hsorts⟩ :=
    hshape
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨⟨cbs, cbody⟩, hq, h⟩ := Ix.Kernel.exceptBind_ok h
  have hq' := Ix.Kernel.unwrapOr_ok hq
  try simp only at h
  by_cases hc : Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hc] at h; exact nomatch h
  rw [if_pos hc] at h
  obtain ⟨cq, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨tq, -, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨u, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨xq, -, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  by_cases h2' : (xq.2.getAppFn == Expr.const T (lps.map .param) &&
      xq.2.getAppArgs.take nP == cq.1 && xq.2.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg h2'] at h; exact nomatch h
  rw [if_pos h2'] at h
  by_cases h3' : (xq.1.all fun x => Expr.constsResolve env₀ x.fvarTypeD) = true
  case neg => rw [if_neg h3'] at h; exact nomatch h
  rw [if_pos h3'] at h
  by_cases h4' : ((xq.2.getAppArgs.drop nP).all fun e => Expr.constsResolve env₀ e) = true
  case neg => rw [if_neg h4'] at h; exact nomatch h
  rw [if_pos h4'] at h
  obtain ⟨sorts', -, h⟩ := Ix.Kernel.exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨constantValCheckJ_of_ops hJ.annot hJ.infer hJ.sort hccv,
    ⟨cbs, cbody, hq', hc⟩, fvsP, crest, tfvs, trest, xFvs, idxArgs, h1, h2,
    .inl (structDomsJ_of_ops hJ.defeq hdoms), h3, h4, h5, h6,
    fieldSortsJ_of_ops hJ.infer hJ.sort hJ.leq hsorts⟩

/-- An accepted run of `checkDeclCtors` at judged operations satisfies `DeclCtorsRunJ`. -/
theorem declCtorsRunJ_of_checkDeclCtors {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md}
    {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (h : Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
      = .ok (ctorsA, sortss)) :
    DeclCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  obtain ⟨hlen, hlenS, hall⟩ := Ix.Kernel.checkDeclCtors_invAt h
  refine ⟨hlen, hlenS, fun j c cA hc hcA => ?_⟩
  obtain ⟨hnF, sorts, hs, hrun⟩ := hall j c cA hc hcA
  exact ⟨hnF, sorts, hs, declCtorRunJ_of_checkDeclCtor hJ hrun⟩

/-- An accepted run of `checkBlockCtors` at judged operations satisfies `BlockCtorsRunJ`. -/
theorem blockCtorsRunJ_of_checkBlockCtors {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (h : checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss)) :
    BlockCtorsRunJ J env₀ env q l ctorsAs sortsss := by
  obtain ⟨hlen, hlenS, hall⟩ := Ix.Kernel.checkBlockCtors_invAt h
  refine ⟨hlen, hlenS, fun i mc hmc => ?_⟩
  obtain ⟨ctorsA, sortss, hcA, hs, hrun⟩ := hall i mc hmc
  exact ⟨ctorsA, sortss, hcA, hs, declCtorsRunJ_of_checkDeclCtors hJ hrun⟩

/-- `DeclCtorRunJ` is monotone in the judgement package. -/
theorem DeclCtorRunJ.mono {J₁ J₂ : Judgements md}
    {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {sorts : List Level}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : DeclCtorRunJ J₁ env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    DeclCtorRunJ J₂ env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨hccv, hres, fvsP, crest, tfvs, trest, xFvs, idxArgs, h1, h2, hdoms, h3, h4, h5, h6,
    hsorts⟩ := h
  refine ⟨hccv.mono hannot hinfer hsort, hres, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    h1, h2, ?_, h3, h4, h5, h6, hsorts.mono hinfer hsort⟩
  rcases hdoms with hd | hs
  · refine .inl fun i hi => ?_
    obtain ⟨a, b, ha, hb, hdeq⟩ := hd i hi
    exact ⟨a, b, ha, hb, hdefeq _ _ _ _ hdeq⟩
  · refine .inr fun i hi => ?_
    obtain ⟨a, b, a', ha, hb, heq, hdeq, hleaves⟩ := hs i hi
    exact ⟨a, b, a', ha, hb, heq, hdefeq _ _ _ _ hdeq, hleaves⟩

/-- `DeclCtorsRunJ` is monotone in the judgement package. -/
theorem DeclCtorsRunJ.mono {J₁ J₂ : Judgements md}
    {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md}
    {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : DeclCtorsRunJ J₁ env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    DeclCtorsRunJ J₂ env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  obtain ⟨hlen, hlenS, hall⟩ := h
  refine ⟨hlen, hlenS, fun j c cA hc hcA => ?_⟩
  obtain ⟨hnF, sorts, hs, hrun⟩ := hall j c cA hc hcA
  exact ⟨hnF, sorts, hs, hrun.mono hannot hinfer hdefeq hsort⟩

/-- `BlockCtorsRunJ` is monotone in the judgement package. -/
theorem BlockCtorsRunJ.mono {J₁ J₂ : Judgements md}
    {env₀ env : Env md} {q : BlockShape md} {l : List (MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (h : BlockCtorsRunJ J₁ env₀ env q l ctorsAs sortsss) :
    BlockCtorsRunJ J₂ env₀ env q l ctorsAs sortsss := by
  obtain ⟨hlen, hlenS, hall⟩ := h
  refine ⟨hlen, hlenS, fun i mc hmc => ?_⟩
  obtain ⟨ctorsA, sortss, hcA, hs, hrun⟩ := hall i mc hmc
  exact ⟨ctorsA, sortss, hcA, hs, hrun.mono hannot hinfer hdefeq hsort⟩

/-- **The uniform inductive declaration over a judgement package**: the stage runs of
`checkBlock` (`DeclBlockRun`'s conjuncts 1 to 10) at operations judged by `J`, and the
member-freeness verdict on the walked normal forms (conjunct 11). `env` is the pre-block
environment, `p₀` the recognised record, `env₂` the installed environment. -/
def DeclBlockRunJ (J : Judgements md) (env : Env md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) (env₂ : Env md) : Prop :=
  (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
  ∃ (ops : CheckerOps md (CheckM md)), OpsJudged ops J ∧
  ∃ (eqLvl : Level → Level → CheckM md Bool), Ix.Kernel.EqLvlSound eqLvl ∧
  ∃ (rootFuel : Expr md → Nat) (seedFuel : Ix.Kernel.NestKey md → Nat),
  ∃ (isRec : Bool) (env₁ : Env md) (cvTas : List (ConstantVal md)) (p₁ : BlockShape md)
    (p : BlockParts md) (ctorsAs : List (List (ConstantVal md × Nat)))
    (sortsss : List (List (List Level))) (ctx : NestCtx md) (holes : List (Expr md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (kinds : List (List (List NestFieldKind)))
    (nfs : List (List (Expr md))) (pos st : NestState md) (isorts : List (List Level))
    (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
    -- 1  the k formers
    BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁ ∧
    p = p₀.complete p₁ ∧
    -- 2  the constructors, per member, at the environment holding all k formers
    BlockCtorsRunJ J env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss ∧
    -- 3  the walk's context; the classes the stream's recursor family eliminates
    blockNestCtx (m := CheckM md) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) ∧
    checkBlockClassesAt eqLvl ops (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs
      = .ok (rd, Ms) ∧
    -- 4  the positivity walk on the stored constructors, then every outside class
    checkBlockPositivityAt eqLvl rootFuel ops env₁ env₁.find? p cvTas ctorsAs
      = .ok (kinds, nfs, pos) ∧
    nestSeedsAt eqLvl seedFuel ops env₁ ctx (classSeeds ctx holes Ms) pos = .ok st ∧
    -- 5  the formers carry the record at the syntactic `is_rec`
    isRec = blockRawRec p₀ ∧
    -- 6  every member's index binders' sorts
    checkBlockIdxSorts ops env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
    -- 7  the generated recursor stage on the walk's table
    checkBlockRec ops (consBlockCtors p.nP ctorsAs env₁) p (blockNestedBit p.toBlockShape kinds)
      ctx.params st.ctorNfs.toList rd Ms block cvTas = .ok out ∧
    -- 8  the stored recursors checked against the generated ones
    StoredRecsRun (consBlockCtors p.nP ctorsAs env₁).find?
      p.toBlockShape rd block out out' ∧
    -- 9  every rule of that family, at the type it is consed with, fires
    (∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules (consBlockCtors p.nP ctorsAs env₁).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) ∧
    -- 10 the install spine
    checkBlockTables (m := CheckM md) p.toBlockShape
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
      (consBlockRecsT (consBlockCtors p.nP ctorsAs env₁).find?
        (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) p.toBlockShape 0 out'
        (consBlockCtors p.nP ctorsAs env₁)) = .ok env₂ ∧
    -- 11 the walked normal forms name no member
    Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok

/-! ## The kernel's runs are an instance -/

/-- The kernel's operations at fuel `F` are judged by its run package. -/
theorem opsJudged_fueledOps (μ : CheckMode) (F : Nat) :
    OpsJudged (fueledOps (md := md) μ F) (runJ μ F) where
  annot _ _ _ _ h := h
  infer _ _ _ _ h := h
  defeq _ _ _ _ h := h
  sort _ _ _ _ h := h
  whnf _ _ _ _ h := h
  leq l r h := by
    change (Ix.Kernel.liftFueled "level comparison" (Level.leq l r) : CheckM md Bool)
      = .ok true at h
    cases hl : Level.leq l r with
    | none => rw [hl] at h; exact nomatch h
    | some b =>
      rw [hl] at h
      obtain rfl : b = true := Except.ok.inj h
      exact Level.leq_sound hl

/-- A judged record of a package whose relations contain `J₁`'s is one of `J₂`'s. -/
theorem OpsJudged.mono {ops : CheckerOps md (CheckM md)} {J₁ J₂ : Judgements md}
    (h : OpsJudged ops J₁)
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (hwhnf : ∀ env d e w, J₁.whnf env d e w → J₂.whnf env d e w) :
    OpsJudged ops J₂ where
  annot env d e e' hr := hannot env d e e' (h.annot env d e e' hr)
  infer env d e t hr := hinfer env d e t (h.infer env d e t hr)
  defeq env d a b hr := hdefeq env d a b (h.defeq env d a b hr)
  sort env d t u hr := hsort env d t u (h.sort env d t u hr)
  whnf env d e w hr := hwhnf env d e w (h.whnf env d e w hr)
  leq := h.leq

/-! ## The record of an accepted run -/

/-- **One pass, inverted, at any operations.** -/
theorem checkBlockPass_invAt {ops : CheckerOps md (CheckM md)} {env : Env md}
    {p₀ : BlockParts md} {isRec : Bool} {q : Ix.Kernel.BlockPass md (Env md)}
    (h : Ix.Kernel.checkBlockPass ops env p₀ isRec = .ok q) :
    ∃ (p₁ : BlockShape md) (ctx : NestCtx md) (holes : List (Expr md)) (pos st : NestState md),
      checkBlockInds ops env p₀ isRec = .ok (q.env₁, q.cvTas, p₁) ∧
      checkBlockCtors ops q.env₁ q.env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip q.cvTas) = .ok (q.ctorsAs, q.sortsss) ∧
      blockNestCtx (m := CheckM md) (p₀.complete p₁).toBlockShape q.cvTas q.env₁.find?
        = .ok (ctx, holes) ∧
      checkBlockClasses ops (mkFEnv q.env₁) q.env₁ (p₀.complete p₁).toBlockShape
        ctx.params q.ctorsAs = .ok (q.rd, q.cls) ∧
      checkBlockPositivity ops q.env₁ q.env₁.find? (p₀.complete p₁) q.cvTas q.ctorsAs
        = .ok (q.kinds, q.nfs, pos) ∧
      nestSeeds ops q.env₁ ctx (classSeeds ctx holes q.cls) pos = .ok st ∧
      q.params = ctx.params ∧ q.tbl = st.ctorNfs ∧ q.p = p₀.complete p₁ := by
  unfold Ix.Kernel.checkBlockPass at h
  obtain ⟨r₁, hInd, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨env₁, cvTas, p₁⟩ := r₁
  try simp only at h
  obtain ⟨r₂, hCtors, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨ctorsAs, sortsss⟩ := r₂
  try simp only at h
  obtain ⟨⟨ctx, holes⟩, hctx, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨⟨rd, Ms⟩, hcls, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨⟨kinds, nfs, pos⟩, hK, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨st, hst, h⟩ := Ix.Kernel.exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, rfl, rfl, rfl⟩

/-- **The tail, inverted, at any operations.** -/
theorem checkBlockTail_invAt {ops : CheckerOps md (CheckM md)} {env₂ : Env md}
    {block : List (ConstantInfo md)} {q : Ix.Kernel.BlockPass md (Env md)}
    (h : Ix.Kernel.checkBlockTail ops block q = .ok env₂) :
    ∃ (isorts : List (List Level))
      (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
      checkBlockIdxSorts ops q.env₁ q.p.toBlockShape (q.p.members.zip q.cvTas) = .ok isorts ∧
      checkBlockRec ops (consBlockCtors q.p.nP q.ctorsAs q.env₁)
        q.p (blockNestedBit q.p.toBlockShape q.kinds) q.params q.tbl.toList q.rd q.cls block
          q.cvTas = .ok out ∧
      checkStoredRecs (m := CheckM md) (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
        q.p.toBlockShape q.rd block out = .ok out' ∧
      (∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
        ∀ rl ∈ tgtStoredRules (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
            (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) t.1
            (q.p.toBlockShape.majorIdxAt j) (q.p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
          rl.fire ≠ .inert) ∧
      checkBlockTables (m := CheckM md) q.p.toBlockShape
        (q.p.members.zip (q.ctorsAs.zip (q.sortsss.zip q.p.memberSorts)))
        (consBlockRecsT (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
          (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape 0 out'
          (consBlockCtors q.p.nP q.ctorsAs q.env₁)) = .ok env₂ := by
  unfold Ix.Kernel.checkBlockTail at h
  obtain ⟨isorts, hsorts, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨out, hRec, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨out', hSt, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨u, hFire, h⟩ := Ix.Kernel.exceptBind_ok h
  refine ⟨isorts, out, out', hsorts, hRec, hSt, fun j t ht => ?_, h⟩
  have := Ix.Kernel.checkTgtRulesFire_ok hFire j t ht
  simpa using this

/-- **An accepted run of the executed entry gives the record**, at any operations judged by
`J`. -/
theorem declBlockRunJ_of_checkBlock {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {recs? : Option (Ix.Kernel.BlockRecords md)} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : Ix.Kernel.checkBlock recs? ops env block p₀ = .ok env₂) :
    DeclBlockRunJ J env block p₀ env₂ := by
  obtain ⟨hnd₁, hnd₂, -, -, q, hP, hG, hT, -⟩ := Ix.Kernel.checkBlock_inv h
  obtain ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, hpar, htbl, hp⟩ :=
    checkBlockPass_invAt hP
  obtain ⟨isorts, out, out', hsorts, hRec, hSt, hFire, hTbl⟩ := checkBlockTail_invAt hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmf⟩ :=
    Ix.Kernel.gatePass_inv hG
  rw [hpar, htbl] at hRec
  exact ⟨hnd₁, hnd₂, ops, hJ, Ix.Kernel.defaultEqLvl, Ix.Kernel.defaultEqLvl_sound,
    Ix.Kernel.whnfWalkFuel, Ix.Kernel.seedWalkFuel,
    blockRawRec p₀, q.env₁, q.cvTas, p₁, q.p, q.ctorsAs, q.sortsss,
    ctx, holes, q.rd, q.cls, q.kinds, q.nfs, pos, st, isorts, out, out',
    blockIndsRunJ_of_checkBlockInds hJ hInd, hp,
    hp ▸ blockCtorsRunJ_of_checkBlockCtors hJ hCtors, hp ▸ hctx,
    hp ▸ (by rwa [← Ix.Kernel.checkBlockClasses_eq_at]),
    hp ▸ (by rwa [← Ix.Kernel.checkBlockPositivity_eq_at]),
    by rwa [← Ix.Kernel.nestSeeds_eq_at], rfl, hp ▸ hsorts, hp ▸ hRec,
    storedRecsRun_of_checkStoredRecs (hp ▸ hSt),
    hp ▸ hFire, hp ▸ hTbl, hp ▸ hmf⟩

/-- **The uniform installer's route** for an inductive declaration: the block's recognised
record and the installer's run over it at a package. -/
def BlockRouteJ (J : Judgements md) (env : Env md) (block : List (ConstantInfo md)) (nP : Nat)
    (env₂ : Env md) : Prop :=
  ∃ p₀, Ix.Kernel.blockParts? nP block = some p₀ ∧ DeclBlockRunJ J env block p₀ env₂

/-- **The kernel's run of the executed entry**, as the record over its run package. -/
theorem declBlockRunJ_runJ {μ : CheckMode} {F : Nat} {recs? : Option (Ix.Kernel.BlockRecords md)}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : Ix.Kernel.checkBlock recs? (fueledOps μ F) env block p₀ = .ok env₂) :
    DeclBlockRunJ (runJ μ F) env block p₀ env₂ :=
  declBlockRunJ_of_checkBlock (opsJudged_fueledOps μ F) h

end Ix.Kernel.Semantics
