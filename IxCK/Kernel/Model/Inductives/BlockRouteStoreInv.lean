module

public import IxCK.Kernel.Model.Open.StoredFacts
public import IxCK.Kernel.Model.ClaimsJ
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJCtorStored
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJStored
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayRec
public import IxCK.Kernel.Semantics.Inductives.DeclBlockEta
public import IxCK.Kernel.Semantics.Inductives.LeanRecEqSound
public import IxCK.Kernel.Verify.Inductives.BlockWF
public import IxCK.Kernel.Verify.Inductives.StructWF
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Verify.Inductives.BlockInv
public import IxCK.Kernel.Verify.Inductives.NestedRuleSyn
public import IxCK.Kernel.Verify.Inductives.NestContInv
public import IxCK.Kernel.Verify.Extend.Sibs
public import IxCK.Kernel.Verify.Denote.Install

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# The store invariant across the uniform inductive route

`storeInv_blockRouteJ`: the uniform installer's route (`BlockRouteJ`) keeps `StoreInv`
(`EnvWF`, `RecCtorsStored`, `ProjOkT`), at any operations judged by a package whose
annotations keep scoping. The installer conses the formers and constructors
(`blockRoute_storeInv_ctors`), the checked recursor family at its majors
(`blockRoute_storeInv_recs`) and the projection tables (`blockRoute_storeInv_tables`).
Every rule's constructor is stored at its major's parameter count: at a member major by the
constructors' stage; at an outside major by the positivity walk, which walks every constructor
of the container at the class's parameters (`blockRun_outsideCtors`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel.Open (StoreInv)

variable {md : Mode}

variable {md : Mode}

/-! ## The formers' and the constructors' stages, at any operations -/

section FrontInv

variable {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}

/-- A checked constant keeps its name and level parameters, its name is unreserved, its raw
type is closed and fvar-free, and its stored type is the annotation of the raw one, with its
level parameters declared and its constants resolving. -/
theorem front_checkConstantVal_inv {env : Env md} {cv cvA : ConstantVal md}
    (h : Ix.Kernel.checkConstantVal ops env cv = .ok cvA) :
    cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧
    Ix.Kernel.reservedBasisNames.contains cv.name = false ∧
    cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true ∧
    ops.annotate env 0 cv.type = .ok cvA.type ∧
    cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
    cvA.type.constsResolve env = true := by
  unfold Ix.Kernel.checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  simp only [if_neg hdup, pure_bind] at h
  by_cases hres : Ix.Kernel.reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  simp only [if_neg hres, pure_bind] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  simp only [if_neg hpsh, pure_bind] at h
  by_cases hnd : Ix.Kernel.LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg hnd] at h; exact nomatch h
  simp only [if_pos hnd, pure_bind] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg hlb] at h; exact nomatch h
  simp only [if_pos hlb, pure_bind] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  simp only [if_neg hfv, pure_bind] at h
  obtain ⟨type', hann, h⟩ := exceptBind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [if_neg hlp] at h; exact nomatch h
  simp only [if_pos hlp, pure_bind] at h
  by_cases hcr : type'.constsResolve env = true
  case neg => rw [if_neg hcr] at h; exact nomatch h
  simp only [if_pos hcr, pure_bind] at h
  obtain ⟨stype, -, h⟩ := exceptBind_ok h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact ⟨rfl, rfl, Bool.eq_false_iff.mpr hres, Bool.eq_false_iff.mpr hfv, hlb, hann,
    ((Bool.and_eq_true _ _).mp hlp).2, hcr⟩

/-- A checked constant's stored type is closed, fvar-free, at its level parameters and
resolving, at operations judged by a package whose annotations keep scoping. -/
theorem front_checkConstantVal_typeWF {J : Judgements md} (hops : OpsJudged ops J)
    {env : Env md} (hfr : JudgeFrames J env) {cv cvA : ConstantVal md}
    (h : Ix.Kernel.checkConstantVal ops env cv = .ok cvA) :
    cvA.type.hasFvar = false ∧ cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
      cvA.type.constsResolve env = true ∧ cvA.type.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, -, hfv, hlb, hann, hlp, hcr⟩ := front_checkConstantVal_inv h
  obtain ⟨h1, h2⟩ := hfr.annot_syntax (hops.annot _ _ _ _ hann) hfv hlb
  exact ⟨h1, hlp, hcr, h2⟩

/-- One member's former: a checked constant at the member's name and level parameters whose
type strips to the member's telescope ending in its result sort. -/
theorem front_checkBlockTele_shape {env : Env md} {nP : Nat} {ms : Ix.Kernel.MemberShape md}
    {cvTa : ConstantVal md} {s : Level}
    (h : Ix.Kernel.checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    ∃ cvT : ConstantVal md,
      cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
      Ix.Kernel.checkConstantVal ops env cvT = .ok cvTa ∧
      ∃ bs, cvTa.type.stripPis (nP + ms.nIdx) = some (bs, .sort s) := by
  unfold Ix.Kernel.checkBlockTele at h
  obtain ⟨cvTa₀, hccv₀, h⟩ := exceptBind_ok h
  obtain ⟨q, htele, h⟩ := exceptBind_ok h
  obtain ⟨cvTa', s'⟩ := q
  try simp only at h
  obtain ⟨r, hr, h⟩ := exceptBind_ok h
  obtain ⟨bs, tbody⟩ := r
  have hr' := Ix.Kernel.unwrapOr_ok hr
  try simp only at h
  by_cases hc : (tbody == Expr.sort s') = true
  · rw [if_pos hc] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hstrip : cvTa'.type.stripPis (nP + ms.nIdx) = some (bs, Expr.sort s') := by
      rw [hr', beq_iff_eq.mp hc]
    unfold Ix.Kernel.checkSumTele at htele
    split at htele
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htele
      obtain ⟨rfl, -⟩ := htele
      exact ⟨ms.cvT, rfl, rfl, hccv₀, bs, hstrip⟩
    · obtain ⟨q, -, htele⟩ := exceptBind_ok htele
      obtain ⟨bs', s''⟩ := q
      try simp only at htele
      obtain ⟨cvTa'', hccv, htele⟩ := exceptBind_ok htele
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htele
      obtain ⟨rfl, -⟩ := htele
      exact ⟨{ ms.cvT with type := closeTelescope bs' 0 (Expr.sort s'') }, rfl, rfl, hccv, bs,
        hstrip⟩
  · rw [if_neg hc] at h
    exact nomatch h

theorem front_checkBlockTeles_inv {env : Env md} {nP : Nat} :
    ∀ {mss : List (Ix.Kernel.MemberShape md)} {cvs : List (ConstantVal md × Level)},
      Ix.Kernel.checkBlockTeles ops env nP mss = .ok cvs →
      cvs.length = mss.length ∧
      ∀ (i : Nat) (ms : Ix.Kernel.MemberShape md), mss[i]? = some ms →
        ∃ q, cvs[i]? = some q ∧ Ix.Kernel.checkBlockTele ops env nP ms = .ok q
  | [], cvs, h => by
    simp only [Ix.Kernel.checkBlockTeles, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i ms hms => by simp at hms⟩
  | ms :: rest, cvs, h => by
    unfold Ix.Kernel.checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := front_checkBlockTeles_inv hqs
    refine ⟨by simp [hlen], ?_⟩
    intro i ms' hms'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hms'
      subst hms'
      exact ⟨q, rfl, hq⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hms' ⊢
      exact hall i ms' hms'

/-- A checked constant's stored type (`ConstantValCheckJ`) is closed, fvar-free, at its level
parameters and resolving, over a package whose annotations keep scoping. -/
theorem front_constantValCheckJ_typeWF {J : Judgements md} {env : Env md} (hfr : JudgeFrames J env)
    {cv cvA : ConstantVal md} (h : ConstantValCheckJ J env cv cvA) :
    cvA.type.hasFvar = false ∧ cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
      cvA.type.constsResolve env = true ∧ cvA.type.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, -, -, hlb, hfv, type', -, -, hann, hlp, hcr, -, -, rfl⟩ := h.inv
  obtain ⟨h1, h2⟩ := hfr.annot_syntax hann hfv hlb
  exact ⟨h1, hlp, hcr, h2⟩

/-- **The formers' stage (`BlockIndsRunJ`), positionally**: the record keeps its members,
parameter count and level parameters; every member has its checked former and its own result sort,
at which the former's telescope ends. -/
theorem front_blockIndsRunJ_formers {J : Judgements md} {env env₁ : Env md}
    {p₀ : Ix.Kernel.BlockParts md} {isRec : Bool} {cvTas : List (ConstantVal md)}
    {p₁ : Ix.Kernel.BlockShape md}
    (h : BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁) :
    cvTas.length = p₀.members.length ∧ p₁.members = p₀.members ∧ p₁.nP = p₀.nP ∧
    p₁.lps = p₀.lps ∧
    ∀ (j : Nat) (ms : Ix.Kernel.MemberShape md), p₀.members[j]? = some ms →
      ∃ (cvT cvTa : ConstantVal md) (s : Level), cvTas[j]? = some cvTa ∧
        p₁.memberSorts[j]? = some s ∧
        cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
        ConstantValCheckJ J env cvT cvTa ∧
        ∃ bs, cvTa.type.stripPis (p₀.nP + ms.nIdx) = some (bs, .sort s) := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hq, hcvs, -, rfl, rfl, -⟩ := h
  obtain ⟨hlen, hall⟩ := hcvs
  refine ⟨by simp [hm, hlen], rfl, rfl, rfl, ?_⟩
  intro j ms hms
  rw [hm] at hms
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hms
    subst hms
    obtain ⟨cvT, bs, h1, h2, h3, h4⟩ := hq
    exact ⟨cvT, cvTa0, s0, rfl, rfl, h1, h2, h3, bs, h4⟩
  | succ j =>
    simp only [List.getElem?_cons_succ] at hms
    obtain ⟨q, hq', hte⟩ := hall j ms hms
    obtain ⟨cvT, bs, h1, h2, h3, h4⟩ := hte
    refine ⟨cvT, q.1, q.2, ?_, ?_, h1, h2, h3, bs, h4⟩
    · simp [hq']
    · simp [Ix.Kernel.BlockShape.withSorts_memberSorts, hq']

/-- **The formers' stage, positionally**: the record keeps its members, parameter count and
level parameters; every member has its checked former and its own result sort, at which the
former's telescope ends. -/
theorem front_checkBlockInds_formers {env env₁ : Env md} {p₀ : Ix.Kernel.BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md}
    (h : Ix.Kernel.checkBlockInds ops env p₀ isRec = .ok (env₁, cvTas, p₁)) :
    cvTas.length = p₀.members.length ∧ p₁.members = p₀.members ∧ p₁.nP = p₀.nP ∧
    p₁.lps = p₀.lps ∧
    ∀ (j : Nat) (ms : Ix.Kernel.MemberShape md), p₀.members[j]? = some ms →
      ∃ (cvT cvTa : ConstantVal md) (s : Level), cvTas[j]? = some cvTa ∧
        p₁.memberSorts[j]? = some s ∧
        cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
        Ix.Kernel.checkConstantVal ops env cvT = .ok cvTa ∧
        ∃ bs, cvTa.type.stripPis (p₀.nP + ms.nIdx) = some (bs, .sort s) := by
  unfold Ix.Kernel.checkBlockInds at h
  split at h
  · exact nomatch h
  · rename_i ms0 rest hm
    obtain ⟨⟨cvTa0, s0⟩, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := front_checkBlockTeles_inv hcvs
    refine ⟨by simp [hm, hlen], rfl, rfl, rfl, ?_⟩
    intro j ms hms
    rw [hm] at hms
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hms
      subst hms
      obtain ⟨cvT, h1, h2, h3, h4⟩ := front_checkBlockTele_shape hq
      exact ⟨cvT, cvTa0, s0, rfl, rfl, h1, h2, h3, h4⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hms
      obtain ⟨q, hq', hte⟩ := hall j ms hms
      obtain ⟨cvT, h1, h2, h3, h4⟩ := front_checkBlockTele_shape hte
      refine ⟨cvT, q.1, q.2, ?_, ?_, h1, h2, h3, h4⟩
      · simp [hq']
      · simp [Ix.Kernel.BlockShape.withSorts_memberSorts, hq']

/-- One constructor's check: the constant check on the declared constructor, and its stored
type strips at the parameters and fields to a residual of the member's shape. -/
theorem front_checkDeclCtor_core {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    Ix.Kernel.checkConstantVal ops env cvC = .ok cvCa ∧
    ∃ cbs cbody, cvCa.type.stripPis (nP + nF) = some (cbs, cbody) ∧
      Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true := by
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := exceptBind_ok h
  obtain ⟨q, hq, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
  have hq' := Ix.Kernel.unwrapOr_ok hq
  try simp only at h
  by_cases hc : Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hc] at h; exact nomatch h
  rw [if_pos hc] at h
  obtain ⟨cq, -, h⟩ := exceptBind_ok h
  obtain ⟨fvsP, crest⟩ := cq
  obtain ⟨tq, -, h⟩ := exceptBind_ok h
  obtain ⟨tfvs, trest⟩ := tq
  try simp only at h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain ⟨xq, -, h⟩ := exceptBind_ok h
  obtain ⟨xFvs, xrest⟩ := xq
  try simp only at h
  by_cases h2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  rw [if_pos h2] at h
  by_cases h3 : (xFvs.all fun x => Expr.constsResolve env₀ x.fvarTypeD) = true
  case neg => rw [if_neg h3] at h; exact nomatch h
  rw [if_pos h3] at h
  by_cases h4 : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve env₀ e) = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  rw [if_pos h4] at h
  obtain ⟨sorts', -, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hccv, cbs, cbody, hq', hc⟩

/-- Every stored constructor of a member is one of its declared constructors, checked. -/
theorem front_checkDeclCtors_mem {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) →
      ∀ cA ∈ ctorsA, ∃ c ∈ cs, cA.2 = c.2 ∧ ∃ sorts,
        Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large c.1 c.2 cvTa
          = .ok (cA.1, sorts)
  | [], ctorsA, sortss, h => by
    simp only [Ix.Kernel.checkDeclCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ hc => nomatch hc
  | c :: cs, ctorsA, sortss, h => by
    unfold Ix.Kernel.checkDeclCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨c, List.mem_cons_self, rfl, sorts, hc⟩
    · obtain ⟨c', hc', h1, h2⟩ := front_checkDeclCtors_mem hrest x hx
      exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- Every member's constructors, positionally: the member's constructor loop at the block's
data. -/
theorem front_checkBlockCtors_inv {env₀ env : Env md} {q : Ix.Kernel.BlockShape md} :
    ∀ {l : List (Ix.Kernel.MemberShape md × ConstantVal md)}
      {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.length = l.length ∧
      ∀ (i : Nat) (mc : Ix.Kernel.MemberShape md × ConstantVal md), l[i]? = some mc →
        ∃ ctorsA sortss, ctorsAs[i]? = some ctorsA ∧
          Ix.Kernel.checkDeclCtors ops env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx
            q.resSort q.isProp q.large mc.2 mc.1.ctors = .ok (ctorsA, sortss)
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun i mc hmc => by simp at hmc⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hr, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hr', h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := front_checkBlockCtors_inv hr'
    refine ⟨by simp [hlen], ?_⟩
    intro i mc hmc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmc
      subst hmc
      exact ⟨ctorsA, sortss, rfl, hr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hmc ⊢
      exact hall i mc hmc

/-- Every stored constructor of the block is a declared constructor of a member, checked. -/
theorem front_checkBlockCtors_mem {env₀ env : Env md} {q : Ix.Kernel.BlockShape md} :
    ∀ {l : List (Ix.Kernel.MemberShape md × ConstantVal md)}
      {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ∀ A ∈ ctorsAs, ∀ cA ∈ A, ∃ mc ∈ l, ∃ c ∈ mc.1.ctors, cA.2 = c.2 ∧ ∃ sorts,
        Ix.Kernel.checkDeclCtor ops env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx q.resSort
          q.isProp q.large c.1 c.2 mc.2 = .ok (cA.1, sorts)
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ h => nomatch h
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro A hA cA hcA
    rcases List.mem_cons.mp hA with rfl | hA
    · obtain ⟨c, hc', h1, h2⟩ := front_checkDeclCtors_mem hc cA hcA
      exact ⟨(ms, cvTa), List.mem_cons_self, c, hc', h1, h2⟩
    · obtain ⟨mc, hmc, h'⟩ := front_checkBlockCtors_mem hrest A hA cA hcA
      exact ⟨mc, List.mem_cons_of_mem _ hmc, h'⟩

theorem front_declCtorRunJ_core {J : Judgements md} {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    ConstantValCheckJ J env cvC cvCa ∧
    ∃ cbs cbody, cvCa.type.stripPis (nP + nF) = some (cbs, cbody) ∧
      Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true :=
  ⟨h.1, h.2.1⟩

theorem front_declCtorsRunJ_mem {J : Judgements md} {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (h : DeclCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    ∀ cA ∈ ctorsA, ∃ c ∈ cs, cA.2 = c.2 ∧ ∃ sorts,
      DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large c.1 c.2 cvTa cA.1 sorts := by
  obtain ⟨hlen, -, hall⟩ := h
  intro cA hcA
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
  have hjl : j < cs.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨hnF, sorts, -, hrun⟩ := hall j cs[j] cA (List.getElem?_eq_getElem hjl) hj
  exact ⟨cs[j], List.getElem_mem hjl, hnF, sorts, hrun⟩

theorem front_blockCtorsRunJ_inv {J : Judgements md} {env₀ env : Env md} {q : Ix.Kernel.BlockShape md}
    {l : List (Ix.Kernel.MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ctorsAs.length = l.length ∧
    ∀ (i : Nat) (mc : Ix.Kernel.MemberShape md × ConstantVal md), l[i]? = some mc →
      ∃ ctorsA sortss, ctorsAs[i]? = some ctorsA ∧
        DeclCtorsRunJ J env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx
          q.resSort q.isProp q.large mc.2 mc.1.ctors ctorsA sortss := by
  obtain ⟨hlen, -, hall⟩ := h
  refine ⟨hlen, fun i mc hmc => ?_⟩
  obtain ⟨ctorsA, sortss, hcA, -, hrun⟩ := hall i mc hmc
  exact ⟨ctorsA, sortss, hcA, hrun⟩

theorem front_blockCtorsRunJ_mem {J : Judgements md} {env₀ env : Env md} {q : Ix.Kernel.BlockShape md}
    {l : List (Ix.Kernel.MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ∀ A ∈ ctorsAs, ∀ cA ∈ A, ∃ mc ∈ l, ∃ c ∈ mc.1.ctors, cA.2 = c.2 ∧ ∃ sorts,
      DeclCtorRunJ J env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx q.resSort
        q.isProp q.large c.1 c.2 mc.2 cA.1 sorts := by
  obtain ⟨hlen, -, hall⟩ := h
  intro A hA cA hcA
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
  have hil : i < l.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨ctorsA, sortss, hcA', -, hcs⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
  obtain rfl : A = ctorsA := Option.some.inj (hi.symm.trans hcA')
  obtain ⟨c, hc, h1, h2⟩ := front_declCtorsRunJ_mem hcs cA hcA
  exact ⟨l[i], List.getElem_mem hil, c, hc, h1, h2⟩

end FrontInv

/-! ## The conses keep the store invariant -/

/-- A fresh well-formed constant that is neither a recursor nor a projection table keeps the
store invariant. -/
theorem front_storeInv_cons {env : Env md} {c : ConstantInfo md} (h : StoreInv env)
    (hfresh : env.find? c.name = none) (hwf : Ix.Kernel.ConstWF ⟨c :: env.consts⟩ c)
    (hrec : ∀ cv mI rP rules, c ≠ .recInfo cv mI rP rules)
    (hproj : ∀ tbl, c ≠ .projInfo tbl) : StoreInv ⟨c :: env.consts⟩ :=
  ⟨Ix.Kernel.EnvWF.cons h.wf hwf,
    Ix.Kernel.RecCtorsStored.cons h.rec_ctors hfresh
      (fun cv mI rP rules heq => absurd heq (hrec cv mI rP rules)),
    Ix.Kernel.Verify.ProjOkT.cons h.proj_ok hfresh (fun tbl heq => absurd heq (hproj tbl))⟩

/-- **The formers' conses keep the store invariant**, each fresh, distinctly named and closed,
its telescope stripping at the parameter count. -/
theorem front_storeInv_consBlockInds {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md}, StoreInv env →
      (cvTas.map (·.name)).Nodup →
      (∀ cv ∈ cvTas, env.find? cv.name = none) →
      (∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
        cv.type.allLevelParamsDefined cv.levelParams = true ∧
        cv.type.constsResolve env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
        (cv.type.stripPis p₁.nP).isSome = true) →
      StoreInv (Ix.Kernel.consBlockInds p₁ isRec cvTas i env)
  | [], _, _, h, _, _, _ => h
  | cv :: rest, i, env, h, hnd, hfresh, hwf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Ix.Kernel.consBlockInds]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwf cv List.mem_cons_self
    have hf : env.find? cv.name = none := hfresh cv List.mem_cons_self
    have hS : StoreInv (⟨.indInfo cv (Ix.Kernel.blockCapsAt p₁ i isRec) :: env.consts⟩ : Env md) :=
      ⟨Ix.Kernel.envWF_cons_blockInd h.wf h1 h2 h3 h4 h5,
        Ix.Kernel.RecCtorsStored.cons h.rec_ctors hf (fun _ _ _ _ heq => nomatch heq),
        Ix.Kernel.Verify.ProjOkT.cons h.proj_ok hf (fun _ heq => nomatch heq)⟩
    refine front_storeInv_consBlockInds hS hnd.2 (fun c hc => ?_) (fun c hc => ?_)
    · rw [Ix.Kernel.Env.find?_cons, if_neg]
      · exact hfresh c (List.mem_cons_of_mem _ hc)
      · intro he
        exact hnd.1 (List.mem_map.mpr ⟨c, hc, he.symm⟩)
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hwf c (List.mem_cons_of_mem _ hc)
      exact ⟨g1, g2, Ix.Kernel.Expr.constsResolve_mono g3, g4, g5⟩

/-- **One member's constructors' conses keep the store invariant**, each fresh and closed. -/
theorem front_storeInv_consSumCtors {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {env : Env md}, StoreInv env →
      (ctorsA.map (·.1.name)).Nodup →
      (∀ c ∈ ctorsA, env.find? c.1.name = none) →
      (∀ c ∈ ctorsA, c.1.type.hasFvar = false ∧
        c.1.type.allLevelParamsDefined c.1.levelParams = true ∧
        c.1.type.constsResolve env = true ∧ c.1.type.looseBVarsBounded 0 = true) →
      StoreInv (Ix.Kernel.consSumCtors nP ctorsA env)
  | [], _, h, _, _, _ => h
  | c :: cs, env, h, hnd, hfresh, hty => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Ix.Kernel.consSumCtors]
    obtain ⟨h1, h2, h3, h4⟩ := hty c List.mem_cons_self
    refine front_storeInv_consSumCtors
      (front_storeInv_cons (c := .ctorInfo c.1 nP c.2) h (hfresh c List.mem_cons_self)
        (Ix.Kernel.structConstWF h1 h2 (Ix.Kernel.Expr.constsResolve_mono h3) h4
          (fun _ _ _ heq => nomatch heq) (fun _ _ _ _ heq => nomatch heq))
        (fun _ _ _ _ heq => nomatch heq) (fun _ heq => nomatch heq))
      hnd.2 (fun c' hc' => ?_) (fun c' hc' => ?_)
    · rw [Ix.Kernel.Env.find?_cons, if_neg]
      · exact hfresh c' (List.mem_cons_of_mem _ hc')
      · intro he
        exact hnd.1 (List.mem_map.mpr ⟨c', hc', he.symm⟩)
    · obtain ⟨g1, g2, g3, g4⟩ := hty c' (List.mem_cons_of_mem _ hc')
      exact ⟨g1, g2, Ix.Kernel.Expr.constsResolve_mono g3, g4⟩

/-- **The members' constructors' conses keep the store invariant**, the block's constructor
names distinct, each fresh and closed. -/
theorem front_storeInv_consBlockCtors {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal md × Nat))} {env : Env md}, StoreInv env →
      ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup →
      (∀ A ∈ ctorsAs, ∀ c ∈ A, env.find? c.1.name = none) →
      (∀ A ∈ ctorsAs, ∀ c ∈ A, c.1.type.hasFvar = false ∧
        c.1.type.allLevelParamsDefined c.1.levelParams = true ∧
        c.1.type.constsResolve env = true ∧ c.1.type.looseBVarsBounded 0 = true) →
      StoreInv (Ix.Kernel.consBlockCtors nP ctorsAs env)
  | [], _, h, _, _, _ => h
  | A :: rest, env, h, hnd, hfresh, hty => by
    simp only [List.map_cons, List.flatten_cons] at hnd
    obtain ⟨hndA, hndR, hcross⟩ := List.nodup_append.mp hnd
    simp only [Ix.Kernel.consBlockCtors]
    refine front_storeInv_consBlockCtors
      (front_storeInv_consSumCtors h hndA (hfresh A List.mem_cons_self) (hty A List.mem_cons_self))
      hndR (fun B hB c hc => ?_) (fun B hB c hc => ?_)
    · rw [Ix.Kernel.Semantics.consSumCtors_find?_of_not_mem]
      · exact hfresh B (List.mem_cons_of_mem _ hB) c hc
      · intro hm
        exact hcross _ hm _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hB,
          List.mem_map_of_mem hc⟩) rfl
    · obtain ⟨g1, g2, g3, g4⟩ := hty B (List.mem_cons_of_mem _ hB) c hc
      exact ⟨g1, g2, Ix.Kernel.constsResolve_consSumCtors g3, g4⟩

/-- A consed former is found at its own record, when the formers' names are distinct. -/
theorem front_consBlockInds_find?_mem {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md} {cv : ConstantVal md},
      (cvTas.map (·.name)).Nodup → cv ∈ cvTas →
      ∃ caps, (Ix.Kernel.consBlockInds p₁ isRec cvTas i env).find? cv.name
        = some (.indInfo cv caps)
  | [], _, _, _, _, hc => nomatch hc
  | c :: rest, i, env, cv, hnd, hc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Ix.Kernel.consBlockInds]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨Ix.Kernel.blockCapsAt p₁ i isRec, ?_⟩
      rw [Ix.Kernel.Semantics.consBlockInds_find?_of_ne]
      · exact Ix.Kernel.Env.find?_cons_self _ _
      · intro c' hc' he
        exact hnd.1 (List.mem_map.mpr ⟨c', hc', he⟩)
    · exact front_consBlockInds_find?_mem hnd.2 hc'

/-! ## The constructors' stage of the uniform route -/

theorem blockRoute_storeInv_ctors {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e)
    {env : Env md} {p₀ p : Ix.Kernel.BlockParts md}
    {isRec : Bool} {env₁ : Env md} {cvTas : List (ConstantVal md)}
    {p₁ : Ix.Kernel.BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} (h : StoreInv env)
    (hndC : (p₀.allCtors.map (·.1.name)).Nodup) (hndM : p₀.memberNames.Nodup)
    (hInd : BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁)
    (hp : p = p₀.complete p₁)
    (hCtors : BlockCtorsRunJ J env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss) :
    StoreInv (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁) ∧
    (∀ A ∈ ctorsAs, ∀ cA ∈ A, Ix.Kernel.Expr.ctorTeleOk cA.1.type (p.nP + cA.2) = true) ∧
    (((ctorsAs.map (·.map (·.1.name))).flatten).Nodup) ∧
    (∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none) := by
  subst hp
  simp only [Ix.Kernel.BlockParts.complete] at hCtors ⊢
  obtain ⟨henv₁, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hlenCv, hmem₁, hnP₁, -, hform⟩ := front_blockIndsRunJ_formers hInd
  have hlenCv' : cvTas.length = p₁.members.length := by rw [hmem₁]; exact hlenCv
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfr₁ : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv'.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hndC
  -- the formers
  have hndT : (cvTas.map (·.name)).Nodup := by
    rw [hnT]; exact hndM
  have hS₁ : StoreInv env₁ := by
    rw [henv₁]
    refine front_storeInv_consBlockInds h hndT (fun cv hcv => (hfT cv hcv).1) ?_
    intro cv hcv
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcv
    have hjl : j < p₀.members.length := by
      rw [← hlenCv]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨cvT, cvTa, s, hj', -, -, -, hcc, bs, hstrip⟩ :=
      hform j p₀.members[j] (List.getElem?_eq_getElem hjl)
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    obtain ⟨g1, g2, g3, g4⟩ := front_constantValCheckJ_typeWF (hfr env) hcc
    refine ⟨g1, g2, g3, g4, ?_⟩
    rw [hnP₁]
    exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right _ _) (by rw [hstrip]; rfl)
  -- the constructors
  have hcmem := front_blockCtorsRunJ_mem hCtors
  refine ⟨front_storeInv_consBlockCtors hS₁ hndAll hfr₁ ?_, ?_, hndAll, hfr₁⟩
  · intro A hA cA hcA
    obtain ⟨mc, -, c, -, -, sorts, hdc⟩ := hcmem A hA cA hcA
    obtain ⟨hcc, -⟩ := front_declCtorRunJ_core hdc
    exact front_constantValCheckJ_typeWF (hfr env₁) hcc
  · intro A hA cA hcA
    obtain ⟨mc, -, c, -, hc2, sorts, hdc⟩ := hcmem A hA cA hcA
    obtain ⟨-, cbs, cbody, hstrip, hres⟩ := front_declCtorRunJ_core hdc
    simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
    rw [hc2]
    exact Ix.Kernel.Expr.ctorTeleOk_of hstrip hres.1.1

/-! ## The tables' stage -/

/-- **The tables' stage keeps the store invariant**: each table it adds is fresh, and every
entry of it carries its head data, which the member's former and constructor lookups give at
the environment it is consed onto. -/
theorem front_checkBlockTables_storeInv {q : Ix.Kernel.BlockShape md} :
    ∀ {l : List (Ix.Kernel.MemberShape md × List (ConstantVal md × Nat) × List (List Level) ×
        Level)} {X X₂ : Env md},
      Ix.Kernel.checkBlockTables (m := Ix.Kernel.CheckM md) q l X = .ok X₂ → StoreInv X →
      (∀ ms cA sorts s, (ms, [cA], [sorts], s) ∈ l → ms.nIdx = 0 →
        Ix.Kernel.reservedBasisNames.contains ms.cvT.name = false ∧
        Ix.Kernel.reservedBasisNames.contains cA.1.name = false ∧
        (∃ (cvT : ConstantVal md) (caps : Ix.Kernel.IndCaps md),
          X.find? ms.cvT.name = some (.indInfo cvT caps) ∧ cvT.levelParams = q.lps ∧
          ∃ bs, cvT.type.stripPis q.nP = some (bs, .sort s)) ∧
        X.find? cA.1.name = some (.ctorInfo cA.1 q.nP cA.2) ∧ cA.1.levelParams = q.lps ∧
        ∃ bs, cA.1.type.stripPis (q.nP + cA.2) = some (bs,
          Expr.mkAppN (.const ms.cvT.name (q.lps.map .param))
            ((List.range q.nP).map fun k => .bvar (cA.2 + q.nP - 1 - k)))) →
      StoreInv X₂
  | [], X, X₂, h, hS, _ => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hS
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h, hS, hhead => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    suffices hX : StoreInv X' ∧ ∀ {k : Key md} {x : ConstantInfo md},
        X.find? k = some x → X'.find? k = some x by
      obtain ⟨hS', hkeep⟩ := hX
      refine front_checkBlockTables_storeInv h hS' ?_
      intro ms' cA sorts s' hm hI
      obtain ⟨r1, r2, ⟨cvT, caps, hfT, hlT, hsT⟩, hfC, hlC, hsC⟩ :=
        hhead ms' cA sorts s' (List.mem_cons_of_mem _ hm) hI
      exact ⟨r1, r2, ⟨cvT, caps, hkeep hfT, hlT, hsT⟩, hkeep hfC, hlC, hsC⟩
    split at hX'
    · rename_i cA sorts
      split at hX'
      · rename_i hI
        have hI' : ms.nIdx = 0 := beq_iff_eq.mp hI
        obtain ⟨hrT, hrC, ⟨cvT, caps, hfT, hlT, hsT⟩, hfC, hlC, hsC⟩ :=
          hhead ms cA sorts s List.mem_cons_self hI'
        have hwf := Ix.Kernel.direct_table_wf hS.wf hX'
        obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        refine ⟨⟨hwf, Ix.Kernel.RecCtorsStored.cons hS.rec_ctors hfresh
          (fun _ _ _ _ heq => nomatch heq), Ix.Kernel.Verify.ProjOkT.cons hS.proj_ok hfresh ?_⟩,
          fun hx => Ix.Kernel.Env.find?_cons_of_fresh hfresh hx⟩
        intro tbl heq i hi
        obtain rfl := ConstantInfo.projInfo.inj heq
        exact ⟨hrT, hrC, hi, ⟨cvT, caps, Ix.Kernel.Env.find?_cons_of_fresh hfresh hfT, hlT, hsT⟩,
          ⟨cA.1, Ix.Kernel.Env.find?_cons_of_fresh hfresh hfC, hlC, hsC⟩,
          Or.inl (Nat.le_refl 1)⟩
      · obtain rfl := Except.ok.inj hX'
        exact ⟨hS, id⟩
    · obtain rfl := Except.ok.inj hX'
      exact ⟨hS, id⟩

theorem blockRoute_storeInv_tables {env : Env md} {p₀ p : Ix.Kernel.BlockParts md}
    {nPd : Nat} {block : List (ConstantInfo md)} (hdp : Ix.Kernel.blockParts? nPd block = some p₀)
    {J : Judgements md}
    {isRec : Bool} {env₁ : Env md}
    {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (hndC : (p₀.allCtors.map (·.1.name)).Nodup) (hndM : p₀.memberNames.Nodup)
    (hInd : BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁)
    (hp : p = p₀.complete p₁)
    (hCtors : BlockCtorsRunJ J env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss)
    {envR env₂ : Env md} (hR : StoreInv envR)
    (hkeep : ∀ n c, (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁).find? n = some c →
      envR.find? n = some c)
    (hTbl : Ix.Kernel.checkBlockTables (m := Ix.Kernel.CheckM md) p.toBlockShape
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))) envR = .ok env₂) :
    StoreInv env₂ := by
  subst hp
  simp only [Ix.Kernel.BlockParts.complete] at hCtors hTbl hkeep
  obtain ⟨-, -, -, hlpsM, -, hlpsC, -⟩ := Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hdp)
  obtain ⟨henv₁, ⟨s0, ss, hp₁⟩, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hlenCv, hmem₁, hnP₁, hlps₁, hform⟩ := front_blockIndsRunJ_formers hInd
  have hlenCv' : cvTas.length = p₁.members.length := by rw [hmem₁]; exact hlenCv
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfr₁ : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv'.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hndC
  have hndT : (cvTas.map (·.name)).Nodup := by
    rw [hnT]; exact hndM
  obtain ⟨-, hcinv⟩ := front_blockCtorsRunJ_inv hCtors
  refine front_checkBlockTables_storeInv hTbl hR ?_
  intro ms cA sorts s hm hI
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  simp only [List.getElem?_zip_eq_some] at hi
  obtain ⟨hmsi, hAi, -, hsi⟩ := hi
  have hms₀ : p₀.members[i]? = some ms := by rw [← hmem₁]; exact hmsi
  have hmsM : ms ∈ p₀.members := List.mem_of_getElem? hms₀
  obtain ⟨hlpT, hrT⟩ := hlpsM ms hmsM
  -- the former
  obtain ⟨cvT, cvTa, s', hcvi, hs'i, hTn, hTl, hcc, bs, hstrip⟩ := hform i ms hms₀
  obtain rfl : s' = s := Option.some.inj (hs'i.symm.trans hsi)
  obtain ⟨-, -, -, -, -, -, _, _, _, -, -, -, -, -, hcvEq⟩ := hcc.inv
  have hTan : cvTa.name = cvT.name := by rw [hcvEq]
  have hTal : cvTa.levelParams = cvT.levelParams := by rw [hcvEq]
  obtain ⟨caps, hfT₁⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
    (env := env) hndT (List.mem_of_getElem? hcvi)
  rw [← henv₁, hTan, hTn] at hfT₁
  have hfT₂ := consBlockCtors_find?_of_base (nP := p₁.nP) hfr₁ hfT₁
  -- the constructor
  have hzi : (p₁.members.zip cvTas)[i]? = some (ms, cvTa) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨hmsi, hcvi⟩
  obtain ⟨A', S', hA', hdcs⟩ := hcinv i (ms, cvTa) hzi
  obtain rfl : A' = [cA] := Option.some.inj (hA'.symm.trans hAi)
  obtain ⟨c, hc, hc2, sorts', hdc⟩ := front_declCtorsRunJ_mem hdcs cA List.mem_cons_self
  obtain ⟨hcc', cbs, cbody, hcstrip, hres⟩ := front_declCtorRunJ_core hdc
  obtain ⟨-, hrC, -, -, -, -, _, _, _, -, -, -, -, -, hcvEq'⟩ := hcc'.inv
  have hCan : cA.1.name = c.1.name := by rw [hcvEq']
  have hCal : cA.1.levelParams = c.1.levelParams := by rw [hcvEq']
  have hcAll : c ∈ p₀.allCtors := by
    unfold Ix.Kernel.BlockShape.allCtors
    exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map_of_mem hmsM, hc⟩
  obtain ⟨hlpC, -⟩ := hlpsC c hcAll
  have hfC := consBlockCtors_find?_mem (nP := p₁.nP) (env := env₁) hndAll
    (List.mem_of_getElem? hAi) (List.mem_cons_self (a := cA))
  simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
  obtain ⟨es, hes, hesl⟩ := Ix.Kernel.residual_shape hres.1.1 hres.2 hres.1.2
  rw [hI] at hesl
  have hes0 : es = [] := List.eq_nil_of_length_eq_zero hesl
  refine ⟨hrT, by rw [hCan]; exact hrC, ⟨cvTa, caps, hkeep _ _ hfT₂, ?_, ?_⟩,
    hkeep _ _ hfC, ?_, cbs, ?_⟩
  · rw [hTal, hTl, hlpT, hlps₁]
  · rw [hI, Nat.add_zero] at hstrip
    rw [hnP₁]; exact ⟨bs, hstrip⟩
  · rw [hCal, hlpC, hlps₁]
  · rw [← hc2] at hcstrip
    rw [hcstrip, hes, hes0, List.append_nil, hc2]
    rfl


/-! ## List and environment helpers -/

theorem rec_forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, Ix.Kernel.Semantics.Forall₂ R l₁ l₂ →
      ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => nomatch hb
  | _, _, .cons hab hrest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := rec_forall₂_mem_right hrest b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The rule-less recursors' cons finds exactly its own names and what the environment below
finds. -/
theorem rec_bare_isSome {q : Ix.Kernel.BlockShape md} {n : Key md} :
    ∀ {m : Nat} {L : List (ConstantVal md × Nat)} {env : Env md},
      ((Ix.Kernel.consBlockRecsBare q m L env).find? n).isSome = true ↔
        n ∈ L.map (·.1.name) ∨ (env.find? n).isSome = true
  | _, [], _ => by simp [Ix.Kernel.consBlockRecsBare]
  | m, (cv, k) :: rest, env => by
    rw [Ix.Kernel.consBlockRecsBare, rec_bare_isSome, Ix.Kernel.Env.find?_cons]
    have hn : (ConstantInfo.recInfo cv (q.majorIdxAt m) (q.rulePrefixAt m) [] :
        ConstantInfo md).name = cv.name := rfl
    rw [hn]
    by_cases h : cv.name = n
    · subst h; simp
    · have h' : ¬ n = cv.name := fun e => h e.symm
      simp [h, h']

/-- The cons of the recursors at a rules function, inverted: a constant found above the
recursors is one of them, at its rules, or was stored below. -/
theorem rec_find?_consBlockRecsR_inv
    {R : Nat → ConstantVal md × List (Expr md) × Nat × List (ConstantVal md × Nat) →
      List (RecRule md)}
    {q : Ix.Kernel.BlockShape md} :
    ∀ {m : Nat} {rs : List (ConstantVal md × List (Expr md) × Nat × List (ConstantVal md × Nat))}
      {env : Env md} {n : Key md} {ci : ConstantInfo md},
      (Ix.Kernel.consBlockRecsR R q m rs env).find? n = some ci →
      env.find? n = some ci ∨
      ∃ (j : Nat) (r : ConstantVal md × List (Expr md) × Nat × List (ConstantVal md × Nat)),
        rs[j]? = some r ∧ n = r.1.name ∧
        ci = .recInfo r.1 (q.majorIdxAt (m + j)) (q.rulePrefixAt (m + j)) (R (m + j) r)
  | _, [], _, _, _, h => Or.inl h
  | m, r0 :: rest, env, n, ci, h => by
    rw [Ix.Kernel.consBlockRecsR] at h
    rcases rec_find?_consBlockRecsR_inv h with h' | ⟨j, r, hr, hn, hci⟩
    · rw [Ix.Kernel.Env.find?_cons] at h'
      split at h'
      next heq =>
        refine Or.inr ⟨0, r0, rfl, heq.symm, ?_⟩
        rw [Nat.add_zero]
        exact (Option.some.inj h').symm
      next => exact Or.inl h'
    · refine Or.inr ⟨j + 1, r, hr, hn, ?_⟩
      rw [show m + (j + 1) = m + 1 + j from by omega]
      exact hci

/-! ## The generated stage's majors and names -/

/-- Each class with its table entries keeps the class's constructors and parameter count. -/
theorem rec_classesNfs_major {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env : Env md} {p : Ix.Kernel.BlockShape md} {formerTys : List (Expr md)}
    {tbl : List (Ix.Kernel.NestCtorNf md)} :
    ∀ {Ms Ms' : List (Ix.Kernel.TargetMajor md)},
      Ix.Kernel.classesNfs ops env p formerTys tbl Ms = .ok Ms' →
      ∀ M' ∈ Ms', ∃ M ∈ Ms, M'.ctors = M.ctors ∧ M'.nPc = M.nPc
  | [], Ms', h, M', hM' => by
    simp only [Ix.Kernel.classesNfs, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact nomatch hM'
  | M :: Ms, Ms', h, M', hM' => by
    unfold Ix.Kernel.classesNfs at h
    obtain ⟨es, -, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain ⟨rest, hrest, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain rfl := Except.ok.inj h
    rcases List.mem_cons.mp hM' with rfl | hM'
    · exact ⟨M, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨N, hN, hc⟩ := rec_classesNfs_major hrest M' hM'
      exact ⟨N, List.mem_cons_of_mem _ hN, hc⟩

/-- The generated family's constants are the recursors' constants, in order. -/
theorem rec_classRecsRulesOk_fst {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {w : Ix.Kernel.StructWalkers md} {feT feR : Ix.Kernel.FEnv md} {g : Ix.Kernel.ClassGen md}
    {recOf : Nat → Option (Key md)} {pw : Ix.Kernel.PropWhen} :
    ∀ {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md))},
      Ix.Kernel.classRecsRulesOk ops w feT feR g recOf pw cvs cs = .ok out →
      out.map (·.1) = (cvs.zip cs).map (·.1)
  | cvG :: cvs, c :: cs, out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain ⟨rhss, -, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [List.map_cons, List.zip_cons_cons, rec_classRecsRulesOk_fst hxs]
  | [], [], out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain rfl := Except.ok.inj h
    rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

/-- **Every generated major's constructor is a class's, at the class's parameter count.** -/
theorem rec_majors {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {block : List (ConstantInfo md)} {envC : Env md} {p : Ix.Kernel.BlockParts md}
    {nested : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : Ix.Kernel.ClassRead md} {Ms : List (Ix.Kernel.TargetMajor md)}
    {cvTas : List (ConstantVal md)}
    {out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md))}
    (hRec : Ix.Kernel.checkBlockRec ops envC p nested params tbl rd Ms block cvTas = .ok out) :
    ∀ o ∈ out, ∀ cA ∈ o.2.1.ctors, ∃ M ∈ Ms, cA ∈ M.ctors ∧ M.nPc = o.2.1.nPc := by
  obtain ⟨R⟩ := Ix.Kernel.checkBlockRec_run hRec
  intro o ho cA hcA
  obtain ⟨c, hc⟩ := classRecsRulesOk_majors R.hrules o ho
  have hc' : o.2.1 = R.Ms.getD c default := hc
  rw [hc', List.getD_eq_getElem?_getD] at hcA ⊢
  cases hgi : R.Ms[c]? with
  | none => rw [hgi] at hcA; exact nomatch hcA
  | some M' =>
    rw [hgi, Option.getD_some] at hcA
    rw [Option.getD_some]
    obtain ⟨M, hM, h1, h2⟩ := rec_classesNfs_major R.hMs M' (List.mem_of_getElem? hgi)
    exact ⟨M, hM, h1 ▸ hcA, h2.symm⟩

/-- **One stored recursor of the checked family**: fresh at the constructors' environment, its
major's constructors the classes' at their parameter counts, its type closed, level-local,
resolving there and bounded, and each right-hand side closed, level-local, bounded and
resolving wherever the family's names and the constructors' environment are found. -/
theorem rec_entry {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {block : List (ConstantInfo md)} {envC : Env md} {p : Ix.Kernel.BlockParts md}
    {nested : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : Ix.Kernel.ClassRead md} {Ms : List (Ix.Kernel.TargetMajor md)}
    {cvTas : List (ConstantVal md)}
    {out out' : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md))}
    (hRec : Ix.Kernel.checkBlockRec ops envC p nested params tbl rd Ms block cvTas = .ok out)
    (hSt : Ix.Kernel.StoredRecsRun envC.find? p.toBlockShape rd block out out') :
    ∀ t ∈ out',
      envC.find? t.1.name = none ∧
      (∀ cA ∈ t.2.1.ctors, ∃ M ∈ Ms, cA ∈ M.ctors ∧ M.nPc = t.2.1.nPc) ∧
      (t.1.type.hasFvar = false ∧
        t.1.type.allLevelParamsDefined t.1.levelParams = true ∧
        t.1.type.constsResolve envC = true ∧
        t.1.type.looseBVarsBounded 0 = true) ∧
      ∀ rhs ∈ t.2.2, rhs.hasFvar = false ∧
        rhs.allLevelParamsDefined t.1.levelParams = true ∧
        (∀ E : Env md, (∀ n, (n ∈ out'.map (·.1.name) ∨ (envC.find? n).isSome = true) →
          (E.find? n).isSome = true) → rhs.constsResolve E = true) ∧
        rhs.looseBVarsBounded 0 = true := by
  obtain ⟨_, _, _, -, -, hl2, hnames, hacc⟩ := hSt.inv
  have hfr := checkBlockRec_freshAt hRec
  have hmaj := rec_majors hRec
  obtain ⟨R⟩ := Ix.Kernel.checkBlockRec_run hRec
  obtain ⟨hlenG, hallG⟩ := Ix.Kernel.classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := Ix.Kernel.classRecsRulesOk_run R.hrules
  have hfst := rec_classRecsRulesOk_fst R.hrules
  intro t ht
  obtain ⟨i, hti⟩ := List.getElem?_of_mem ht
  have hil : i < out.length := by
    have := (List.getElem?_eq_some_iff.mp hti).1; omega
  obtain ⟨g, hg⟩ : ∃ g, out[i]? = some g := ⟨out[i], List.getElem?_eq_getElem hil⟩
  obtain ⟨s, x, -, hx, hA, hxn, hxl, hxM, -, -⟩ := hacc i g hg
  rw [hti] at hx
  obtain rfl := Option.some.inj hx
  have hiR : i < p.toBlockShape.recs.length := by
    rw [hlenO] at hil; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i _ (List.getElem?_eq_getElem hiR)
  obtain ⟨rhss, hoi, hrules⟩ := hallO i cvG c hG hc
  rw [hg] at hoi
  obtain rfl := Option.some.inj hoi
  obtain ⟨-, -, -, sh, l, -, -, hl, -⟩ := hA
  obtain ⟨hbT, hbR⟩ := leanRecEq_built hl
  obtain ⟨tf1, tf2, tf3, tf4⟩ := Ix.Kernel.classConstOk_typeWF T.hcv
  refine ⟨?_, ?_, ⟨hbT.hasFvar_false, ?_, hbT.constsResolve_of envC tf3,
    hbT.looseBVarsBounded_of 0 tf4⟩, ?_⟩
  · rw [hxn]; exact (hfr _ (List.mem_of_getElem? hg)).1
  · intro cA hcA
    rw [hxM] at hcA ⊢
    exact hmaj _ (List.mem_of_getElem? hg) cA hcA
  · rw [hxl]; exact hbT.allLevelParamsDefined_of tf2
  · intro rhs hrhs
    obtain ⟨rG, hrG, hb⟩ := rec_forall₂_mem_right hbR rhs hrhs
    obtain ⟨hlenR, hallR⟩ := Ix.Kernel.classRulesOk_run hrules
    obtain ⟨jj, hjj⟩ := List.getElem?_of_mem hrG
    have hjl : jj < rhss.length := (List.getElem?_eq_some_iff.mp hjj).1
    rw [hlenR] at hjl
    obtain ⟨gen, rhs0, hr0, -, ⟨CR⟩⟩ := hallR jj _ (List.getElem?_eq_getElem hjl)
    rw [hjj] at hr0
    obtain rfl := Option.some.inj hr0
    refine ⟨hb.hasFvar_false, ?_, ?_, hb.looseBVarsBounded_of 0 (by rw [CR.hout]; exact CR.hbv)⟩
    · rw [hxl]; exact hb.allLevelParamsDefined_of CR.hlp
    · intro E hE
      apply hb.constsResolve_of E
      have h1 : rG.constsResolveF (Ix.Kernel.classFeR p.toBlockShape R.Ms R.cvGs rd.recCls
          (Ix.Kernel.mkFEnv envC)) = true := CR.hres
      rw [Ix.Kernel.classFeR, Ix.Kernel.consBlockRecsBareF_mkFEnv,
        Ix.Kernel.constsResolveF_eq] at h1
      refine Ix.Kernel.Expr.constsResolve_of_find (fun n hn => hE n ?_) h1
      rcases rec_bare_isSome.mp hn with h | h
      · left
        rw [hnames]
        have e1 : out.map (·.1.name) = (out.map (·.1)).map (·.name) := by
          simp only [List.map_map]; rfl
        rw [e1, hfst]
        simp only [List.map_map] at h ⊢
        refine (List.map_congr_left ?_) ▸ h
        rintro ⟨a, b⟩ -
        rfl
      · exact Or.inr h

/-! ## The recursors' cons keeps the store invariant -/

theorem blockRoute_storeInv_recs {J : Judgements md} (_hfr : ∀ e : Env md, JudgeFrames J e)
    {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} (_hops : OpsJudged ops J)
    {block : List (ConstantInfo md)} {envC : Env md} {p : Ix.Kernel.BlockParts md}
    {nested : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : Ix.Kernel.ClassRead md} {Ms : List (Ix.Kernel.TargetMajor md)}
    {cvTas : List (ConstantVal md)}
    {out out' : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md))}
    (hC : StoreInv envC)
    (hMs : ∀ M ∈ Ms, ∀ x ∈ M.ctors,
      envC.find? x.1.name = some (.ctorInfo x.1 M.nPc x.2) ∧
      Ix.Kernel.Expr.ctorTeleOk x.1.type (M.nPc + x.2) = true)
    (hRec : Ix.Kernel.checkBlockRec ops envC p nested params tbl rd Ms block cvTas = .ok out)
    (hSt : Ix.Kernel.StoredRecsRun envC.find? p.toBlockShape rd block out out')
    (hfire : ∀ (j : Nat) (t : ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md)),
      out'[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules envC.find? (·.constsResolve envC) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) :
    StoreInv (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p.toBlockShape 0 out'
      envC) ∧
    ∀ n c, envC.find? n = some c →
      (Ix.Kernel.consBlockRecsT envC.find? (·.constsResolve envC) p.toBlockShape 0 out'
        envC).find? n = some c := by
  have hent := rec_entry hRec hSt
  have hmemT : ∀ r ∈ Ix.Kernel.tgtRs out', ∃ t ∈ out',
      r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨t, ht, rfl⟩
  have hidxT : ∀ (j : Nat) (r : ConstantVal md × List (Expr md) × Nat ×
      List (ConstantVal md × Nat)), (Ix.Kernel.tgtRs out')[j]? = some r →
      ∃ t, out'[j]? = some t ∧ r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    intro j r hr
    simp only [Ix.Kernel.tgtRs, List.getElem?_map] at hr
    cases ho : out'[j]? with
    | none => rw [ho] at hr; exact nomatch hr
    | some t => rw [ho] at hr; exact ⟨t, rfl, (Option.some.inj hr).symm⟩
  have hfresh : ∀ r ∈ Ix.Kernel.tgtRs out', envC.find? r.1.name = none := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hmemT r hr
    exact (hent t ht).1
  rw [Ix.Kernel.consBlockRecsT_eq_R]
  have hkeep : ∀ (n : Key md) (c : ConstantInfo md), envC.find? n = some c →
      (Ix.Kernel.consBlockRecsR (Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC)
        p.toBlockShape (Ix.Kernel.tgtMajorsOf out')) p.toBlockShape 0 (Ix.Kernel.tgtRs out')
        envC).find? n = some c := by
    intro n c hf
    rw [Ix.Kernel.find?_consBlockRecsR_of_ne (fun r hr hh => by
      rw [hh, hfresh r hr] at hf; exact nomatch hf)]
    exact hf
  have hkeep' : ∀ (n : Key md) (ci : ConstantInfo md),
      (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) → envC.find? n = some ci →
      (Ix.Kernel.consBlockRecsR (Ix.Kernel.tgtRulesR envC.find? (·.constsResolve envC)
        p.toBlockShape (Ix.Kernel.tgtMajorsOf out')) p.toBlockShape 0 (Ix.Kernel.tgtRs out')
        envC).find? n = some ci :=
    fun n ci _ hf => hkeep n ci hf
  refine ⟨⟨?_, ?_, ?_⟩, hkeep⟩
  · -- well-formedness
    refine Ix.Kernel.envWF_consBlockRecsR hC.wf ?_ ?_
    · intro r hr
      obtain ⟨t, ht, rfl⟩ := hmemT r hr
      obtain ⟨-, -, ⟨a1, a2, a3, a4⟩, hrhs⟩ := hent t ht
      refine ⟨a1, a2, a3, a4, fun rhs hrhs' => ?_⟩
      obtain ⟨b1, b2, b3, b4⟩ := hrhs rhs hrhs'
      refine ⟨b1, b2, b3 _ (fun n hn => rec_bare_isSome.mpr ?_), b4⟩
      rcases hn with h | h
      · left
        have e : ((Ix.Kernel.tgtRs out').map fun r => (r.1, r.2.2.1)).map (·.1.name)
            = out'.map (·.1.name) := by
          simp only [Ix.Kernel.tgtRs, List.map_map]; rfl
        rw [e]; exact h
      · exact Or.inr h
    · intro j r hr rl hrl
      obtain ⟨i', cA, rhs, -, hrhs', rfl⟩ := Ix.Kernel.recRulesShape_tgt envC.find?
        (·.constsResolve envC) p.toBlockShape out' j r hr rl hrl
      refine ⟨List.mem_of_getElem? hrhs', fun lvls pins hf => ?_⟩
      have hf' : Ix.Kernel.tgtFireOf (·.constsResolve envC) p.toBlockShape
          (Ix.Kernel.tgtMajorsOf out') j r cA = .nested lvls pins := hf
      obtain ⟨n1, n2, n3, n4⟩ := Ix.Kernel.tgtFireOf_nested hf'
      exact ⟨n1, n2, fun pin hpin =>
        ⟨(n3 pin hpin).1, (n3 pin hpin).2.1, (n3 pin hpin).2.2.1, (n3 pin hpin).2.2.2⟩, n4⟩
  · -- the stored rules' constructors and bits
    intro n cv mI rP rules hf rl hrl
    rcases rec_find?_consBlockRecsR_inv hf with hbelow | ⟨j, r, hr, rfl, hci⟩
    · obtain ⟨h1, h2, h3⟩ := hC.rec_ctors n cv mI rP rules hbelow rl hrl
      exact ⟨Ix.Kernel.RuleCtorOk.mono hkeep' h1,
        fun hb => Ix.Kernel.recRuleKOf_mono hkeep' (h2 hb),
        fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep' (h3 hb)⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci
      rw [Nat.zero_add] at hrl ⊢
      obtain ⟨t, ht, rfl⟩ := hidxT j r hr
      have hM : Ix.Kernel.tgtMajorsOf out' j = t.2.1 := by
        simp [Ix.Kernel.tgtMajorsOf, List.getD_eq_getElem?_getD, ht]
      have hfi : rl.fire ≠ .inert :=
        hfire j t ht rl (by simpa [Ix.Kernel.tgtRulesR, hM] using hrl)
      obtain ⟨i, cA, rhs, hcA, -, rfl⟩ := Ix.Kernel.recRulesShape_tgt envC.find?
        (·.constsResolve envC) p.toBlockShape out' j _ hr _ hrl
      have hcA' : cA ∈ t.2.1.ctors := List.mem_of_getElem? hcA
      obtain ⟨M, hM', hcM, hnPc⟩ := (hent t (List.mem_of_getElem? ht)).2.1 cA hcA'
      obtain ⟨hfC, htele⟩ := hMs M hM' cA hcM
      rw [hnPc] at hfC htele
      refine ⟨⟨cA.1, ?_, ?_, ?_, hfi, ?_⟩,
        fun hb => Ix.Kernel.recRuleKOf_mono hkeep' (Bool.and_eq_true_iff.mp hb).2,
        fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep' hb⟩
      · show _ = some (ConstantInfo.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out' j).nPc cA.2)
        rw [hM]
        exact hkeep _ _ hfC
      · intro hpl
        show Ix.Kernel.Expr.recRulePlain _ _ _ _ _ = true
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
      · show Ix.Kernel.Expr.ctorTeleOk _ ((Ix.Kernel.tgtMajorsOf out' j).nPc + cA.2) = true
        rw [hM]
        exact htele
  · -- the projection tables
    intro n tbl' hf i hi
    rcases rec_find?_consBlockRecsR_inv hf with hbelow | ⟨j, r, -, -, hci⟩
    · exact Ix.Kernel.TowerHead.mono hkeep' (hC.proj_ok n tbl' hbelow i hi)
    · exact nomatch hci


/-! ## Telescope shapes

`pos_Sh n k e`: `e` has `k` leading syntactic `Π` binders and the residual is headed by a
constant or by a free variable of index at least `n`. The shape survives every operation
`nestCrest` and `nestFields` apply to a stored constructor type, which pins the number of
binders a successful frame walk opens to the constructor's own parameter count. -/

/-- A constant, or a free variable of index at least `n`. -/
def pos_hb (n : Nat) : Expr md → Bool
  | .const .. => true
  | .fvar i _ => decide (n ≤ i)
  | _ => false

/-- `k` leading `Π` binders, then a residual whose head satisfies `pos_hb n`. -/
def pos_Sh (n : Nat) : Nat → Expr md → Prop
  | 0, e => pos_hb n e.getAppFn = true
  | k + 1, .forallE _ b _ => pos_Sh n k b
  | _ + 1, _ => False

theorem pos_hb_mono {n n' : Nat} (hn : n' ≤ n) {e : Expr md} (h : pos_hb n e = true) :
    pos_hb n' e = true := by
  cases e <;> simp_all [pos_hb] <;> omega

theorem pos_Sh_mono {n n' : Nat} (hn : n' ≤ n) :
    ∀ (k : Nat) (e : Expr md), pos_Sh n k e → pos_Sh n' k e
  | 0, e, h => pos_hb_mono hn h
  | k + 1, e, h => by
    cases e <;> simp only [pos_Sh] at h ⊢
    exact pos_Sh_mono hn k _ h

/-- A head satisfying `pos_hb` is no `Π`. -/
theorem pos_hb_forallE {n : Nat} {a b : Expr md} {bm : BinderMeta} :
    pos_hb n (Expr.forallE a b bm).getAppFn = false := by
  simp [Expr.getAppFn, pos_hb]

theorem pos_Sh_of_strip {n : Nat} :
    ∀ (k : Nat) (ty : Expr md) (bs : List (Expr md × BinderMeta)) (body : Expr md),
      ty.stripPis k = some (bs, body) → pos_hb n body.getAppFn = true → pos_Sh n k ty
  | 0, ty, bs, body, hs, hb => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact hb
  | k + 1, ty, bs, body, hs, hb => by
    cases ty
    case forallE a b bm =>
      simp only [Expr.stripPis] at hs
      cases hk : b.stripPis k with
      | none => rw [hk] at hs; exact nomatch hs
      | some q =>
        rw [hk] at hs
        obtain ⟨bs', body'⟩ := q
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        exact pos_Sh_of_strip k b bs' body' hk hb
    all_goals simp [Expr.stripPis] at hs

theorem pos_Sh_of_ctorTeleOk {n k : Nat} {ty : Expr md} (h : Expr.ctorTeleOk ty k = true) :
    pos_Sh n k ty := by
  unfold Expr.ctorTeleOk at h
  split at h
  · rename_i bs body hs
    split at h
    · rename_i c us hfn
      exact pos_Sh_of_strip k ty bs body hs (by rw [hfn]; rfl)
    · exact nomatch h
  · exact nomatch h

/-! ### Level instantiation -/

theorem pos_hd_iLP {n : Nat} {ks : List LevelParam} {us : List Level} :
    ∀ e : Expr md, pos_hb n e.getAppFn = true →
      pos_hb n (e.instantiateLevelParams ks us).getAppFn = true
  | .app f a, h => by
    simp only [Expr.instantiateLevelParams, Expr.getAppFn] at h ⊢
    exact pos_hd_iLP f h
  | .const c vs, _ => by simp [Expr.instantiateLevelParams, Expr.getAppFn, pos_hb]
  | .fvar i t, h => by simpa [Expr.instantiateLevelParams, Expr.getAppFn, pos_hb] using h
  | .bvar _, h | .sort _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.getAppFn, pos_hb] at h

theorem pos_Sh_iLP {n : Nat} {ks : List LevelParam} {us : List Level} :
    ∀ (k : Nat) (e : Expr md), pos_Sh n k e → pos_Sh n k (e.instantiateLevelParams ks us)
  | 0, e, h => pos_hd_iLP e h
  | k + 1, e, h => by
    cases e <;> simp only [pos_Sh, Expr.instantiateLevelParams] at h ⊢
    exact pos_Sh_iLP k _ h

/-! ### Bound-variable instantiation -/

theorem pos_hd_inst {n : Nat} {v : Expr md} :
    ∀ (e : Expr md) (d : Nat), pos_hb n e.getAppFn = true →
      (e.instantiate1 v d).getAppFn = e.getAppFn
  | .app f a, d, h => by
    simp only [Expr.instantiate1, Expr.getAppFn] at h ⊢
    exact pos_hd_inst f d h
  | .const c vs, _, _ => by simp [Expr.instantiate1, Expr.getAppFn]
  | .fvar i t, _, _ => by simp [Expr.instantiate1, Expr.getAppFn]
  | .bvar _, _, h | .sort _, _, h | .lam _ _ _, _, h | .forallE _ _ _, _, h
  | .letE _ _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => by
    simp [Expr.getAppFn, pos_hb] at h

theorem pos_Sh_inst {n : Nat} {v : Expr md} :
    ∀ (k : Nat) (e : Expr md) (d : Nat), pos_Sh n k e → pos_Sh n k (e.instantiate1 v d)
  | 0, e, d, h => by
    show pos_hb n (e.instantiate1 v d).getAppFn = true
    rw [pos_hd_inst e d h]; exact h
  | k + 1, e, d, h => by
    cases e <;> simp only [pos_Sh, Expr.instantiate1] at h ⊢
    exact pos_Sh_inst k _ _ h

theorem pos_instPisWith {n : Nat} :
    ∀ (args : List (Expr md)) (k : Nat) (e e' : Expr md), pos_Sh n k e →
      instPisWith args e = some e' → args.length ≤ k ∧ pos_Sh n (k - args.length) e'
  | [], k, e, e', hs, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h
    simpa using hs
  | a :: as, k, e, e', hs, h => by
    cases e
    case forallE t b bm =>
      cases k with
      | zero =>
        have := pos_hb_forallE (n := n) (a := t) (b := b) (bm := bm)
        simp only [pos_Sh] at hs
        rw [hs] at this; exact nomatch this
      | succ k =>
        simp only [pos_Sh] at hs
        simp only [instPisWith] at h
        obtain ⟨hl, hs'⟩ := pos_instPisWith as k _ e' (pos_Sh_inst k b 0 hs) h
        refine ⟨by simp; omega, ?_⟩
        simpa using hs'
    all_goals simp [instPisWith] at h

/-! ### Whole-application replacement -/

theorem pos_hd_replaceApps {n : Nat} {f : Key md → List Level → Option (Expr md)} {b m : Nat}
    (hf : ∀ c us r, f c us = some r → pos_hb n r.getAppFn = true) :
    ∀ e : Expr md, pos_hb n e.getAppFn = true → pos_hb n (e.replaceApps f b m).getAppFn = true
  | .app a x, h => by
    simp only [Expr.replaceApps]
    cases hh : (Expr.app a x).appHole? f b m with
    | none =>
      simp only [Option.getD_none, Expr.getAppFn]
      simp only [Expr.getAppFn] at h
      exact pos_hd_replaceApps hf a h
    | some r =>
      simp only [Option.getD_some]
      unfold Expr.appHole? at hh
      cases hp : (Expr.app a x).phApp? b m with
      | none => rw [hp] at hh; exact nomatch hh
      | some q => rw [hp, Option.bind_some] at hh; exact hf _ _ _ hh
  | .const c vs, _ => by
    simp only [Expr.replaceApps]
    cases hh : (Expr.const c vs).appHole? f b m (md := md) with
    | none => simp [Expr.getAppFn, pos_hb]
    | some r =>
      simp only [Option.getD_some]
      unfold Expr.appHole? at hh
      cases hp : (Expr.const c vs).phApp? b m (md := md) with
      | none => rw [hp] at hh; exact nomatch hh
      | some q => rw [hp, Option.bind_some] at hh; exact hf _ _ _ hh
  | .fvar i t, h => by simpa [Expr.replaceApps] using h
  | .bvar _, h | .sort _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.getAppFn, pos_hb] at h

theorem pos_Sh_replaceApps {n : Nat} {f : Key md → List Level → Option (Expr md)} {b m : Nat}
    (hf : ∀ c us r, f c us = some r → pos_hb n r.getAppFn = true) :
    ∀ (k : Nat) (e : Expr md), pos_Sh n k e → pos_Sh n k (e.replaceApps f b m)
  | 0, e, h => pos_hd_replaceApps hf e h
  | k + 1, e, h => by
    cases e <;> simp only [pos_Sh, Expr.replaceApps] at h ⊢
    exact pos_Sh_replaceApps hf k _ h

theorem pos_nestCanonSub_hb {names : List (Key md)} {us : List Level} {n : Nat} :
    ∀ c vs r, nestCanonSub names us n c vs = some r → pos_hb n r.getAppFn = true := by
  intro c vs r h
  unfold nestCanonSub at h
  split at h
  · cases hi : names.findIdx? (· == c) with
    | none => rw [hi] at h; exact nomatch h
    | some j =>
      rw [hi, Option.map_some, Option.some.injEq] at h
      subst h
      simp [Expr.getAppFn, pos_hb]
  · exact nomatch h

/-! ### Free-variable replacement at a key -/

theorem pos_hd_replaceFVars {ds holes : List (Expr md)}
    (hh : ∀ x ∈ holes, ∃ i t, x = Expr.fvar i t) :
    ∀ e : Expr md, pos_hb ds.length e.getAppFn = true →
      pos_hb 0 (e.replaceFVars (nestKeyMap ds holes)).getAppFn = true
  | .app a x, h => by
    simp only [Expr.replaceFVars, Expr.getAppFn] at h ⊢
    exact pos_hd_replaceFVars hh a h
  | .const c vs, _ => by simp [Expr.replaceFVars, Expr.getAppFn, pos_hb]
  | .fvar i t, h => by
    simp only [Expr.getAppFn, pos_hb, decide_eq_true_eq] at h
    simp only [Expr.replaceFVars, nestKeyMap]
    rw [if_neg (by omega)]
    cases hg : holes[i - ds.length]? with
    | none => simp [Expr.getAppFn, pos_hb]
    | some y =>
      obtain ⟨j, t', rfl⟩ := hh y (List.mem_of_getElem? hg)
      simp [Expr.getAppFn, pos_hb]
  | .bvar _, h | .sort _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.getAppFn, pos_hb] at h

theorem pos_Sh_replaceFVars {ds holes : List (Expr md)}
    (hh : ∀ x ∈ holes, ∃ i t, x = Expr.fvar i t) :
    ∀ (k : Nat) (e : Expr md), pos_Sh ds.length k e →
      pos_Sh 0 k (e.replaceFVars (nestKeyMap ds holes))
  | 0, e, h => pos_hd_replaceFVars hh e h
  | k + 1, e, h => by
    cases e <;> simp only [pos_Sh, Expr.replaceFVars] at h ⊢
    exact pos_Sh_replaceFVars hh k _ h

/-! ### A constructor at a key -/

theorem pos_nestPhs_length (n : Nat) : (nestPhs n : List (Expr md)).length = n := by
  simp [nestPhs]

/-- A stored constructor type of `j` binders, put at a key with `ds.length` parameters and
frame holes for its group: the result keeps `j - ds.length` binders. -/
theorem pos_nestCrest_sh {names : List (Key md)} {us : List Level} {ds holes : List (Expr md)}
    (hh : ∀ x ∈ holes, ∃ i t, x = Expr.fvar i t) {j : Nat} {T crest : Expr md}
    (hT : pos_Sh ds.length j T) (h : nestCrest names us ds holes T = some crest) :
    ds.length ≤ j ∧ pos_Sh 0 (j - ds.length) crest := by
  unfold nestCrest nestCanonCrest at h
  cases hI : instPisWith (nestPhs ds.length) T with
  | none => rw [hI] at h; exact nomatch h
  | some e' =>
    rw [hI] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hl, hs⟩ := pos_instPisWith _ j T e' hT hI
    rw [pos_nestPhs_length] at hl hs
    exact ⟨hl, pos_Sh_replaceFVars hh _ _
      (pos_Sh_replaceApps pos_nestCanonSub_hb _ _ hs)⟩

theorem pos_nestFields_sh
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)} {base : Nat} {err : CheckError md} :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md) (k : Nat) r, pos_Sh 0 k cur →
      nestFields rec prog base err nF j cur st = .ok r → nF ≤ k ∧ pos_Sh 0 (k - nF) r.2.2.1
  | 0, _, cur, st, k, r, hs, h => by
    simp only [nestFields, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨Nat.zero_le _, by simpa using hs⟩
  | nF + 1, j, cur, st, k, r, hs, h => by
    cases cur
    case forallE a b bm =>
      cases k with
      | zero =>
        have := pos_hb_forallE (n := 0) (a := a) (b := b) (bm := bm)
        simp only [pos_Sh] at hs
        rw [hs] at this; exact nomatch this
      | succ k =>
        simp only [pos_Sh] at hs
        simp only [nestFields, bind, Except.bind] at h
        split at h
        · simp at h
        rename_i v hv
        obtain ⟨kk, nd, st₁⟩ := v
        dsimp only at h
        split at h
        · simp at h
        rename_i v₂ hv₂
        obtain ⟨ks, nds, res, st₂⟩ := v₂
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hs'⟩ := pos_nestFields_sh nF (j + 1) _ st₁ k _ (pos_Sh_inst k b 0 hs) hv₂
        refine ⟨by omega, ?_⟩
        simpa [Nat.add_sub_add_right] using hs'
    all_goals simp [nestFields, throw, throwThe, MonadExceptOf.throw] at h

theorem pos_resHead_sh {k : Nat} {cur : Expr md} (hs : pos_Sh 0 k cur)
    (h : nestResHead cur = true) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases cur <;> simp only [pos_Sh] at hs
    simp [nestResHead, Expr.getAppFn] at h

/-- **A frame's constructors are at the key's parameter count**: every constructor a
successful `nestCtors` run walks at the key parameters `ds`, under frame holes that are
free variables, whose type has `nPs + nF` binders before a constant-headed residual, has
`nPs = ds.length`. -/
theorem pos_nestCtors_sh {ctx : NestCtx md} {ops : CheckerOps md (CheckM md)} {env : Env md}
    {recC : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)} {hi : Nat} {us : List Level} {ds : List (Expr md)}
    {names : List (Key md)} {holes : List (Expr md)}
    (hh : ∀ x ∈ holes, ∃ i t, x = Expr.fvar i t) :
    ∀ (cs : List (ConstantVal md × Nat)) (st : NestState md) r,
      nestCtors ctx ops env recC prog hi us ds names holes cs st = .ok r →
      ∀ x ∈ cs, ∀ nPs, Expr.ctorTeleOk x.1.type (nPs + x.2) = true → nPs = ds.length
  | [], _, _, _, x, hx, _, _ => nomatch hx
  | (cv, nF) :: cs, st, r, h, x, hx, nPs, htele => by
    simp only [nestCtors, bind, Except.bind] at h
    have hnd : LevelParam.nodup cv.levelParams = true := by
      rcases hb : LevelParam.nodup cv.levelParams
      · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    simp only [hnd, ↓reduceIte] at h
    split at h
    · simp at h
    rename_i crest hcrest
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨ks, nds, cur, st₁⟩ := v
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · rename_i hok
      rcases List.mem_cons.mp hx with rfl | hx
      · have hT : pos_Sh ds.length (nPs + nF) (cv.type.instantiateLevelParams cv.levelParams us) :=
          pos_Sh_iLP _ _ (pos_Sh_of_ctorTeleOk htele)
        obtain ⟨hl, hc⟩ := pos_nestCrest_sh hh hT (unwrapOr_ok hcrest)
        obtain ⟨hl', hc'⟩ := pos_nestFields_sh _ _ _ _ _ _ hc hv
        have hz := pos_resHead_sh hc' (by
          simp only [Bool.and_eq_true] at hok; exact hok.1)
        omega
      · split at h
        · simp at h
        rename_i r₂ hr₂
        exact pos_nestCtors_sh hh cs _ _ hr₂ x hx nPs htele
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## The cache's keys

`pos_KeyOk ctx k`: every constructor of the container `k.cname` is stored at the key's
parameter count `k.ds.length`. Every accepted key satisfies it: a key is accepted only after
its frame walked all of its group's constructors at the key's parameters. -/

/-- Every constructor of the key's container is stored at the key's parameter count, its
type a telescope of that many parameters and its fields before a constant-headed residual. -/
def pos_KeyOk (ctx : NestCtx md) (k : NestKey md) : Prop :=
  ∀ nPc L, nestContainer ctx k.cname = some (nPc, L) → ∀ x ∈ L,
    ∃ n, ctx.find? n = some (.ctorInfo x.1 k.ds.length x.2) ∧
      Expr.ctorTeleOk x.1.type (k.ds.length + x.2) = true

/-- Every cached key satisfies `pos_KeyOk`. -/
def pos_StOk (ctx : NestCtx md) (st : NestState md) : Prop :=
  ∀ k ∈ st.keys.toList, pos_KeyOk ctx k

/-- A walk function preserves `pos_StOk`. -/
def pos_WalkOk (ctx : NestCtx md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)) : Prop :=
  ∀ prog d kb e st r, pos_StOk ctx st → rec prog d kb e st = .ok r → pos_StOk ctx r.2.2

/-- A constructor entry of an inductive is the stored constructor, its type stripping to a
constant-headed residual at its own counts. -/
theorem pos_nestCtorEntry_tele {C : Key md} {ci : ConstantInfo md}
    {e : (ConstantVal md) × Nat × Nat} (h : nestCtorEntry C ci = some e) :
    ci = .ctorInfo e.1 e.2.1 e.2.2 ∧ Expr.ctorTeleOk e.1.type (e.2.1 + e.2.2) = true := by
  unfold nestCtorEntry at h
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

/-- A container's constructors are stored constructors whose types strip at their own counts
to constant-headed residuals. -/
theorem pos_nestContainer_tele {ctx : NestCtx md} {C : Key md} {nP : Nat}
    {L : List ((ConstantVal md) × Nat)} (h : nestContainer ctx C = some (nP, L)) :
    ∀ x ∈ L, ∃ n nPc, ctx.find? n = some (.ctorInfo x.1 nPc x.2) ∧
      Expr.ctorTeleOk x.1.type (nPc + x.2) = true := by
  unfold nestContainer at h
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
        obtain ⟨rfl, ht⟩ := pos_nestCtorEntry_tele hn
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

theorem pos_nestContainer_congr {ctx ctx' : NestCtx md} (hf : ctx.find? = ctx'.find?)
    (C : Key md) : nestContainer ctx C = nestContainer ctx' C := by
  unfold nestContainer
  rw [hf]

theorem pos_nestGroupCtors_mem {ctx : NestCtx md} {nPc : Nat} :
    ∀ (cs : List (Key md)) (ctors : List (ConstantVal md × Nat)),
      nestGroupCtors (m := CheckM md) ctx nPc cs = .ok ctors →
      ∀ c ∈ cs, ∃ nPc' L, nestContainer ctx c = some (nPc', L) ∧ ∀ x ∈ L, x ∈ ctors
  | [], _, _, c, hc => nomatch hc
  | c :: cs, ctors, h, c', hc' => by
    simp only [nestGroupCtors, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    have hq' := unwrapOr_ok hq
    have hres : nestCtorsResolved ctx.find? c = true := by
      cases hc : nestCtorsResolved ctx.find? c
      · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    simp only [hres, ↓reduceIte] at h
    obtain ⟨nP', L⟩ := q
    dsimp only at h
    split at h
    · split at h
      · simp at h
      rename_i rest hr
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨nP', L, hq', fun x hx => List.mem_append_left _ hx⟩
      · obtain ⟨n₁, L₁, h₁, h₂⟩ := pos_nestGroupCtors_mem cs rest hr c' hc'
        exact ⟨n₁, L₁, h₁, fun x hx => List.mem_append_right _ (h₂ x hx)⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestGrowGroupAt_mem {eqLvl : Level → Level → CheckM md Bool}
    {ctx : NestCtx md} {hi : Nat} {us : List Level} {ds : List (Expr md)} :
    ∀ (cs : List (Key md)) (grp r : List (Key md × Expr md)),
      nestGrowGroupAt eqLvl ctx hi us ds cs grp = .ok r → ∀ p ∈ grp, p ∈ r
  | [], grp, r, h, p, hp => by
    simp only [nestGrowGroupAt, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hp
  | c :: cs, grp, r, h, p, hp => by
    simp only [nestGrowGroupAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    obtain ⟨nI, cty⟩ := q
    dsimp only at h
    exact pos_nestGrowGroupAt_mem cs _ r h p (List.mem_append_left _ hp)

theorem pos_nestGrowGroup_mem {ctx : NestCtx md} {hi : Nat} {us : List Level}
    {ds : List (Expr md)} :
    ∀ (cs : List (Key md)) (grp r : List (Key md × Expr md)),
      nestGrowGroup (m := CheckM md) ctx hi us ds cs grp = .ok r → ∀ p ∈ grp, p ∈ r
  | [], grp, r, h, p, hp => by
    simp only [nestGrowGroup, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hp
  | c :: cs, grp, r, h, p, hp => by
    simp only [nestGrowGroup, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    obtain ⟨nI, cty⟩ := q
    dsimp only at h
    exact pos_nestGrowGroup_mem cs _ r h p (List.mem_append_left _ hp)

theorem pos_nestAcceptGroup_mem {us : List Level} {ds : List (Expr md)} :
    ∀ (grp : List (Key md × Expr md)) (keys : Array (NestKey md)) (k : NestKey md),
      k ∈ (nestAcceptGroup us ds grp keys).toList → k ∈ keys.toList ∨ ∃ p ∈ grp, k = ⟨p.1, us, ds⟩
  | [], keys, k, h => .inl h
  | (c, ty) :: rest, keys, k, h => by
    unfold nestAcceptGroup at h
    rcases pos_nestAcceptGroup_mem rest _ k h with h | ⟨p, hp, rfl⟩
    · split at h
      · exact .inl h
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr ⟨(c, ty), List.mem_cons_self .., rfl⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

section Walk

variable {ctx : NestCtx md} {ops : CheckerOps md (CheckM md)} {env : Env md}

theorem pos_nestFields_ok
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {base : Nat} {err : CheckError md} :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md) r, pos_StOk ctx st →
      nestFields rec prog base err nF j cur st = .ok r → pos_StOk ctx r.2.2.2
  | 0, _, cur, st, r, hs, h => by
    simp only [nestFields, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hs
  | nF + 1, j, cur, st, r, hs, h => by
    cases cur
    case forallE a b bm =>
      simp only [nestFields, bind, Except.bind] at h
      split at h
      · simp at h
      rename_i v hv
      obtain ⟨kk, nd, st₁⟩ := v
      have hs₁ := hrec _ _ _ _ _ _ hs hv
      dsimp only at h
      split at h
      · simp at h
      rename_i v₂ hv₂
      obtain ⟨ks, nds, res, st₂⟩ := v₂
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact pos_nestFields_ok hrec nF (j + 1) _ st₁ (ks, nds, res, st₂) hs₁ hv₂
    all_goals simp [nestFields, throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestCtors_ok
    {recC : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ c, pos_WalkOk ctx (recC c)) {prog : List (NestHole md)} {hi : Nat}
    {us : List Level} {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)} :
    ∀ (cs : List (ConstantVal md × Nat)) (st : NestState md) r, pos_StOk ctx st →
      nestCtors ctx ops env recC prog hi us ds names holes cs st = .ok r → pos_StOk ctx r.2
  | [], st, r, hs, h => by
    simp only [nestCtors, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hs
  | (cv, nF) :: cs, st, r, hs, h => by
    simp only [nestCtors, bind, Except.bind] at h
    have hnd : LevelParam.nodup cv.levelParams = true := by
      rcases hb : LevelParam.nodup cv.levelParams
      · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    simp only [hnd, ↓reduceIte] at h
    split at h
    · simp at h
    rename_i crest hcrest
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨ks, nds, cur, st₁⟩ := v
    have hs₁ := pos_nestFields_ok (hrec crest) _ _ _ _ _ hs hv
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · split at h
      · simp at h
      rename_i r₂ hr₂
      obtain ⟨os, st₂⟩ := r₂
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact pos_nestCtors_ok hrec cs _ (os, st₂) (by exact hs₁) hr₂
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestFrame_ok
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {hi : Nat} {us : List Level}
    {ds : List (Expr md)} {nPc : Nat} {grp : List (Key md × Expr md)} {st r : NestState md}
    (hs : pos_StOk ctx st)
    (h : nestFrame ctx ops env rec prog hi us ds nPc grp st = .ok r) :
    pos_StOk ctx r ∧ ∀ p ∈ grp, pos_KeyOk ctx ⟨p.1, us, ds⟩ := by
  simp only [nestFrame, bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i ctors hgc
  split at h
  · simp at h
  rename_i v hv
  obtain ⟨outs, st₁⟩ := v
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨pos_nestCtors_ok (fun _ => hrec) _ _ _ hs hv, ?_⟩
  have hholes : ∀ x ∈ (grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty),
      ∃ i t, x = Expr.fvar i t := by
    intro x hx
    rw [List.mem_mapIdx] at hx
    obtain ⟨i, hi', rfl⟩ := hx
    exact ⟨_, _, rfl⟩
  intro p hp nPc' L hL x hx
  obtain ⟨nPc₁, L₁, hL₁, hsub⟩ :=
    pos_nestGroupCtors_mem _ ctors hgc p.1 (List.mem_map_of_mem hp)
  rw [hL, Option.some.injEq, Prod.mk.injEq] at hL₁
  obtain ⟨-, rfl⟩ := hL₁
  obtain ⟨n, nPs, hn, ht⟩ := pos_nestContainer_tele hL x hx
  have hP := pos_nestCtors_sh hholes ctors _ _ hv x (hsub x hx) nPs ht
  subst hP
  exact ⟨n, hn, ht⟩

theorem pos_nestContNew_ok
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestContNew ctx ops env rec prog kb n us ds nPc cty st = .ok r) :
    pos_StOk ctx r.2 ∧ pos_KeyOk ctx ⟨n, us, ds⟩ := by
  simp only [nestContNew, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i grp hgrow
  split at h
  · simp at h
  rename_i st₁ hfr
  have hmem := pos_nestGrowGroup_mem _ _ _ hgrow (n, cty) (List.mem_singleton_self _)
  obtain ⟨hs₁, hk⟩ := pos_nestFrame_ok hrec (by exact hs) hfr
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨?_, hk _ hmem⟩
  intro k hk'
  dsimp only at hk'
  split at hk'
  · rcases pos_nestAcceptGroup_mem grp _ k hk' with hk' | ⟨p, hp, rfl⟩
    · exact hs₁ k hk'
    · exact hk p hp
  · exact hs₁ k hk'

theorem pos_nestContKey_ok
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestContKey ctx ops env rec prog kb n us ds nPc cty st = .ok r) :
    pos_StOk ctx r.2 ∧ pos_KeyOk ctx ⟨n, us, ds⟩ := by
  unfold nestContKey at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hhit
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    simp only [Bool.and_eq_true] at hhit
    have hm : (⟨n, us, ds⟩ : NestKey md) ∈ st.keys := by simpa using hhit.2
    exact hs _ (by simpa using hm)
  · exact pos_nestContNew_ok hrec hs h

theorem pos_nestCont_ok
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {args : List (Expr md)} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestCont ctx ops env rec prog kb n us args st = .ok r) : pos_StOk ctx r.2 := by
  simp only [nestCont, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i q hq
  have hres : nestCtorsResolved ctx.find? n = true := by
    cases hc : nestCtorsResolved ctx.find? n
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  simp only [hres, ↓reduceIte] at h
  obtain ⟨nPc, L⟩ := q
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · simp at h
    rename_i ni hni
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h
    split at h
    · exact (pos_nestContKey_ok hrec hs h).1
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestPos_ok : ∀ fuel, pos_WalkOk ctx (nestPos ops env ctx fuel)
  | 0 => by
    intro prog _ d kb e st r h
    simp [nestPos, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1 => by
    intro prog dep kb e st r hs h
    have ih := pos_nestPos_ok fuel
    rw [nestPos] at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    rename_i w hw
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact hs
    cases w
    case forallE a b bm =>
      dsimp only at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · simp at h
      rename_i v hv
      obtain ⟨k, nb, st₁⟩ := v
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ih _ _ _ _ _ (k, nb, st₁) hs hv
    all_goals
      dsimp only at h
      split at h
      · split at h
        · split at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; exact hs
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp at h
        rename_i v hv
        obtain ⟨k, st₁⟩ := v
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact pos_nestCont_ok ih hs hv
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestRoot_ok (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md) r, pos_StOk ctx st →
      nestRoot ops env ctx holes css st = .ok r → pos_StOk ctx r.2
  | [], st, r, hs, h => by
    simp only [nestRoot, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hs
  | cs :: css, st, r, hs, h => by
    simp only [nestRoot, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨o, st₁⟩ := v
    have hs₁ := pos_nestCtors_ok (fun c => pos_nestPos_ok (whnfWalkFuel c)) _ _ _ hs hv
    dsimp only at h
    split at h
    · simp at h
    rename_i v₂ hv₂
    obtain ⟨os, st₂⟩ := v₂
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact pos_nestRoot_ok holes css _ (os, st₂) hs₁ hv₂

theorem pos_nestSeeds_ok :
    ∀ (ks : List (NestKey md × Nat)) (st r : NestState md), pos_StOk ctx st →
      nestSeeds ops env ctx ks st = .ok r → ∀ s ∈ ks, pos_KeyOk ctx s.1
  | [], _, _, _, _, s, hs => nomatch hs
  | (key, nPc) :: ks, st, r, hs, h, s, hsm => by
    simp only [nestSeeds, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i ni hni
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨k, st₁⟩ := v
    dsimp only at h
    obtain ⟨hs₁, hk⟩ := pos_nestContKey_ok (pos_nestPos_ok _) hs hv
    rcases List.mem_cons.mp hsm with rfl | hsm
    · exact hk
    · exact pos_nestSeeds_ok ks _ _ hs₁ h s hsm

theorem pos_blockNestCtx_find {p : BlockShape md} {cvTas : List (ConstantVal md)}
    {find? : Key md → Option (ConstantInfo md)} {holes : List (Expr md)}
    (h : blockNestCtx (m := CheckM md) p cvTas find? = .ok (ctx, holes)) :
    ctx.find? = find? := by
  simp only [blockNestCtx, bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem pos_checkBlockPositivity_ok {find? : Key md → Option (ConstantInfo md)}
    {p : BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {holes : List (Expr md)}
    {r : List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md}
    (hc : blockNestCtx (m := CheckM md) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (h : checkBlockPositivity ops env find? p cvTas ctorsAs = .ok r) : pos_StOk ctx r.2.2 := by
  simp only [checkBlockPositivity, bind, Except.bind] at h
  rw [hc] at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i v₂ hv₂
  obtain ⟨outs, st⟩ := v₂
  have hs := pos_nestRoot_ok holes ctorsAs {} _ (fun k hk => by simp at hk) hv₂
  dsimp only at h
  split at h
  · simp at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hs

theorem pos_nestContNewAt_ok {eqLvl : Level → Level → CheckM md Bool}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestContNewAt eqLvl ctx ops env rec prog kb n us ds nPc cty st = .ok r) :
    pos_StOk ctx r.2 ∧ pos_KeyOk ctx ⟨n, us, ds⟩ := by
  simp only [nestContNewAt, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i grp hgrow
  split at h
  · simp at h
  rename_i st₁ hfr
  have hmem := pos_nestGrowGroupAt_mem _ _ _ hgrow (n, cty) (List.mem_singleton_self _)
  obtain ⟨hs₁, hk⟩ := pos_nestFrame_ok hrec (by exact hs) hfr
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨?_, hk _ hmem⟩
  intro k hk'
  dsimp only at hk'
  split at hk'
  · rcases pos_nestAcceptGroup_mem grp _ k hk' with hk' | ⟨p, hp, rfl⟩
    · exact hs₁ k hk'
    · exact hk p hp
  · exact hs₁ k hk'

theorem pos_nestContKeyAt_ok {eqLvl : Level → Level → CheckM md Bool}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestContKeyAt eqLvl ctx ops env rec prog kb n us ds nPc cty st = .ok r) :
    pos_StOk ctx r.2 ∧ pos_KeyOk ctx ⟨n, us, ds⟩ := by
  unfold nestContKeyAt at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hhit
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    simp only [Bool.and_eq_true] at hhit
    have hm : (⟨n, us, ds⟩ : NestKey md) ∈ st.keys := by simpa using hhit.2
    exact hs _ (by simpa using hm)
  · exact pos_nestContNewAt_ok hrec hs h

theorem pos_nestContAt_ok {eqLvl : Level → Level → CheckM md Bool}
    {rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    (hrec : pos_WalkOk ctx rec) {prog : List (NestHole md)} {kb : Nat} {n : Key md}
    {us : List Level} {args : List (Expr md)} {st : NestState md}
    {r : NestFieldKind × NestState md} (hs : pos_StOk ctx st)
    (h : nestContAt eqLvl ctx ops env rec prog kb n us args st = .ok r) : pos_StOk ctx r.2 := by
  simp only [nestContAt, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i q hq
  have hres : nestCtorsResolved ctx.find? n = true := by
    cases hc : nestCtorsResolved ctx.find? n
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  simp only [hres, ↓reduceIte] at h
  obtain ⟨nPc, L⟩ := q
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · simp at h
    rename_i ni hni
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h
    split at h
    · exact (pos_nestContKeyAt_ok hrec hs h).1
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestPosAt_ok {eqLvl : Level → Level → CheckM md Bool} :
    ∀ fuel, pos_WalkOk ctx (nestPosAt eqLvl ops env ctx fuel)
  | 0 => by
    intro prog _ d kb e st r h
    simp [nestPosAt, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1 => by
    intro prog dep kb e st r hs h
    have ih := pos_nestPosAt_ok (eqLvl := eqLvl) fuel
    rw [nestPosAt] at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    rename_i w hw
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact hs
    cases w
    case forallE a b bm =>
      dsimp only at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · simp at h
      rename_i v hv
      obtain ⟨k, nb, st₁⟩ := v
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ih _ _ _ _ _ (k, nb, st₁) hs hv
    all_goals
      dsimp only at h
      split at h
      · split at h
        · split at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; exact hs
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp at h
        rename_i v hv
        obtain ⟨k, st₁⟩ := v
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact pos_nestContAt_ok ih hs hv
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem pos_nestRootAt_ok {eqLvl : Level → Level → CheckM md Bool} {rootFuel : Expr md → Nat}
    (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md) r, pos_StOk ctx st →
      nestRootAt eqLvl rootFuel ops env ctx holes css st = .ok r → pos_StOk ctx r.2
  | [], st, r, hs, h => by
    simp only [nestRootAt, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hs
  | cs :: css, st, r, hs, h => by
    simp only [nestRootAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨o, st₁⟩ := v
    have hs₁ := pos_nestCtors_ok (fun c => pos_nestPosAt_ok (eqLvl := eqLvl) (rootFuel c)) _ _ _ hs hv
    dsimp only at h
    split at h
    · simp at h
    rename_i v₂ hv₂
    obtain ⟨os, st₂⟩ := v₂
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact pos_nestRootAt_ok holes css _ (os, st₂) hs₁ hv₂

theorem pos_nestSeedsAt_ok {eqLvl : Level → Level → CheckM md Bool} {seedFuel : NestKey md → Nat} :
    ∀ (ks : List (NestKey md × Nat)) (st r : NestState md), pos_StOk ctx st →
      nestSeedsAt eqLvl seedFuel ops env ctx ks st = .ok r → ∀ s ∈ ks, pos_KeyOk ctx s.1
  | [], _, _, _, _, s, hs => nomatch hs
  | (key, nPc) :: ks, st, r, hs, h, s, hsm => by
    simp only [nestSeedsAt, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i ni hni
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h
    split at h
    · simp at h
    rename_i v hv
    obtain ⟨k, st₁⟩ := v
    dsimp only at h
    obtain ⟨hs₁, hk⟩ := pos_nestContKeyAt_ok (pos_nestPosAt_ok _) hs hv
    rcases List.mem_cons.mp hsm with rfl | hsm
    · exact hk
    · exact pos_nestSeedsAt_ok ks _ _ hs₁ h s hsm

theorem pos_checkBlockPositivityAt_ok {eqLvl : Level → Level → CheckM md Bool}
    {rootFuel : Expr md → Nat} {find? : Key md → Option (ConstantInfo md)}
    {p : BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {holes : List (Expr md)}
    {r : List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md}
    (hc : blockNestCtx (m := CheckM md) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (h : checkBlockPositivityAt eqLvl rootFuel ops env find? p cvTas ctorsAs = .ok r) :
    pos_StOk ctx r.2.2 := by
  simp only [checkBlockPositivityAt, bind, Except.bind] at h
  rw [hc] at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i v₂ hv₂
  obtain ⟨outs, st⟩ := v₂
  have hs := pos_nestRootAt_ok holes ctorsAs {} _ (fun k hk => by simp at hk) hv₂
  dsimp only at h
  split at h
  · simp at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hs

end Walk

/-- **An outside class's constructors are stored at its parameter count**: every
constructor of a class the recursor family eliminates outside the block is stored at the
class's parameter count, its type a telescope of that many parameters and its fields before a
constant-headed residual. The class check reads the count off the container's first
constructor; the positivity walk of the class's seed walks every constructor of the container
at the class's parameters, which pins each one's count. -/
theorem blockRun_outsideCtorsAt {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {env₁ : Env md}
    {eqLvl : Level → Level → Ix.Kernel.CheckM md Bool} (heqLvl : Ix.Kernel.EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat} {seedFuel : Ix.Kernel.NestKey md → Nat}
    {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {ctx : Ix.Kernel.NestCtx md}
    {holes : List (Expr md)} {rd : Ix.Kernel.ClassRead md} {Ms : List (Ix.Kernel.TargetMajor md)}
    {kinds : List (List (List Ix.Kernel.NestFieldKind))} {nfs : List (List (Expr md))}
    {pos st : Ix.Kernel.NestState md}
    (hctx : Ix.Kernel.blockNestCtx (m := Ix.Kernel.CheckM md) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hcls : Ix.Kernel.checkBlockClassesAt eqLvl ops (Ix.Kernel.mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms))
    (hpos : Ix.Kernel.checkBlockPositivityAt eqLvl rootFuel ops env₁ env₁.find? p cvTas ctorsAs = .ok (kinds, nfs, pos))
    (hseeds : Ix.Kernel.nestSeedsAt eqLvl seedFuel ops env₁ ctx (Ix.Kernel.classSeeds ctx holes Ms) pos = .ok st) :
    ∀ M ∈ Ms, M.member = none → ∀ x ∈ M.ctors,
      env₁.find? x.1.name = some (.ctorInfo x.1 M.nPc x.2) ∧
      Ix.Kernel.Expr.ctorTeleOk x.1.type (M.nPc + x.2) = true := by
  intro M hM hnone x hx
  obtain ⟨mty, hmty⟩ := checkBlockClassesAt_majors hcls M hM
  obtain ⟨⟨R⟩, -⟩ := Ix.Kernel.targetMajorOfAt_run heqLvl hmty
  obtain ⟨-, -, -, -, hct, -, hlen, -⟩ := R.outside_facts hnone
  have hfind : ctx.find? = env₁.find? := pos_blockNestCtx_find hctx
  have hcont : Ix.Kernel.nestContainer ctx M.ind = some (M.nPc, M.ctors) := by
    rw [← hct]
    unfold Ix.Kernel.targetCtorsOf
    refine pos_nestContainer_congr ?_ _
    rw [hfind]
    exact (funext (Ix.Kernel.mkFEnv_find? env₁)).symm
  have hpos0 := pos_checkBlockPositivityAt_ok hctx hpos
  have hseed := pos_nestSeedsAt_ok _ _ _ hpos0 hseeds
    (Ix.Kernel.nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc)
    (List.mem_filterMap.mpr ⟨M, hM, by simp [hnone]⟩)
  unfold pos_KeyOk Ix.Kernel.nestSeedOf at hseed
  simp only [List.length_map, hlen] at hseed
  obtain ⟨n, hn, ht⟩ := hseed M.nPc M.ctors hcont x hx
  rw [hfind] at hn
  have hname : x.1.name = n := Env.find?_name hn
  subst hname
  exact ⟨hn, ht⟩

theorem blockRun_outsideCtors {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {env₁ : Env md}
    {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {ctx : Ix.Kernel.NestCtx md}
    {holes : List (Expr md)} {rd : Ix.Kernel.ClassRead md} {Ms : List (Ix.Kernel.TargetMajor md)}
    {kinds : List (List (List Ix.Kernel.NestFieldKind))} {nfs : List (List (Expr md))}
    {pos st : Ix.Kernel.NestState md}
    (hctx : Ix.Kernel.blockNestCtx (m := Ix.Kernel.CheckM md) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hcls : Ix.Kernel.checkBlockClasses ops (Ix.Kernel.mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms))
    (hpos : Ix.Kernel.checkBlockPositivity ops env₁ env₁.find? p cvTas ctorsAs = .ok (kinds, nfs, pos))
    (hseeds : Ix.Kernel.nestSeeds ops env₁ ctx (Ix.Kernel.classSeeds ctx holes Ms) pos = .ok st) :
    ∀ M ∈ Ms, M.member = none → ∀ x ∈ M.ctors,
      env₁.find? x.1.name = some (.ctorInfo x.1 M.nPc x.2) ∧
      Ix.Kernel.Expr.ctorTeleOk x.1.type (M.nPc + x.2) = true :=
  blockRun_outsideCtorsAt Ix.Kernel.defaultEqLvl_sound hctx
    (by rwa [Ix.Kernel.checkBlockClasses_eq_at] at hcls)
    (by rwa [Ix.Kernel.checkBlockPositivity_eq_at] at hpos)
    (by rwa [Ix.Kernel.nestSeeds_eq_at] at hseeds)


open Ix.Kernel (CheckerOps CheckM BlockParts BlockShape NestCtx ClassRead TargetMajor NestFieldKind
  NestState NestCtorNf FEnv exceptBind_ok)

/-- A class resolved at a member is that member's constructors at the block's parameter
count. -/
theorem main_targetMajorOfAt_member {eqLvl : Level → Level → CheckM md Bool}
    {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {mty : Expr md}
    {M : TargetMajor md}
    (h : Ix.Kernel.targetMajorOfAt eqLvl fe p ctorsAs pfvs fvs mty = .ok M)
    {t : Nat} (ht : M.member = some t) :
    ctorsAs[t]? = some M.ctors ∧ M.nPc = p.nP := by
  unfold Ix.Kernel.targetMajorOfAt at h
  split at h
  · split at h
    · rename_i t' _
      obtain ⟨ms, -, h⟩ := exceptBind_ok h
      obtain ⟨ctorsA, hA, h⟩ := exceptBind_ok h
      have hA' := Ix.Kernel.unwrapOr_ok hA
      dsimp only at h
      split at h
      · obtain rfl := Except.ok.inj h
        cases ht
        exact ⟨hA', rfl⟩
      · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · repeat' (first
        | (exfalso; exact Ix.Kernel.structThrow_ne_ok h)
        | (obtain ⟨_, _, h⟩ := exceptBind_ok h)
        | (split at h)
        | (simp only at h))
      all_goals first
        | (obtain rfl := Except.ok.inj h; exact nomatch ht)
        | skip
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

theorem main_targetMajorOf_member {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {mty : Expr md}
    {M : TargetMajor md}
    (h : Ix.Kernel.targetMajorOf (m := CheckM md) fe p ctorsAs pfvs fvs mty = .ok M)
    {t : Nat} (ht : M.member = some t) :
    ctorsAs[t]? = some M.ctors ∧ M.nPc = p.nP :=
  main_targetMajorOfAt_member (by rwa [Ix.Kernel.targetMajorOf_eq_at] at h) ht


/-- **The uniform inductive route keeps the store invariant.** -/
theorem storeInv_blockRouteJ {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} (h : StoreInv env)
    (hB : BlockRouteJ J env block nP env₂) : StoreInv env₂ := by
  obtain ⟨p₀, hdp, hndC, hndM, ops, hops, eqLvl, heqLvl, rootFuel, seedFuel, isRec, env₁, cvTas,
    p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp,
    hCtors, hctx, hcls, hpos, hseeds, -, -, hRec, hSt, hfire, hTbl, -⟩ := hB
  obtain ⟨hC, htele, hnd, hfr₁⟩ := blockRoute_storeInv_ctors hfr h hndC hndM hInd hp hCtors
  have hMs : ∀ M ∈ Ms, ∀ x ∈ M.ctors,
      (Ix.Kernel.consBlockCtors p.nP ctorsAs env₁).find? x.1.name
        = some (.ctorInfo x.1 M.nPc x.2) ∧
      Ix.Kernel.Expr.ctorTeleOk x.1.type (M.nPc + x.2) = true := by
    intro M hM x hx
    cases hmem : M.member with
    | none =>
      obtain ⟨hf, ht⟩ := blockRun_outsideCtorsAt heqLvl hctx hcls hpos hseeds M hM hmem x hx
      exact ⟨consBlockCtors_find?_of_base hfr₁ hf, ht⟩
    | some t =>
      obtain ⟨mty, hmty⟩ := checkBlockClassesAt_majors hcls M hM
      obtain ⟨hA, hn⟩ := main_targetMajorOfAt_member hmty hmem
      have hAm := List.mem_of_getElem? hA
      rw [hn]
      exact ⟨consBlockCtors_find?_mem hnd hAm hx, htele _ hAm x hx⟩
  obtain ⟨hR, hkeep⟩ := blockRoute_storeInv_recs hfr hops hC hMs hRec hSt hfire
  exact blockRoute_storeInv_tables hdp hndC hndM hInd hp hCtors hR hkeep hTbl

end Ix.Kernel.Model
