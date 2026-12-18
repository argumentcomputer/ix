module

public import IxCK.Kernel.Verify.Inductives.DirectInv
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Inductives.BlockInstall
public import IxCK.Kernel.Inductives.BlockParts
public import IxCK.Kernel.Verify.Extend.Inversions
import IxCK.Kernel.Verify.Abstract

public section

/-!
# The uniform install's stage runs, inverted at any operations

The per-stage inversions of `checkBlock`'s formers, constructors and index sorts
(`BlockInv.lean`), stated at an arbitrary operations record `ops` rather than at
the kernel's `fueledOps mode F`: every operation run in a conclusion is
`ops.isDefEq`, `ops.inferType`, … The kernel's statements are the instances at
`ops := fueledOps mode F`.

The one fact these inversions need of the operations themselves is that an
annotation of a closed, bounded term is closed and bounded (`AnnotScopedOps`),
which the kernel's annotator has (`annotScopedOps_fueledOps`).
-/

-- the `simp only` sets below are written for robustness against the
-- normal forms of the two sides, and several entries fire on one side only
set_option linter.unusedSimpArgs false

namespace Ix.Kernel

variable {md : Mode}

local syntax "close_throw" : tactic
local macro_rules
  | `(tactic| close_throw) =>
    `(tactic| first
        | (exfalso; exact structThrow_ne_ok (by assumption))
        | (exfalso; exact structThrow_ne_ok
            (by simpa [bind, Except.bind] using ‹_›)))

/-! ## Annotations of closed terms -/

/-- **Operations whose annotations keep a closed, bounded term closed and bounded.** -/
@[expose] def AnnotScopedOps (ops : CheckerOps md (CheckM md)) : Prop :=
  ∀ {env : Env md} {e e' : Expr md}, ops.annotate env 0 e = .ok e' →
    e.hasFvar = false → e.looseBVarsBounded 0 = true →
    e'.hasFvar = false ∧ e'.looseBVarsBounded 0 = true

/-- The kernel's annotator keeps closed, bounded terms closed and bounded. -/
theorem annotScopedOps_fueledOps (mode : CheckMode) (F : Nat) :
    AnnotScopedOps (fueledOps (md := md) mode F) := fun hann hf hb =>
  ⟨Expr.not_hasFvar_of_fvarsBelow_zero
      ((annotateCore_WScoped F _ hann (Expr.WScoped.of_not_hasFvar hf)).fvarsBelow),
    annotateCore_looseBVars F _ hann hb⟩

/-- The type-slot `ConstWF` facts of a constant checked at operations whose
annotations keep closed terms closed. -/
theorem checkConstantVal_typeWFAt {ops : CheckerOps md (CheckM md)} (hA : AnnotScopedOps ops)
    {env : Env md} {cv cvA : ConstantVal md} (h : checkConstantVal ops env cv = .ok cvA) :
    cvA.type.hasFvar = false ∧
    cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
    cvA.type.constsResolve env = true ∧
    cvA.type.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, -, -, hlb, hfv, type, -, -, hann, hlps, hres, -, -, rfl⟩ :=
    checkConstantVal_invAt h
  obtain ⟨h1, h2⟩ := hA hann hfv hlb
  exact ⟨h1, hlps, hres, h2⟩

/-! ## Stage 1: the members' type formers -/

/-- One member's former, inverted, without the environment cons — at
k members nothing is consed before every former has been checked
(official's `declare_inductive_types`). -/
theorem checkBlockTele_shapeAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {nP : Nat} {ms : (MemberShape md)}
    {cvTa : (ConstantVal md)} {s : Level}
    (h : checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    ∃ cvT : (ConstantVal md),
      cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
      checkConstantVal ops env cvT = .ok cvTa ∧
      ∃ bs, cvTa.type.stripPis (nP + ms.nIdx) = some (bs, .sort s) := by
  unfold checkBlockTele at h
  obtain ⟨cvTa₀, hccv₀, h⟩ := exceptBind_ok h
  obtain ⟨q, htele, h⟩ := exceptBind_ok h
  obtain ⟨cvTa', s'⟩ := q
  try simp only at h
  obtain ⟨r, hr, h⟩ := exceptBind_ok h
  obtain ⟨bs, tbody⟩ := r
  have hr' := unwrapOr_ok hr
  try simp only at h
  by_cases hc : (tbody == Expr.sort s') = true
  · rw [if_pos hc] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hstrip : cvTa'.type.stripPis (nP + ms.nIdx) = some (bs, Expr.sort s') := by
      rw [hr', beq_iff_eq.mp hc]
    rcases checkSumTele_shapeAt htele with ⟨rfl, -⟩ | ⟨ty, hccv⟩
    · exact ⟨ms.cvT, rfl, rfl, hccv₀, bs, hstrip⟩
    · exact ⟨{ ms.cvT with type := ty }, rfl, rfl, hccv, bs, hstrip⟩
  · rw [if_neg hc] at h
    close_throw

/-- The members' formers, positionally. -/
theorem checkBlockTeles_invAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List ((ConstantVal md) × Level)},
      checkBlockTeles ops env nP mss = .ok cvs →
      cvs.length = mss.length ∧
      ∀ (i : Nat) (ms : (MemberShape md)), mss[i]? = some ms →
        ∃ q, cvs[i]? = some q ∧ checkBlockTele ops env nP ms = .ok q
  | [], cvs, h => by
    simp only [checkBlockTeles, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i ms hms => by simp at hms⟩
  | ms :: rest, cvs, h => by
    unfold checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := checkBlockTeles_invAt hqs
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

/-- The parameter-domain agreement, positionally: every one of the
`nP` domains is definitionally member 0's. -/
theorem checkBlockDomsAt_invAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {off : Nat} {fvs doms : List (Expr md)} :
    ∀ {j : Nat}, checkBlockDomsAt ops env off fvs doms j = .ok () →
      ∀ i, i < j → ∃ a b, fvs[i]? = some a ∧ doms[i]? = some b ∧
        ops.isDefEq env (off + i) (Expr.fvarTypeD a) b = .ok true
  | 0, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, h => by
    unfold checkBlockDomsAt at h
    obtain ⟨a, ha, h⟩ := exceptBind_ok h
    have ha' := unwrapOr_ok ha
    try simp only at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    have hb' := unwrapOr_ok hb
    try simp only at h
    obtain ⟨bb, hbb, h⟩ := exceptBind_ok h
    cases bb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      close_throw
    | true =>
    rw [if_pos rfl] at h
    try simp only at h
    intro i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · exact checkBlockDomsAt_invAt h i hij
    · obtain rfl : i = j := by omega
      exact ⟨a, b, ha', hb', hbb⟩

/-- Every agreement `checkBlockAgree` makes between member 0 and a later
member: the result sorts `Level.isEquiv`, both or neither decided to be
`Prop`, as many parameter binders, each domain definitionally member 0's. -/
private theorem checkBlockAgree_allAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)}
    {s0 : Level} :
    ∀ {cvs : List ((ConstantVal md) × Level)},
      checkBlockAgree ops env nP cvTa0 s0 cvs = .ok () →
      ∀ q ∈ cvs, (Level.isEquiv q.2 s0 == some true) = true ∧
        (Level.isEquiv q.2 .zero == some true) = (Level.isEquiv s0 .zero == some true) ∧
        ∃ tfvs0 trest0 tfvs trest,
          openPisAtFvars nP cvTa0.type 0 = some (tfvs0, trest0) ∧
          openPisAtFvars nP q.1.type 0 = some (tfvs, trest) ∧
          tfvs.length = tfvs0.length ∧
          checkBlockDomsAt ops env 0 tfvs
            (tfvs0.map Expr.fvarTypeD) nP = .ok ()
  | [], _ => fun q hq => by simp at hq
  | (cvTa, s) :: rest, h => by
    unfold checkBlockAgree at h
    obtain ⟨q0, hq0, h⟩ := exceptBind_ok h
    have hq0' := unwrapOr_ok hq0
    obtain ⟨tfvs0, trest0⟩ := q0
    try simp only at h
    obtain ⟨q1, hq1, h⟩ := exceptBind_ok h
    have hq1' := unwrapOr_ok hq1
    obtain ⟨tfvs, trest⟩ := q1
    try simp only at h
    by_cases hl : (tfvs.length == tfvs0.length) = true
    case neg => rw [if_neg hl] at h; close_throw
    rw [if_pos hl] at h
    try simp only at h
    obtain ⟨u, hdoms, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    cases ho : Level.isEquiv s s0 with
    | none => rw [ho] at hb; exact nomatch hb
    | some b' =>
    rw [ho] at hb
    obtain rfl : b' = b := Except.ok.inj hb
    cases b' with
    | false => close_throw
    | true =>
    have hs : (Level.isEquiv s s0 == some true) = true := by simp [ho]
    try simp only [if_true] at h
    by_cases hz : ((Level.isEquiv s .zero == some true) ==
        (Level.isEquiv s0 .zero == some true)) = true
    case neg => rw [if_neg hz] at h; close_throw
    rw [if_pos hz] at h
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hs, beq_iff_eq.mp hz, tfvs0, trest0, tfvs, trest, hq0', hq1', beq_iff_eq.mp hl,
        by cases u; exact hdoms⟩
    · exact checkBlockAgree_allAt h q hq

/-- **Official's two agreements between the members**, inverted: every
member from 1 on opens to as many parameter binders as member 0, each
definitionally member 0's, and carries a result sort `Level.isEquiv` to
member 0's. -/
theorem checkBlockAgree_invAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)} {s0 : Level}
    {cvs : List ((ConstantVal md) × Level)}
    (h : checkBlockAgree ops env nP cvTa0 s0 cvs = .ok ()) :
    ∀ q ∈ cvs, (Level.isEquiv q.2 s0 == some true) = true ∧
      ∃ tfvs0 trest0 tfvs trest,
        openPisAtFvars nP cvTa0.type 0 = some (tfvs0, trest0) ∧
        openPisAtFvars nP q.1.type 0 = some (tfvs, trest) ∧
        tfvs.length = tfvs0.length ∧
        checkBlockDomsAt ops env 0 tfvs
          (tfvs0.map Expr.fvarTypeD) nP = .ok () :=
  fun q hq => ⟨(checkBlockAgree_allAt h q hq).1, (checkBlockAgree_allAt h q hq).2.2⟩

/-- **IxCK's zero-test agreement**, inverted: every member from 1 on is
decided to be `Prop` exactly when member 0 is. -/
theorem checkBlockAgree_zeroAt {ops : CheckerOps md (CheckM md)}
    {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)} {s0 : Level}
    {cvs : List ((ConstantVal md) × Level)}
    (h : checkBlockAgree ops env nP cvTa0 s0 cvs = .ok ()) :
    ∀ q ∈ cvs,
      (Level.isEquiv q.2 .zero == some true) = (Level.isEquiv s0 .zero == some true) :=
  fun q hq => (checkBlockAgree_allAt h q hq).2.1

/-- **Stage 1's shape**: member 0's former, the rest of the members'
formers, official's two agreements against member 0, the record
completed with member 0's result sort, and the k formers consed at
once — the environment every constructor is then checked at. -/
theorem checkBlockInds_shapeAt {ops : CheckerOps md (CheckM md)}
    {env envI : (Env md)} {p : (BlockParts md)} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    (h : checkBlockInds ops env p isRec = .ok (envI, cvTas, p₁)) :
    ∃ (ms0 : (MemberShape md)) (rest : List (MemberShape md)) (cvTa0 : (ConstantVal md)) (s0 : Level)
      (cvs : List ((ConstantVal md) × Level)),
      p.members = ms0 :: rest ∧
      cvTas = cvTa0 :: cvs.map (·.1) ∧
      p₁ = p.toBlockShape.withSorts s0 (s0 :: cvs.map (·.2)) ∧
      envI = consBlockInds p₁ isRec cvTas 0 env ∧
      checkBlockTele ops env p.nP ms0 = .ok (cvTa0, s0) ∧
      checkBlockTeles ops env p.nP rest = .ok cvs ∧
      checkBlockAgree ops env p.nP cvTa0 s0 cvs = .ok () := by
  unfold checkBlockInds at h
  cases hm : p.members with
  | nil => rw [hm] at h; close_throw
  | cons ms0 rest =>
  rw [hm] at h
  try simp only at h
  obtain ⟨q, hq, h⟩ := exceptBind_ok h
  obtain ⟨cvTa0, s0⟩ := q
  try simp only at h
  obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨u, hagree, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨ms0, rest, cvTa0, s0, cvs, rfl, rfl, rfl, rfl, hq, hcvs, by cases u; exact hagree⟩

/-- The annotated formers are one per member. -/
theorem checkBlockInds_lengthAt {ops : CheckerOps md (CheckM md)}
    {env envI : (Env md)} {p : (BlockParts md)} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)}
    (h : checkBlockInds ops env p isRec = .ok (envI, cvTas, p₁)) :
    cvTas.length = p.k := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, rfl, -, -, -, hcvs, -⟩ := checkBlockInds_shapeAt h
  obtain ⟨hlen, -⟩ := checkBlockTeles_invAt hcvs
  simp [BlockShape.k, hm, hlen]

/-! ## Stage 1b: one constructor, inverted -/

/-- **One block constructor's check, inverted**: the constant check, the
result spine, the parameter pins, the field telescope opened, the
resolution of the field domains and index expressions at `env₀`, and the
field sorts. -/
theorem checkDeclCtor_shapeAt {ops : CheckerOps md (CheckM md)}
    {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {sorts : List Level}
    (h : checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large
      cvC nF cvTa = .ok (cvCa, sorts)) :
    (∃ ty', checkConstantVal ops env { cvC with type := ty' } = .ok cvCa) ∧
    (∃ cbs es, cvCa.type.stripPis (nP + nF)
      = some (cbs, Expr.mkAppN (.const T (lps.map .param)) (structPsAt nF nP ++ es)) ∧
      es.length = nIdx) ∧
    ∃ (fvsP : List (Expr md)) (crest : Expr md) (tfvs : List (Expr md)) (trest : Expr md)
      (xFvs : List (Expr md)) (idxArgs : List (Expr md)),
      openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
      openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
      checkStructDomsAt ops env 0 fvsP
        (tfvs.map Expr.fvarTypeD) nP = .ok () ∧
      openPisAtFvars nF crest nP
        = some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = nIdx ∧
      (∀ x ∈ xFvs, x.fvarTypeD.constsResolve env₀ = true) ∧
      (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
      checkStructFieldSortsI ops env isProp large resSort
        nP xFvs idxArgs nF = .ok sorts := by
  unfold checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := exceptBind_ok h
  obtain ⟨q, hq, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
  have hq' := unwrapOr_ok hq
  try simp only at h
  by_cases hc : structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hc] at h; close_throw
  rw [if_pos hc] at h
  obtain ⟨cq, hcq, h⟩ := exceptBind_ok h
  have hcq' := unwrapOr_ok hcq
  obtain ⟨fvsP, crest⟩ := cq
  obtain ⟨tq, htq, h⟩ := exceptBind_ok h
  have htq' := unwrapOr_ok htq
  obtain ⟨tfvs, trest⟩ := tq
  try simp only at h
  obtain ⟨u, hdoms, h⟩ := exceptBind_ok h
  obtain ⟨xq, hxq, h⟩ := exceptBind_ok h
  have hxq' := unwrapOr_ok hxq
  obtain ⟨xFvs, xrest⟩ := xq
  try simp only at h
  by_cases h2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg h2] at h; close_throw
  rw [if_pos h2] at h
  by_cases h3 : (xFvs.all fun x => Expr.constsResolve env₀ x.fvarTypeD) = true
  case neg => rw [if_neg h3] at h; close_throw
  rw [if_pos h3] at h
  by_cases h4 : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve env₀ e) = true
  case neg => rw [if_neg h4] at h; close_throw
  rw [if_pos h4] at h
  obtain ⟨sorts', hsorts, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨es, hes, hesl⟩ := residual_shape hc.1.1 hc.2 hc.1.2
  refine ⟨⟨cvC.type, hccv⟩, ⟨cbs, es, by rw [hq', hes], hesl⟩,
    fvsP, crest, tfvs, trest, xFvs, xrest.getAppArgs.drop nP,
    hcq', htq', by cases u; exact hdoms, ?_, ?_, ?_, ?_, hsorts⟩
  · rw [hxq']
    congr 1
    rw [← h2.1.2, List.take_append_drop, ← h2.1.1, Expr.mkAppN_getApp]
  · rw [List.length_drop, h2.2]; omega
  · intro x hx
    exact List.all_eq_true.mp h3 x hx
  · intro e he
    exact List.all_eq_true.mp h4 e he

/-- A block constructor's annotated type is closed, its levels declared,
its constants resolved at the formers' environment, and bounded. -/
theorem direct_decl_ctor_typeWFAt {ops : CheckerOps md (CheckM md)} (hA : AnnotScopedOps ops)
    {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {sorts : List Level}
    (h : checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large
      cvC nF cvTa = .ok (cvCa, sorts)) :
    cvCa.type.hasFvar = false ∧ cvCa.type.allLevelParamsDefined cvCa.levelParams = true ∧
    cvCa.type.constsResolve env = true ∧ cvCa.type.looseBVarsBounded 0 = true := by
  obtain ⟨⟨_, hccv⟩, -, -⟩ := checkDeclCtor_shapeAt h
  exact checkConstantVal_typeWFAt hA hccv

/-- All of a member's constructors, positionally: the annotated list is as
long as the input and every entry is its constructor's run. -/
theorem checkDeclCtors_invAt {ops : CheckerOps md (CheckM md)}
    {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large
        cvTa cs = .ok (ctorsA, sortss) →
      ctorsA.length = cs.length ∧ sortss.length = cs.length ∧
      ∀ (j : Nat) (c cA : ConstantVal md × Nat), cs[j]? = some c → ctorsA[j]? = some cA →
        cA.2 = c.2 ∧
        ∃ sorts, sortss[j]? = some sorts ∧
        checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large
          c.1 c.2 cvTa = .ok (cA.1, sorts)
  | [], ctorsA, sortss, h => by
    simp only [checkDeclCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun j c cA hc _ => by simp at hc⟩
  | c :: cs, ctorsA, sortss, h => by
    unfold checkDeclCtors at h
    obtain ⟨q, hc, h⟩ := exceptBind_ok h
    obtain ⟨cvCa, sorts⟩ := q
    try simp only at h
    obtain ⟨q', hrest, h⟩ := exceptBind_ok h
    obtain ⟨rest, srest⟩ := q'
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hlenS, hall⟩ := checkDeclCtors_invAt hrest
    refine ⟨by simp [hlen], by simp [hlenS], ?_⟩
    intro j c' cA hc' hcA
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc' hcA
      subst hc'; subst hcA
      exact ⟨rfl, sorts, rfl, hc⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hc' hcA
      exact hall j c' cA hc' hcA

/-! ## Stage 1b: the constructors, per member -/

/-- **Every member's constructors**, positionally: the block's
constructor loop (`checkDeclCtors`) at the member's own name and index
count, at the BLOCK's level parameters, parameter count, result sort and
elimination data (official's `Level.isEquiv` agreement makes the
universe bound and the subsingleton criterion the same test for every
member). -/
theorem checkBlockCtors_invAt {ops : CheckerOps md (CheckM md)}
    {env₀ env : (Env md)} {q : (BlockShape md)} :
    ∀ {l : List ((MemberShape md) × (ConstantVal md))} {ctorsAs : List (List ((ConstantVal md) × Nat))}
      {sortsss : List (List (List Level))},
      checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.length = l.length ∧ sortsss.length = l.length ∧
      ∀ (i : Nat) (mc : (MemberShape md) × (ConstantVal md)), l[i]? = some mc →
        ∃ ctorsA sortss, ctorsAs[i]? = some ctorsA ∧ sortsss[i]? = some sortss ∧
          checkDeclCtors ops env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx
            q.resSort q.isProp q.large mc.2 mc.1.ctors = .ok (ctorsA, sortss)
  | [], ctorsAs, sortsss, h => by
    simp only [checkBlockCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun i mc hmc => by simp at hmc⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold checkBlockCtors at h
    obtain ⟨r, hr, h⟩ := exceptBind_ok h
    obtain ⟨ctorsA, sortss⟩ := r
    try simp only at h
    obtain ⟨r', hr', h⟩ := exceptBind_ok h
    obtain ⟨restC, restS⟩ := r'
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hlenS, hall⟩ := checkBlockCtors_invAt hr'
    refine ⟨by simp [hlen], by simp [hlenS], ?_⟩
    intro i mc hmc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmc
      subst hmc
      exact ⟨ctorsA, sortss, rfl, rfl, hr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hmc ⊢
      exact hall i mc hmc

/-! ## Stage 2: the tail -/

/-- Every member's index binders' sorts, positionally. -/
theorem checkBlockIdxSorts_invAt {ops : CheckerOps md (CheckM md)}
    {env₁ : (Env md)} {q : (BlockShape md)} :
    ∀ {l : List ((MemberShape md) × (ConstantVal md))} {isorts : List (List Level)},
      checkBlockIdxSorts ops env₁ q l = .ok isorts →
      isorts.length = l.length ∧
      ∀ (i : Nat) (mc : (MemberShape md) × (ConstantVal md)), l[i]? = some mc →
        ∃ is tfvs trest, isorts[i]? = some is ∧
          openPisAtFvars (q.nP + mc.1.nIdx) mc.2.type 0 = some (tfvs, trest) ∧
          checkStructFieldSortsI ops env₁ true false q.resSort q.nP
            (tfvs.drop q.nP) [] mc.1.nIdx = .ok is
  | [], isorts, h => by
    simp only [checkBlockIdxSorts, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i mc hmc => by simp at hmc⟩
  | (ms, cvTa) :: rest, isorts, h => by
    unfold checkBlockIdxSorts at h
    obtain ⟨tq, htq, h⟩ := exceptBind_ok h
    have htq' := unwrapOr_ok htq
    obtain ⟨tfvs, trest⟩ := tq
    try simp only at h
    obtain ⟨is, his, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨rest', hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := checkBlockIdxSorts_invAt hrest
    refine ⟨by simp [hlen], ?_⟩
    intro i mc hmc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmc
      subst hmc
      exact ⟨is, tfvs, trest, rfl, htq', his⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hmc ⊢
      exact hall i mc hmc

end Ix.Kernel
