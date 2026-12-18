module

public import IxCK.Kernel.Verify.Inductives.DirectInv
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Inductives.BlockInstall
public import IxCK.Kernel.Inductives.BlockParts

public section

/-!
# The uniform install's stage runs, inverted at k members

Each stage of `checkBlock` (`IxCK/Kernel/Inductives/BlockInstall.lean`)
read back as the facts the semantic and model tiers consume; the
per-member constructor stage the block's loop calls is `checkDeclCtors`
(`checkSumCtors` without the field-domain normalisation):

* **the formers** (`checkBlockTele_shape`, `checkBlockTeles_inv`,
  `checkBlockDomsAt_inv`, `checkBlockAgree_inv`, `checkBlockAgree_zero`,
  `checkBlockInds_shape`): the constant check and official's telescope
  loop per member, then — from member 1 on — official's two agreements
  (the parameter domains definitionally member 0's, the result sorts
  `Level.isEquiv`), and the k formers consed at once
  (`consBlockInds`), which is the environment every constructor is
  checked at;
* **the constructors** (`checkBlockCtors_inv`): `checkDeclCtors` at
  every member, at that environment;
* **the pass** (`checkBlockPass_inv`), whose last stage is the
  positivity function's run (inverted in `PositivityInv.lean`);
* **the tail** (`checkBlockIdxSorts_inv`, `checkBlockTail_inv`), with each
  member's own sort (`checkBlockInds_memberSorts`, `checkBlockPass_memberSorts`)
  and the projection tables installed at it (`checkBlockTables_inv`,
  `checkBlockPassTail_tableSort`).

The recursor stage stays OPAQUE here — `checkBlockTail_inv` exposes it
as `checkBlockRec … = .ok rs`; its run is read in `RecCheckRun.lean`.  The
stored recursors' check after it is `checkStoredRecs … = .ok rs'`, inverted in
`StoredRecsInv.lean`; the family consed is `rs'`.
-/

-- the `simp only` sets below are written for robustness against the
-- normal forms of the two sides, and several entries fire on one side only
set_option linter.unusedSimpArgs false

namespace Ix.Kernel

variable {md : Mode}

variable {mode : CheckMode}

local syntax "close_throw" : tactic
local macro_rules
  | `(tactic| close_throw) =>
    `(tactic| first
        | (exfalso; exact structThrow_ne_ok (by assumption))
        | (exfalso; exact structThrow_ne_ok
            (by simpa [bind, Except.bind] using ‹_›)))

/-! ## Stage 1: the members' type formers -/

/-- One member's former, inverted, without the environment cons — at
k members nothing is consed before every former has been checked
(official's `declare_inductive_types`). -/
theorem checkBlockTele_shape {env : (Env md)} {nP : Nat} {ms : (MemberShape md)}
    {cvTa : (ConstantVal md)} {s : Level} {F : Nat}
    (h : checkBlockTele (fueledOps mode F) env nP ms = .ok (cvTa, s)) :
    ∃ cvT : (ConstantVal md),
      cvT.name = ms.cvT.name ∧ cvT.levelParams = ms.cvT.levelParams ∧
      checkConstantVal (fueledOps mode F) env cvT = .ok cvTa ∧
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
    rcases checkSumTele_shape htele with ⟨rfl, -⟩ | ⟨ty, hccv⟩
    · exact ⟨ms.cvT, rfl, rfl, hccv₀, bs, hstrip⟩
    · exact ⟨{ ms.cvT with type := ty }, rfl, rfl, hccv, bs, hstrip⟩
  · rw [if_neg hc] at h
    close_throw

/-- The members' formers, positionally. -/
theorem checkBlockTeles_inv {env : (Env md)} {nP : Nat} {F : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List ((ConstantVal md) × Level)},
      checkBlockTeles (fueledOps mode F) env nP mss = .ok cvs →
      cvs.length = mss.length ∧
      ∀ (i : Nat) (ms : (MemberShape md)), mss[i]? = some ms →
        ∃ q, cvs[i]? = some q ∧ checkBlockTele (fueledOps mode F) env nP ms = .ok q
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
    obtain ⟨hlen, hall⟩ := checkBlockTeles_inv hqs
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
theorem checkBlockDomsAt_inv {env : (Env md)} {off : Nat} {fvs doms : List (Expr md)} {F : Nat} :
    ∀ {j : Nat}, checkBlockDomsAt (fueledOps mode F) env off fvs doms j = .ok () →
      ∀ i, i < j → ∃ a b, fvs[i]? = some a ∧ doms[i]? = some b ∧
        isDefEqCore mode env F (off + i) (Expr.fvarTypeD a) b = .ok true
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
    · exact checkBlockDomsAt_inv h i hij
    · obtain rfl : i = j := by omega
      exact ⟨a, b, ha', hb', hbb⟩

/-- Every agreement `checkBlockAgree` makes between member 0 and a later
member: the result sorts `Level.isEquiv`, both or neither decided to be
`Prop`, as many parameter binders, each domain definitionally member 0's. -/
private theorem checkBlockAgree_all {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)}
    {s0 : Level} {F : Nat} :
    ∀ {cvs : List ((ConstantVal md) × Level)},
      checkBlockAgree (fueledOps mode F) env nP cvTa0 s0 cvs = .ok () →
      ∀ q ∈ cvs, (Level.isEquiv q.2 s0 == some true) = true ∧
        (Level.isEquiv q.2 .zero == some true) = (Level.isEquiv s0 .zero == some true) ∧
        ∃ tfvs0 trest0 tfvs trest,
          openPisAtFvars nP cvTa0.type 0 = some (tfvs0, trest0) ∧
          openPisAtFvars nP q.1.type 0 = some (tfvs, trest) ∧
          tfvs.length = tfvs0.length ∧
          checkBlockDomsAt (fueledOps mode F) env 0 tfvs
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
    · exact checkBlockAgree_all h q hq

/-- **Official's two agreements between the members**, inverted: every
member from 1 on opens to as many parameter binders as member 0, each
definitionally member 0's, and carries a result sort `Level.isEquiv` to
member 0's. -/
theorem checkBlockAgree_inv {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)} {s0 : Level}
    {F : Nat} {cvs : List ((ConstantVal md) × Level)}
    (h : checkBlockAgree (fueledOps mode F) env nP cvTa0 s0 cvs = .ok ()) :
    ∀ q ∈ cvs, (Level.isEquiv q.2 s0 == some true) = true ∧
      ∃ tfvs0 trest0 tfvs trest,
        openPisAtFvars nP cvTa0.type 0 = some (tfvs0, trest0) ∧
        openPisAtFvars nP q.1.type 0 = some (tfvs, trest) ∧
        tfvs.length = tfvs0.length ∧
        checkBlockDomsAt (fueledOps mode F) env 0 tfvs
          (tfvs0.map Expr.fvarTypeD) nP = .ok () :=
  fun q hq => ⟨(checkBlockAgree_all h q hq).1, (checkBlockAgree_all h q hq).2.2⟩

/-- **IxCK's zero-test agreement**, inverted: every member from 1 on is
decided to be `Prop` exactly when member 0 is. -/
theorem checkBlockAgree_zero {env : (Env md)} {nP : Nat} {cvTa0 : (ConstantVal md)} {s0 : Level}
    {F : Nat} {cvs : List ((ConstantVal md) × Level)}
    (h : checkBlockAgree (fueledOps mode F) env nP cvTa0 s0 cvs = .ok ()) :
    ∀ q ∈ cvs,
      (Level.isEquiv q.2 .zero == some true) = (Level.isEquiv s0 .zero == some true) :=
  fun q hq => (checkBlockAgree_all h q hq).2.1

/-- **Stage 1's shape**: member 0's former, the rest of the members'
formers, official's two agreements against member 0, the record
completed with member 0's result sort, and the k formers consed at
once — the environment every constructor is then checked at. -/
theorem checkBlockInds_shape {env envI : (Env md)} {p : (BlockParts md)} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)} {F : Nat}
    (h : checkBlockInds (fueledOps mode F) env p isRec = .ok (envI, cvTas, p₁)) :
    ∃ (ms0 : (MemberShape md)) (rest : List (MemberShape md)) (cvTa0 : (ConstantVal md)) (s0 : Level)
      (cvs : List ((ConstantVal md) × Level)),
      p.members = ms0 :: rest ∧
      cvTas = cvTa0 :: cvs.map (·.1) ∧
      p₁ = p.toBlockShape.withSorts s0 (s0 :: cvs.map (·.2)) ∧
      envI = consBlockInds p₁ isRec cvTas 0 env ∧
      checkBlockTele (fueledOps mode F) env p.nP ms0 = .ok (cvTa0, s0) ∧
      checkBlockTeles (fueledOps mode F) env p.nP rest = .ok cvs ∧
      checkBlockAgree (fueledOps mode F) env p.nP cvTa0 s0 cvs = .ok () := by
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
theorem checkBlockInds_length {env envI : (Env md)} {p : (BlockParts md)} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)} {F : Nat}
    (h : checkBlockInds (fueledOps mode F) env p isRec = .ok (envI, cvTas, p₁)) :
    cvTas.length = p.k := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, rfl, -, -, -, hcvs, -⟩ := checkBlockInds_shape h
  obtain ⟨hlen, -⟩ := checkBlockTeles_inv hcvs
  simp [BlockShape.k, hm, hlen]

/-! ## Stage 1b: one constructor, inverted -/

/-- **One block constructor's check, inverted**: the constant check, the
result spine, the parameter pins, the field telescope opened, the
resolution of the field domains and index expressions at `env₀`, and the
field sorts. -/
theorem checkDeclCtor_shape {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {F : Nat} {sorts : List Level}
    (h : checkDeclCtor (fueledOps mode F) env₀ env T lps nP nIdx resSort isProp large
      cvC nF cvTa = .ok (cvCa, sorts)) :
    (∃ ty', checkConstantVal (fueledOps mode F) env { cvC with type := ty' } = .ok cvCa) ∧
    (∃ cbs es, cvCa.type.stripPis (nP + nF)
      = some (cbs, Expr.mkAppN (.const T (lps.map .param)) (structPsAt nF nP ++ es)) ∧
      es.length = nIdx) ∧
    ∃ (fvsP : List (Expr md)) (crest : Expr md) (tfvs : List (Expr md)) (trest : Expr md)
      (xFvs : List (Expr md)) (idxArgs : List (Expr md)),
      openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
      openPisAtFvars nP cvTa.type 0 = some (tfvs, trest) ∧
      checkStructDomsAt (fueledOps mode F) env 0 fvsP
        (tfvs.map Expr.fvarTypeD) nP = .ok () ∧
      openPisAtFvars nF crest nP
        = some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)) ∧
      idxArgs.length = nIdx ∧
      (∀ x ∈ xFvs, x.fvarTypeD.constsResolve env₀ = true) ∧
      (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
      checkStructFieldSortsI (fueledOps mode F) env isProp large resSort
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
theorem direct_decl_ctor_typeWF {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {F : Nat} {sorts : List Level}
    (h : checkDeclCtor (fueledOps mode F) env₀ env T lps nP nIdx resSort isProp large
      cvC nF cvTa = .ok (cvCa, sorts)) :
    cvCa.type.hasFvar = false ∧ cvCa.type.allLevelParamsDefined cvCa.levelParams = true ∧
    cvCa.type.constsResolve env = true ∧ cvCa.type.looseBVarsBounded 0 = true := by
  obtain ⟨⟨_, hccv⟩, -, -⟩ := checkDeclCtor_shape h
  exact checkConstantVal_typeWF hccv

/-- All of a member's constructors, positionally: the annotated list is as
long as the input and every entry is its constructor's run. -/
theorem checkDeclCtors_inv {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md} {F : Nat} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      checkDeclCtors (fueledOps mode F) env₀ env T lps nP nIdx resSort isProp large
        cvTa cs = .ok (ctorsA, sortss) →
      ctorsA.length = cs.length ∧ sortss.length = cs.length ∧
      ∀ (j : Nat) (c cA : ConstantVal md × Nat), cs[j]? = some c → ctorsA[j]? = some cA →
        cA.2 = c.2 ∧
        ∃ sorts, sortss[j]? = some sorts ∧
        checkDeclCtor (fueledOps mode F) env₀ env T lps nP nIdx resSort isProp large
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
    obtain ⟨hlen, hlenS, hall⟩ := checkDeclCtors_inv hrest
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
theorem checkBlockCtors_inv {env₀ env : (Env md)} {q : (BlockShape md)} {F : Nat} :
    ∀ {l : List ((MemberShape md) × (ConstantVal md))} {ctorsAs : List (List ((ConstantVal md) × Nat))}
      {sortsss : List (List (List Level))},
      checkBlockCtors (fueledOps mode F) env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.length = l.length ∧ sortsss.length = l.length ∧
      ∀ (i : Nat) (mc : (MemberShape md) × (ConstantVal md)), l[i]? = some mc →
        ∃ ctorsA sortss, ctorsAs[i]? = some ctorsA ∧ sortsss[i]? = some sortss ∧
          checkDeclCtors (fueledOps mode F) env₀ env mc.1.cvT.name q.lps q.nP mc.1.nIdx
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
    obtain ⟨hlen, hlenS, hall⟩ := checkBlockCtors_inv hr'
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

/-! ## The pass -/

/-- **One pass's shape at k members**: the k formers' run at the record at the verdict `isRec`,
the constructors' runs per member at the environment holding ALL the
formers, the walk's context, the classes (`checkBlockClasses`), the
positivity function's run on the stored constructors (the root frame),
the walk of the outside classes from its state, and the record
completed. -/
theorem checkBlockPass_inv {env : (Env md)} {p₀ : (BlockParts md)} {isRec : Bool}
    {q : BlockPass md (Env md)} {F : Nat}
    (h : checkBlockPass (fueledOps mode F) env p₀ isRec = .ok q) :
    ∃ (p₁ : (BlockShape md)) (ctx : (NestCtx md)) (holes : List (Expr md)) (pos st : (NestState md)),
      checkBlockInds (fueledOps mode F) env p₀ isRec = .ok (q.env₁, q.cvTas, p₁) ∧
      checkBlockCtors (fueledOps mode F) q.env₁ q.env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip q.cvTas) = .ok (q.ctorsAs, q.sortsss) ∧
      blockNestCtx (m := CheckM md) (p₀.complete p₁).toBlockShape q.cvTas q.env₁.find?
        = .ok (ctx, holes) ∧
      checkBlockClasses (fueledOps mode F) (mkFEnv q.env₁) q.env₁ (p₀.complete p₁).toBlockShape
        ctx.params q.ctorsAs = .ok (q.rd, q.cls) ∧
      checkBlockPositivity (m := CheckM md) (fueledOps mode F) q.env₁ q.env₁.find?
        (p₀.complete p₁) q.cvTas q.ctorsAs = .ok (q.kinds, q.nfs, pos) ∧
      nestSeeds (fueledOps mode F) q.env₁ ctx (classSeeds ctx holes q.cls) pos = .ok st ∧
      q.params = ctx.params ∧ q.tbl = st.ctorNfs ∧
      q.p = p₀.complete p₁ := by
  unfold checkBlockPass at h
  obtain ⟨r₁, hInd, h⟩ := exceptBind_ok h
  obtain ⟨env₁, cvTas, p₁⟩ := r₁
  try simp only at h
  obtain ⟨r₂, hCtors, h⟩ := exceptBind_ok h
  obtain ⟨ctorsAs, sortsss⟩ := r₂
  try simp only at h
  obtain ⟨⟨ctx, holes⟩, hctx, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨⟨rd, Ms⟩, hcls, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨⟨kinds, nfs, pos⟩, hK, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨st, hst, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, rfl, rfl, rfl⟩

/-! ## Stage 2: the tail -/

/-- Every member's index binders' sorts, positionally. -/
theorem checkBlockIdxSorts_inv {env₁ : (Env md)} {q : (BlockShape md)} {F : Nat} :
    ∀ {l : List ((MemberShape md) × (ConstantVal md))} {isorts : List (List Level)},
      checkBlockIdxSorts (fueledOps mode F) env₁ q l = .ok isorts →
      isorts.length = l.length ∧
      ∀ (i : Nat) (mc : (MemberShape md) × (ConstantVal md)), l[i]? = some mc →
        ∃ is tfvs trest, isorts[i]? = some is ∧
          openPisAtFvars (q.nP + mc.1.nIdx) mc.2.type 0 = some (tfvs, trest) ∧
          checkStructFieldSortsI (fueledOps mode F) env₁ true false q.resSort q.nP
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
    obtain ⟨hlen, hall⟩ := checkBlockIdxSorts_inv hrest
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

/-! ## The install after the pass -/

/-- **The rule guard, inverted**: every rule of every recursor, at its
position, fires. -/
theorem checkTgtRulesFire_ok {find? : Key md → Option (ConstantInfo md)} {resolves : (Expr md) → Bool}
    {p : (BlockShape md)} :
    ∀ {i : Nat} {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))},
      checkTgtRulesFire (m := CheckM md) find? resolves p i out = .ok () →
      ∀ (j : Nat) (t : (ConstantVal md) × (TargetMajor md) × List (Expr md)), out[j]? = some t →
        ∀ rl ∈ tgtStoredRules find? resolves t.1 (p.majorIdxAt (i + j)) (p.rulePrefixAt (i + j))
            t.2.1 t.2.2, rl.fire ≠ .inert
  | _, [], _, j, t, ht => nomatch ht
  | i, (cv, M, rhss) :: rest, h, j, t, ht => by
    unfold checkTgtRulesFire at h
    dsimp only at h
    split at h
    rotate_left
    · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    rename_i hall
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      intro rl hrl
      have := List.all_eq_true.mp hall rl hrl
      simpa using this
    | succ j =>
      have := checkTgtRulesFire_ok h j t (by simpa using ht)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **The tail, inverted**: every member's index binders' sorts, the
constructors consed,
the RECURSOR STAGE — left opaque, as `checkBlockRec … = .ok out` — the
stored recursors checked against the generated ones (`checkStoredRecs … = .ok out'`), every
rule of the checked family firing at the type it is consed with, that family consed with its
rules at their majors, and the projection tables. -/
theorem checkBlockTail_inv {env₂ : (Env md)} {block : List (ConstantInfo md)} {q : BlockPass md (Env md)}
    {F : Nat}
    (h : checkBlockTail (m := CheckM md) (fueledOps mode F) block q = .ok env₂) :
    ∃ (isorts : List (List Level))
      (out out' : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))),
      checkBlockIdxSorts (fueledOps mode F) q.env₁ q.p.toBlockShape
        (q.p.members.zip q.cvTas) = .ok isorts ∧
      checkBlockRec (fueledOps mode F) (consBlockCtors q.p.nP q.ctorsAs q.env₁)
        q.p (blockNestedBit q.p.toBlockShape q.kinds) q.params q.tbl.toList q.rd q.cls block
          q.cvTas = .ok out ∧
      checkStoredRecs (m := CheckM md) (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
        q.p.toBlockShape q.rd block out = .ok out' ∧
      (∀ (j : Nat) (t : (ConstantVal md) × (TargetMajor md) × List (Expr md)), out'[j]? = some t →
        ∀ rl ∈ tgtStoredRules (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
            (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) t.1
            (q.p.toBlockShape.majorIdxAt j) (q.p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
          rl.fire ≠ .inert) ∧
      checkBlockTables (m := CheckM md) q.p.toBlockShape
        (q.p.members.zip (q.ctorsAs.zip (q.sortsss.zip q.p.memberSorts)))
        (consBlockRecsT (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
          (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape 0 out'
          (consBlockCtors q.p.nP q.ctorsAs q.env₁)) = .ok env₂ := by
  rw [checkBlockTail] at h
  simp only [bind, Except.bind] at h
  try simp only [bind, Except.bind] at h
  cases hsorts : checkBlockIdxSorts (m := CheckM md) (fueledOps mode F) q.env₁ q.p.toBlockShape
      (q.p.members.zip q.cvTas) with
  | error e => rw [hsorts] at h; exact nomatch h
  | ok isorts =>
  rw [hsorts] at h
  dsimp only at h
  cases hRec : checkBlockRec (m := CheckM md) (fueledOps mode F)
      (consBlockCtors q.p.nP q.ctorsAs q.env₁) q.p
      (blockNestedBit q.p.toBlockShape q.kinds) q.params q.tbl.toList q.rd q.cls block
      q.cvTas with
  | error e => rw [hRec] at h; exact nomatch h
  | ok out =>
  rw [hRec] at h
  dsimp only at h
  cases hSt : checkStoredRecs (m := CheckM md) (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
      q.p.toBlockShape q.rd block out with
  | error e => rw [hSt] at h; exact nomatch h
  | ok out' =>
  rw [hSt] at h
  dsimp only at h
  cases hFire : checkTgtRulesFire (m := CheckM md) (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
      (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape 0 out' with
  | error e => rw [hFire] at h; exact nomatch h
  | ok u =>
  rw [hFire] at h
  dsimp only at h
  refine ⟨isorts, out, out', rfl, rfl, hSt, fun j t ht => ?_, h⟩
  have := checkTgtRulesFire_ok hFire j t ht
  simpa using this

/-! ## Each member's own sort, and the projection tables -/

/-- **A structure-like member's table sort `s`**, against the member's own
installed former `cvTa` and the block's result sort `s0`: the former's
telescope ends syntactically in `.sort s`, `s` is `Level.isEquiv` to
`s0`, and both or neither are decided to be `Prop`. -/
structure StructTableSort (nP : Nat) (cvTa : ConstantVal md) (s s0 : Level) : Prop where
  ends : ∃ bs, cvTa.type.stripPis nP = some (bs, .sort s)
  equiv : Level.isEquiv s s0 = some true
  zero : (Level.isEquiv s .zero == some true) = (Level.isEquiv s0 .zero == some true)

/-- **Each member's own sort**: the record the formers' stage returns lists,
per member, the sort its installed former's telescope ends in, which is
`Level.isEquiv` to the block's result sort and decided to be `Prop` exactly
when it is. -/
theorem checkBlockInds_memberSorts {env envI : (Env md)} {p : (BlockParts md)} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : (BlockShape md)} {F : Nat}
    (h : checkBlockInds (fueledOps mode F) env p isRec = .ok (envI, cvTas, p₁)) :
    p₁.memberSorts.length = p.members.length ∧
    ∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md),
      p.members[i]? = some ms → cvTas[i]? = some cvTa →
      ∃ s, p₁.memberSorts[i]? = some s ∧
        checkBlockTele (fueledOps mode F) env p.nP ms = .ok (cvTa, s) ∧
        (∃ bs, cvTa.type.stripPis (p.nP + ms.nIdx) = some (bs, .sort s)) ∧
        Level.isEquiv s p₁.resSort = some true ∧
        (Level.isEquiv s .zero == some true) = (Level.isEquiv p₁.resSort .zero == some true) := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, rfl, rfl, -, h0, hcvs, hagree⟩ := checkBlockInds_shape h
  obtain ⟨hlen, hall⟩ := checkBlockTeles_inv hcvs
  refine ⟨by simp [hm, hlen], ?_⟩
  intro i ms cvTa hms hcv
  rw [hm] at hms
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hms hcv
    subst hms; subst hcv
    obtain ⟨-, -, -, -, hbs⟩ := checkBlockTele_shape h0
    exact ⟨s0, rfl, h0, hbs, Level.isEquiv_of_beq (by simp), rfl⟩
  | succ i =>
    simp only [List.getElem?_cons_succ, List.getElem?_map] at hms hcv
    obtain ⟨q, hq, hq'⟩ := hall i ms hms
    rw [hq] at hcv
    obtain ⟨cvTa', s⟩ := q
    simp only [Option.map_some, Option.some.injEq] at hcv
    subst hcv
    obtain ⟨-, -, -, -, hbs⟩ := checkBlockTele_shape hq'
    have hmem : (cvTa', s) ∈ cvs := List.mem_of_getElem? hq
    have heq := (checkBlockAgree_inv hagree _ hmem).1
    have hz := checkBlockAgree_zero hagree _ hmem
    refine ⟨s, ?_, hq', hbs, by simpa using heq, hz⟩
    simp [BlockShape.withSorts_memberSorts, hq]

/-- **The pass's record carries each member's own sort** (as
`checkBlockInds_memberSorts`, read through the pass). -/
theorem checkBlockPass_memberSorts {env : (Env md)} {p₀ : (BlockParts md)} {isRec : Bool}
    {q : BlockPass md (Env md)} {F : Nat}
    (h : checkBlockPass (fueledOps mode F) env p₀ isRec = .ok q) :
    q.p.memberSorts.length = q.p.members.length ∧
    ∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md),
      q.p.members[i]? = some ms → q.cvTas[i]? = some cvTa →
      ∃ s, q.p.memberSorts[i]? = some s ∧
        (∃ bs, cvTa.type.stripPis (q.p.nP + ms.nIdx) = some (bs, .sort s)) ∧
        Level.isEquiv s q.p.resSort = some true ∧
        (Level.isEquiv s .zero == some true) = (Level.isEquiv q.p.resSort .zero == some true) := by
  obtain ⟨p₁, _, _, _, _, hInd, -, -, -, -, -, -, -, hq⟩ := checkBlockPass_inv h
  obtain ⟨hlen, hall⟩ := checkBlockInds_memberSorts hInd
  obtain ⟨-, -, -, s0, cvs, -, -, hp₁, -⟩ := checkBlockInds_shape hInd
  have hmem : q.p.members = p₀.members := by rw [hq, hp₁]; rfl
  have hnP : q.p.nP = p₀.nP := by rw [hq, hp₁]; rfl
  have hms : q.p.memberSorts = p₁.memberSorts := by rw [hq]; rfl
  have hres : q.p.resSort = p₁.resSort := by rw [hq]; rfl
  refine ⟨by rw [hms, hmem]; exact hlen, fun i ms cvTa hm hc => ?_⟩
  rw [hmem] at hm
  obtain ⟨s, hs, -, hbs, heq, hz⟩ := hall i ms cvTa hm hc
  exact ⟨s, by rw [hms]; exact hs, by rw [hnP]; exact hbs, by rw [hres]; exact heq,
    by rw [hres]; exact hz⟩

/-- **The projection tables, inverted**: at every structure-like entry (one
constructor, one sort list, no index) the table was installed at that entry's
own sort `s`. -/
theorem checkBlockTables_inv {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {env env' : Env md},
      checkBlockTables (m := CheckM md) p xs env = .ok env' →
      ∀ (i : Nat) (ms : MemberShape md) (cA : ConstantVal md × Nat) (sorts : List Level)
        (s : Level),
        xs[i]? = some (ms, [cA], [sorts], s) → ms.nIdx = 0 →
        ∃ e e', checkStructProjTable (m := CheckM md) ms.cvT.name cA.1.name p.lps p.nP cA.2 s
          (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 e = .ok e'
  | [], _, _, _, i, _, _, _, _, hi, _ => by simp at hi
  | (ms, ctorsA, sortss, s) :: rest, env, env', h, i, ms', cA, sorts, s', hi, hn => by
    unfold checkBlockTables at h
    obtain ⟨e₁, h₁, h⟩ := exceptBind_ok h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      have hn' : (ms.nIdx == 0) = true := by simp [hn]
      simp only [hn', if_true] at h₁
      exact ⟨env, e₁, h₁⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      exact checkBlockTables_inv h i ms' cA sorts s' hi hn

/-- **A structure-like member's table, at its own sort**: after an accepted
pass and tail, every member with one constructor and no index had its
projection table installed at its own sort `s` (`q.p.memberSorts`), which
`StructTableSort` relates to its installed former and the block's result
sort. -/
theorem checkBlockPassTail_tableSort {env env₂ : (Env md)} {p₀ : (BlockParts md)}
    {isRec : Bool} {q : BlockPass md (Env md)} {block : List (ConstantInfo md)} {F : Nat}
    (hp : checkBlockPass (fueledOps mode F) env p₀ isRec = .ok q)
    (ht : checkBlockTail (m := CheckM md) (fueledOps mode F) block q = .ok env₂) :
    ∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (cA : ConstantVal md × Nat)
      (sorts : List Level),
      q.p.members[i]? = some ms → q.cvTas[i]? = some cvTa → q.ctorsAs[i]? = some [cA] →
      q.sortsss[i]? = some [sorts] → ms.nIdx = 0 →
      ∃ s, q.p.memberSorts[i]? = some s ∧ StructTableSort q.p.nP cvTa s q.p.resSort ∧
        ∃ e e', checkStructProjTable (m := CheckM md) ms.cvT.name cA.1.name q.p.lps q.p.nP
          cA.2 s (structProjGuards cA.1.type q.p.nP cA.2 sorts) 1 cA.1 e = .ok e' := by
  intro i ms cvTa cA sorts hm hc hcs hss hn
  obtain ⟨-, hall⟩ := checkBlockPass_memberSorts hp
  obtain ⟨s, hs, ⟨bs, hbs⟩, heq, hz⟩ := hall i ms cvTa hm hc
  obtain ⟨_, _, _, -, -, -, -, htab⟩ := checkBlockTail_inv ht
  have hi : (q.p.members.zip (q.ctorsAs.zip (q.sortsss.zip q.p.memberSorts)))[i]?
      = some (ms, [cA], [sorts], s) := by
    simp [List.getElem?_zip_eq_some, hm, hcs, hss, hs]
  refine ⟨s, hs, ⟨⟨bs, by simpa [hn] using hbs⟩, heq, hz⟩, ?_⟩
  exact checkBlockTables_inv htab i ms cA sorts s hi hn

end Ix.Kernel
