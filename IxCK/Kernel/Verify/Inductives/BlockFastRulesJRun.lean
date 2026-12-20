module

public import IxCK.Kernel.Verify.Inductives.BlockFastRulesJRec

set_option linter.unusedSimpArgs false

public section

/-!
# The fast installer's run, as the uniform installer's record over a package

`checkBlock_fast_rulesJ`: an accepted run of the executed entry `checkBlock` at operations in
`SilentM md` that are judged by `J` at closed stores (`FastOpsPack`), from a closed store, is the
record `DeclBlockRunJ J` (`Semantics/Inductives/DeclBlockJ.lean`), its operations the guarded ones
(`guardOps`).

Every environment the run calls the operations at is closed: the store it starts from, the
formers' environment (each former's annotated type is closed, `FastOpsPack.annotClosed`), the
constructors' environment (likewise each constructor's), and the rule-less recursors' environment
(each generated recursor type passed `classConstOk`'s free-variable test). At closed stores the
guarded operations agree with the silent ones (`opsAgreeAt_guardOps`), so each stage's silent run
is its guarded run with the errors dropped. Member-freeness is read off the silent run of the
admission checks (`gatePass`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

variable {md : Mode}

/-! ## Silent binds -/

theorem silent_bind_congr_ok {α β : Type} {x : SilentM md α} {f g : α → SilentM md β}
    (h : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

theorem silent_bind_ok {α β : Type} {x : SilentM md α} {f : α → SilentM md β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Closed stores -/

theorem storeClosed_cons_indInfo {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {caps : IndCaps md} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.indInfo cv caps :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI rP rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

theorem storeClosed_cons_ctorInfo {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {nP nF : Nat} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.ctorInfo cv nP nF :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI rP rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

theorem storeClosed_cons_recInfo_nil {env : Env md} (hSC : StoreClosed env)
    {cv : ConstantVal md} {mI rP : Nat} (hty : cv.type.hasFvar = false) :
    StoreClosed ⟨.recInfo cv mI rP [] :: env.consts⟩ where
  type := by
    intro k c hf
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := by
    intro k cv' v h hf
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hSC.defn hf
  rhs := by
    intro k cv' mI' rP' rules hf rl hrl
    rw [Env.find?_cons] at hf
    split at hf
    · obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj (Option.some.inj hf)
      exact nomatch hrl
    · exact hSC.rhs hf rl hrl
  proj := by
    intro sn i entry hent
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact nomatch hft
    · exact hSC.proj (Env.findProj?_of_table hft hi)

theorem storeClosed_consBlockInds (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) {env : Env md}, StoreClosed env →
      (∀ cv ∈ cvTas, cv.type.hasFvar = false) → StoreClosed (consBlockInds p₁ isRec cvTas i env)
  | [], _, _, hSC, _ => hSC
  | cv :: rest, i, _, hSC, hcl =>
    storeClosed_consBlockInds p₁ isRec rest (i + 1)
      (storeClosed_cons_indInfo hSC (hcl cv List.mem_cons_self))
      (fun x hx => hcl x (List.mem_cons_of_mem cv hx))

theorem storeClosed_consSumCtors' (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) {env : Env md}, StoreClosed env →
      (∀ c ∈ cs, c.1.type.hasFvar = false) → StoreClosed (consSumCtors nP cs env)
  | [], _, hSC, _ => hSC
  | c :: cs, _, hSC, hcl =>
    storeClosed_consSumCtors' nP cs (storeClosed_cons_ctorInfo hSC (hcl c List.mem_cons_self))
      (fun x hx => hcl x (List.mem_cons_of_mem c hx))

theorem storeClosed_consBlockCtors (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) {env : Env md}, StoreClosed env →
      (∀ cs ∈ css, ∀ c ∈ cs, c.1.type.hasFvar = false) →
      StoreClosed (consBlockCtors nP css env)
  | [], _, hSC, _ => hSC
  | cs :: css, _, hSC, hcl =>
    storeClosed_consBlockCtors nP css
      (storeClosed_consSumCtors' nP cs hSC (hcl cs List.mem_cons_self))
      (fun x hx => hcl x (List.mem_cons_of_mem cs hx))

theorem consBlockRecsBareF_env (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × Nat)) (fe : FEnv md),
      (consBlockRecsBareF p m l fe).env = consBlockRecsBare p m l fe.env
  | _, [], _ => rfl
  | m, _ :: rest, _ => consBlockRecsBareF_env p (m + 1) rest _

theorem storeClosed_consBlockRecsBare (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × Nat)) {env : Env md}, StoreClosed env →
      (∀ c ∈ l, c.1.type.hasFvar = false) → StoreClosed (consBlockRecsBare p m l env)
  | _, [], _, hSC, _ => hSC
  | m, c :: rest, _, hSC, hcl =>
    storeClosed_consBlockRecsBare p (m + 1) rest
      (storeClosed_cons_recInfo_nil hSC (hcl c List.mem_cons_self))
      (fun x hx => hcl x (List.mem_cons_of_mem c hx))

theorem storeClosed_classFeR {fe : FEnv md} (hSC : StoreClosed fe.env) (p : BlockShape md)
    (Ms : List (TargetMajor md)) {cvGs : List (ConstantVal md)} (recCls : List Nat)
    (hcl : ∀ cv ∈ cvGs, cv.type.hasFvar = false) :
    StoreClosed (classFeR p Ms cvGs recCls fe).env := by
  unfold classFeR
  rw [consBlockRecsBareF_env]
  refine storeClosed_consBlockRecsBare p 0 _ hSC ?_
  intro c hc
  obtain ⟨⟨cv, r⟩, hmem, rfl⟩ := List.mem_map.mp hc
  exact hcl cv (List.of_mem_zip hmem).1

/-! ## Annotated types are closed -/

/-- Every annotation at depth `0` of a closed term is closed. -/
def AnnotClosedOps (G : CheckerOps md (CheckM md)) : Prop :=
  ∀ env e e', G.annotate env 0 e = .ok e' → e.hasFvar = false → e'.hasFvar = false

theorem annotClosed_guardOps {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) : AnnotClosedOps (guardOps ops) := by
  intro env e e' h hfv
  obtain ⟨hs, h⟩ := guardOps_annotate_ok h
  exact hO.annotClosed env e e' hs h hfv

section Closed

variable {G : CheckerOps md (CheckM md)}

theorem checkConstantVal_closed (hAC : AnnotClosedOps G) {env : Env md}
    {cv cvA : ConstantVal md} (h : checkConstantVal G env cv = .ok cvA) :
    cvA.type.hasFvar = false := by
  unfold checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  simp only [if_neg hdup, pure_bind] at h
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  simp only [if_neg hres, pure_bind] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  simp only [if_neg hpsh, pure_bind] at h
  by_cases hnd : LevelParam.nodup cv.levelParams = true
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
  exact hAC env cv.type type' hann (Bool.eq_false_iff.mpr hfv)

theorem checkSumTele_closed (hAC : AnnotClosedOps G) {env : Env md} {cv cvTa₀ cvTa : ConstantVal md}
    {n : Nat} {s : Level} (h0 : cvTa₀.type.hasFvar = false)
    (h : checkSumTele G env cv n cvTa₀ = .ok (cvTa, s)) : cvTa.type.hasFvar = false := by
  unfold checkSumTele at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact h0
  · obtain ⟨⟨bs, s'⟩, -, h⟩ := exceptBind_ok h
    obtain ⟨cvTa', hc, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact checkConstantVal_closed hAC hc

theorem checkBlockTele_closed (hAC : AnnotClosedOps G) {env : Env md} {nP : Nat}
    {ms : MemberShape md} {cvTa : ConstantVal md} {s : Level}
    (h : checkBlockTele G env nP ms = .ok (cvTa, s)) : cvTa.type.hasFvar = false := by
  unfold checkBlockTele at h
  obtain ⟨cvTa₀, hc₀, h⟩ := exceptBind_ok h
  obtain ⟨⟨cvTa', s'⟩, htele, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨⟨bs, tbody⟩, -, h⟩ := exceptBind_ok h
  try simp only at h
  by_cases hc : (tbody == Expr.sort s') = true
  · rw [if_pos hc] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact checkSumTele_closed hAC (checkConstantVal_closed hAC hc₀) htele
  · rw [if_neg hc] at h
    exact nomatch h

theorem checkBlockTeles_closed (hAC : AnnotClosedOps G) {env : Env md} {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List (ConstantVal md × Level)},
      checkBlockTeles G env nP mss = .ok cvs → ∀ q ∈ cvs, q.1.type.hasFvar = false
  | [], cvs, h => by
    simp only [checkBlockTeles, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro q hq; exact nomatch hq
  | ms :: rest, cvs, h => by
    unfold checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checkBlockTele_closed hAC hq
    · exact checkBlockTeles_closed hAC hqs x hx

theorem checkBlockInds_storeClosed (hAC : AnnotClosedOps G) {env env₁ : Env md}
    {p : BlockParts md} {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (hSC : StoreClosed env) (h : checkBlockInds G env p isRec = .ok (env₁, cvTas, p₁)) :
    StoreClosed env₁ := by
  unfold checkBlockInds at h
  split at h
  · exact nomatch h
  · obtain ⟨⟨cvTa0, s0⟩, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine storeClosed_consBlockInds _ isRec _ 0 hSC ?_
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact checkBlockTele_closed hAC hq
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hcv
      exact checkBlockTeles_closed hAC hcvs q hq'

theorem checkDeclCtor_closed (hAC : AnnotClosedOps G) {env₀ env : Env md} {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : checkDeclCtor G env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) : cvCa.type.hasFvar = false := by
  unfold checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := exceptBind_ok h
  obtain ⟨q, -, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
  try simp only at h
  by_cases hc : structCtorResidOk T lps nP nF nIdx cbody = true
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
  exact checkConstantVal_closed hAC hccv

theorem checkDeclCtors_closed (hAC : AnnotClosedOps G) {env₀ env : Env md} {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      checkDeclCtors G env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) → ∀ c ∈ ctorsA, c.1.type.hasFvar = false
  | [], ctorsA, sortss, h => by
    simp only [checkDeclCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro c hc; exact nomatch hc
  | c :: cs, ctorsA, sortss, h => by
    unfold checkDeclCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checkDeclCtor_closed hAC hc
    · exact checkDeclCtors_closed hAC hrest x hx

theorem checkBlockCtors_closed (hAC : AnnotClosedOps G) {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))},
      checkBlockCtors G env₀ env q l = .ok (ctorsAs, sortsss) →
      ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false
  | [], ctorsAs, sortsss, h => by
    simp only [checkBlockCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro cs hcs; exact nomatch hcs
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro cs hcs
    rcases List.mem_cons.mp hcs with rfl | hcs
    · exact checkDeclCtors_closed hAC hc
    · exact checkBlockCtors_closed hAC hrest cs hcs

/-- The pass's formers' environment is closed, and so is every annotated constructor type. -/
theorem checkBlockPass_closed (hAC : AnnotClosedOps G) {env : Env md} {p₀ : BlockParts md}
    {isRec : Bool} {q : BlockPass md (Env md)} (hSC : StoreClosed env)
    (h : checkBlockPass G env p₀ isRec = .ok q) :
    StoreClosed q.env₁ ∧ ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false := by
  obtain ⟨p₁, -, -, -, -, hInd, hCtors, -⟩ := checkBlockPass_invAt h
  exact ⟨checkBlockInds_storeClosed hAC hSC hInd, checkBlockCtors_closed hAC hCtors⟩

end Closed

/-! ## The generated recursor types are closed -/

section RecClosed

variable {ops : CheckerOps md (SilentM md)}

theorem classConstOk_silent_closed {fe : FEnv md} {cv cv' : ConstantVal md}
    (h : classConstOk ops fe cv = .ok cv') : cv'.type.hasFvar = false := by
  unfold classConstOk at h
  by_cases h1 : (fe.find? cv.name).isSome = true
  · rw [if_pos h1] at h; exact nomatch h
  simp only [if_neg h1, pure_bind] at h
  by_cases h2 : reservedBasisNames.contains cv.name = true
  · rw [if_pos h2] at h; exact nomatch h
  simp only [if_neg h2, pure_bind] at h
  by_cases h3 : cv.name.isProjFnShape = true
  · rw [if_pos h3] at h; exact nomatch h
  simp only [if_neg h3, pure_bind] at h
  by_cases h4 : LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  simp only [if_pos h4, pure_bind] at h
  by_cases h5 : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg h5] at h; exact nomatch h
  simp only [if_pos h5, pure_bind] at h
  by_cases h6 : cv.type.hasFvar = true
  · rw [if_pos h6] at h; exact nomatch h
  simp only [if_neg h6, pure_bind] at h
  by_cases h7 : cv.type.allLevelParamsDefined cv.levelParams = true
  case neg => rw [if_neg h7] at h; exact nomatch h
  simp only [if_pos h7, pure_bind] at h
  by_cases h8 : cv.type.constsResolveF fe = true
  case neg => rw [if_neg h8] at h; exact nomatch h
  simp only [if_pos h8, pure_bind] at h
  obtain ⟨stype, -, h⟩ := silent_bind_ok h
  obtain ⟨u, -, h⟩ := silent_bind_ok h
  obtain rfl := SilentM.ok.inj h
  exact Bool.eq_false_iff.mpr h6

theorem classRecTyOk_silent_closed {fe : FEnv md} {g : ClassGen md} {k : Nat} {rc : RecShape md}
    {cvRi cvG : ConstantVal md} {c : Nat} (h : classRecTyOk ops fe g k rc cvRi c = .ok cvG) :
    cvG.type.hasFvar = false := by
  unfold classRecTyOk at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [if_neg h1] at h; exact nomatch h
  simp only [if_pos h1, pure_bind] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length &&
      rc.mI == rc.rP + (g.cls.getD c default).nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  simp only [if_pos h2, pure_bind] at h
  obtain ⟨gty, -, h⟩ := silent_bind_ok h
  obtain ⟨cvG', hcg, h⟩ := silent_bind_ok h
  obtain ⟨b, -, h⟩ := silent_bind_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  · simp only [↓reduceIte, pure_bind] at h
    obtain rfl := SilentM.ok.inj h
    exact classConstOk_silent_closed hcg

theorem classRecTysOk_silent_closed {fe : FEnv md} {g : ClassGen md} {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md)},
      classRecTysOk ops fe g k rcs cvs cs = .ok out → ∀ cv ∈ out, cv.type.hasFvar = false
  | rc :: rcs, cvRi :: cvs, c :: cs, out, h => by
    unfold classRecTysOk at h
    obtain ⟨x, hx, h⟩ := silent_bind_ok h
    obtain ⟨xs, hxs, h⟩ := silent_bind_ok h
    obtain rfl := SilentM.ok.inj h
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact classRecTyOk_silent_closed hx
    · exact classRecTysOk_silent_closed hxs cv hcv
  | [], [], [], out, h => by
    unfold classRecTysOk at h
    obtain rfl := SilentM.ok.inj h
    intro cv hcv; exact nomatch hcv
  | [], [], _ :: _, _, h => nomatch h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h

end RecClosed

/-! ## The stages, transported -/

section Transport

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)}

theorem toSilent_genRecCheckAt (hR : ∀ e, StoreClosed e → OpsAgreeAt G ops e) {fe : FEnv md}
    (hSC : StoreClosed fe.env) (p : BlockShape md) (nestedBit : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    toSilent (genRecCheck (ShadowOps.ofOps G) fe p nestedBit params tbl rd Ms cvTas block) =
      genRecCheck (ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms cvTas block := by
  have hA := hR fe.env hSC
  unfold genRecCheck
  simp only [ShadowOps.ofOps, toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_mapM, toSilent_targetRecPins, toSilent_classStreamRecsAt hA,
    toSilent_classesNfsAt hA, toSilent_classesCtorsAt hA, toSilent_classFormerTy,
    toSilent_classRecTysOkAt hA]
  congr 1; funext u
  congr 1; funext cvRis
  split
  · split
    · rfl
    · congr 1; funext Ms'
      congr 1; funext ctors
      split
      · congr 1; funext fTys
        congr 1; funext pre
        refine silent_bind_congr_ok (fun cvGs hG => ?_)
        simp only [toSilent_classRecsRulesOkAt
          (hR _ (storeClosed_classFeR hSC p _ rd.recCls (classRecTysOk_silent_closed hG)))]
      · rfl
  · rfl

theorem toSilent_checkBlockRecAt (hR : ∀ e, StoreClosed e → OpsAgreeAt G ops e) {env : Env md}
    (hSC : StoreClosed env) (p : BlockParts md) (nested : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    toSilent (checkBlockRec G env p nested params tbl rd Ms block cvTas) =
      checkBlockRec ops env p nested params tbl rd Ms block cvTas := by
  unfold checkBlockRec
  simp only [toSilent_bind, toSilent_pure,
    toSilent_genRecCheckAt hR (fe := mkFEnv env) hSC, toSilent_checkTgtRulesFire]

theorem toSilent_checkBlockPassAt (hR : ∀ e, StoreClosed e → OpsAgreeAt G ops e)
    (hAC : AnnotClosedOps G) {env : Env md} (hSC : StoreClosed env) (p₀ : BlockParts md)
    (isRec : Bool) :
    toSilent (checkBlockPass G env p₀ isRec) = checkBlockPass ops env p₀ isRec := by
  unfold checkBlockPass
  rw [← toSilent_checkBlockIndsAt (hR env hSC)]
  apply toSilent_bind_of_ok
  rintro ⟨env₁, cvTas, p₁⟩ hI
  have hA₁ := hR env₁ (checkBlockInds_storeClosed hAC hSC hI)
  simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockCtorsAt hA₁, toSilent_blockNestCtx,
    toSilent_checkBlockClassesAt (fe₁ := mkFEnv env₁) hA₁ hA₁,
    toSilent_checkBlockPositivityAt hA₁, toSilent_nestSeedsAt hA₁]

theorem toSilent_checkBlockTailAt (hR : ∀ e, StoreClosed e → OpsAgreeAt G ops e)
    (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) (hSC : StoreClosed q.env₁)
    (hcl : ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false) :
    toSilent (checkBlockTail G block q) = checkBlockTail ops block q := by
  unfold checkBlockTail
  simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockIdxSortsAt (hR _ hSC),
    toSilent_checkBlockRecAt hR (storeClosed_consBlockCtors q.p.nP q.ctorsAs hSC hcl),
    toSilent_checkStoredRecs, toSilent_checkTgtRulesFire, toSilent_checkBlockTables]

end Transport

/-! ## The silent run of the entry, inverted -/

theorem gateVerdict_silent_ok {c : String} {v : Inductives.Gate.Verdict} {u : Unit}
    (h : gateVerdict (m := SilentM md) c v = .ok u) : v = .ok := by
  cases v with
  | ok => rfl
  | reject _ => exact nomatch h
  | decline _ => exact nomatch h

/-- **Member-freeness, from the silent admission checks.** -/
theorem gatePass_silent_memberFree {recs? : Option (BlockRecords md)}
    {ops : CheckerOps md (SilentM md)} {block : List (ConstantInfo md)} {q : BlockPass md (Env md)}
    {u : Unit} (h : gatePass recs? ops block q = .ok u) :
    Inductives.Gate.memberFree q.p.memberNames q.nfs.flatten = .ok := by
  unfold gatePass at h
  cases hms : q.p.members.head? with
  | none => simp only [hms] at h; exact nomatch h
  | some ms0 =>
  simp only [hms] at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
  obtain ⟨cvTs, cs, rs⟩ := sp
  simp only [hsp] at h
  cases hrc : q.p.recs.head? with
  | none => simp only [hrc] at h; exact nomatch h
  | some rc0 =>
  simp only [hrc] at h
  obtain ⟨aux, -, h⟩ := silent_bind_ok h
  split at h
  · exact nomatch h
  obtain ⟨_, -, h⟩ := silent_bind_ok h
  obtain ⟨_, -, h⟩ := silent_bind_ok h
  cases hps : openPisAtFvars q.p.nP ms0.cvT.type 0 with
  | none => simp only [hps] at h; exact nomatch h
  | some pt =>
  obtain ⟨ps, tb⟩ := pt
  simp only [hps] at h
  obtain ⟨auxIdx, -, h⟩ := silent_bind_ok h
  cases hrecs : recs? with
  | none => simp only [hrecs] at h; exact nomatch h
  | some recs =>
  simp only [hrecs] at h
  by_cases htied : gateRecordsTied recs q.p.members cs rs = true
  case neg => simp only [htied, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [htied, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := silent_bind_ok h
  by_cases hkeys : ((List.range aux.length).map (gateAuxKey ms0.cvT.name)).all
      (fun key => (q.env₁.find? key).isNone) = true
  case neg => simp only [hkeys, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [hkeys, ↓reduceIte] at h
  obtain ⟨memberRw, -, h⟩ := silent_bind_ok h
  obtain ⟨auxRw, -, h⟩ := silent_bind_ok h
  obtain ⟨ihss, -, h⟩ := silent_bind_ok h
  by_cases hih : (ihss == (List.range (q.p.memberNames.length + aux.length)).map
      (gateMinorIHs q.rd)) = true
  case neg => simp only [hih, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [hih, ↓reduceIte] at h
  exact gateVerdict_silent_ok h

/-- **An accepted silent run of the executed entry**: the distinct names, the pass, the
admission checks after it, and the tail. -/
theorem checkBlock_silent_inv {recs? : Option (BlockRecords md)}
    {ops : CheckerOps md (SilentM md)} {env env₂ : Env md} {block : List (ConstantInfo md)}
    {p₀ : BlockParts md} (h : checkBlock recs? ops env block p₀ = .ok env₂) :
    (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
    ∃ q, checkBlockPass ops env p₀ (blockRawRec p₀) = .ok q ∧
      gatePass recs? ops block q = .ok () ∧
      checkBlockTail ops block q = .ok env₂ := by
  unfold checkBlock checkBlockGated at h
  by_cases hnd : (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup
  case neg => simp only [hnd, ↓reduceIte] at h; exact nomatch h
  simp only [hnd] at h
  obtain ⟨⟨⟩, -, h⟩ := silent_bind_ok h
  obtain ⟨⟨⟩, -, h⟩ := silent_bind_ok h
  obtain ⟨q, hpass, h⟩ := silent_bind_ok h
  obtain ⟨⟨⟩, hgp, h⟩ := silent_bind_ok h
  obtain ⟨env'', htail, h⟩ := silent_bind_ok h
  obtain ⟨⟨⟩, -, h⟩ := silent_bind_ok h
  obtain rfl := SilentM.ok.inj h
  exact ⟨hnd.1, hnd.2, q, hpass, hgp, htail⟩

end Ix.Kernel

namespace Ix.Kernel.Semantics

open Ix.Kernel

variable {md : Mode}

/-- **The record from the executed pieces**: the distinct names, the pass and the tail at
judged operations, and member-freeness of the pass's walked normal forms. -/
theorem declBlockRunJ_of_parts {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {env env₂ : Env md} {block : List (ConstantInfo md)}
    {p₀ : BlockParts md} {q : BlockPass md (Env md)}
    (hnd₁ : (p₀.allCtors.map (·.1.name)).Nodup) (hnd₂ : p₀.memberNames.Nodup)
    (hP : checkBlockPass ops env p₀ (blockRawRec p₀) = .ok q)
    (hmf : Inductives.Gate.memberFree q.p.memberNames q.nfs.flatten = .ok)
    (hT : checkBlockTail ops block q = .ok env₂) :
    DeclBlockRunJ J env block p₀ env₂ := by
  obtain ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, hpar, htbl, hp⟩ :=
    checkBlockPass_invAt hP
  obtain ⟨isorts, out, out', hsorts, hRec, hSt, hFire, hTbl⟩ := checkBlockTail_invAt hT
  rw [hpar, htbl] at hRec
  exact ⟨hnd₁, hnd₂, ops, hJ, defaultEqLvl, defaultEqLvl_sound, whnfWalkFuel, seedWalkFuel,
    blockRawRec p₀, q.env₁, q.cvTas, p₁, q.p, q.ctorsAs, q.sortsss,
    ctx, holes, q.rd, q.cls, q.kinds, q.nfs, pos, st, isorts, out, out',
    blockIndsRunJ_of_checkBlockInds hJ hInd, hp,
    hp ▸ blockCtorsRunJ_of_checkBlockCtors hJ hCtors, hp ▸ hctx,
    hp ▸ (by rwa [← checkBlockClasses_eq_at]),
    hp ▸ (by rwa [← checkBlockPositivity_eq_at]),
    by rwa [← nestSeeds_eq_at], rfl, hp ▸ hsorts, hp ▸ hRec,
    storedRecsRun_of_checkStoredRecs (hp ▸ hSt),
    hp ▸ hFire, hp ▸ hTbl, hp ▸ hmf⟩

/-- **The fast installer's accepted run is the record over every package its operations are
judged by at closed stores**, from a closed store. -/
theorem checkBlock_fast_rulesJ {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) {recs? : Option (BlockRecords md)} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} (hSC : StoreClosed env)
    (h : checkBlock recs? ops env block p₀ = .ok env₂) :
    DeclBlockRunJ J env block p₀ env₂ := by
  obtain ⟨hnd₁, hnd₂, q, hP, hG, hT⟩ := checkBlock_silent_inv h
  have hR : ∀ e, StoreClosed e → OpsAgreeAt (guardOps ops) ops e :=
    fun _ he => opsAgreeAt_guardOps ops he
  have hAC := annotClosed_guardOps hO
  have hP' : checkBlockPass (guardOps ops) env p₀ (blockRawRec p₀) = .ok q :=
    toSilent_eq_ok ((toSilent_checkBlockPassAt hR hAC hSC p₀ _).trans hP)
  obtain ⟨hSC₁, hcl⟩ := checkBlockPass_closed hAC hSC hP'
  have hT' : checkBlockTail (guardOps ops) block q = .ok env₂ :=
    toSilent_eq_ok ((toSilent_checkBlockTailAt hR block q hSC₁ hcl).trans hT)
  exact declBlockRunJ_of_parts (opsJudged_guardOps hO) hnd₁ hnd₂ hP'
    (gatePass_silent_memberFree hG) hT'

end Ix.Kernel.Semantics
