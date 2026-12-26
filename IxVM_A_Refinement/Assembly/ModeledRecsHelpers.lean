import IxVM_A_Refinement.Assembly.ModeledRecsGen
import IxVM_A_Refinement.Binding.ClauseRecursor

/-! # Checked-route modeled recursor block preparation (`ModeledRecsHelpers`)

Model-independent preparation and store-transport layer for checked modeled recursor blocks
(shared by both the binding closure fold and the typing fold):

1. `unionBasis_storeLevelsOk_at_Ec`: `StoreLevelsOk t Ec (Held (unionBasis R₁))` for the binding
   side's `R_use := unionBasis R₁`.
2. `ModeledRecsPrepared`: packages `spec : UniformBlockSpec`, `w : UniformRecsWitness`,
   `new := (spec.recs.map UniformBlockSpec.recInfo).reverse`, `UniformRecsProof rulesJW`,
   `StoreInv`, `RecShape`, `LvClauses` (`ThmLevels` + `StoreArR`), `Reads t E₀` / `StoredAs`,
   canonical `ModeledRecMemberLoaded` form, and `ModeledRecCompanionFacts` parametric over any
   target store `E` holding `R_use`.
3. `modeledRecs_prepare`: runs Stages 1A (`extract_obs_and_typed`), 1B (`recover_cert_and_shift`),
   and 2 (`build_uniform_recs_proof`), then constructs all store, arity, shape, reading, and
   companion invariants.
4. `ModeledRecsPrepared.loadCtx`: lifts `hrecForm₀` to `ModeledRecsLoadCtx` at any target store `E`
   holding `E₀`'s blobs and `rb`'s records/members.
-/

universe u

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Assembly
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (FlatEntry Held loadedAt mutsRoot)
open IxVM.Refinement.Binding.FamilyRecon (ReconView IndData StoreLevelsOk StoreIndParamsOk
  indDataAt ctorAt recTypeAt ruleBody ruleBodies elimLevel recAddrs)
open IxVM.Refinement.Decl (recLevelParams recLevelParams_length recLevelParams_perm
  invPosLevel invPosOf ruleGenPos)
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps RecRule RecRuleFire RuleCtorOk)
open Ix.Kernel.Semantics (NativeFam ConstantValCheckJ WrapRel letFree)
open Ix.Kernel.Model (rulesJ StoreArR ConstArR ArRes RecShape RecAt)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW UniformBlockSpec UniformRecSpec
  UniformRecsWitness UniformRecsProof UniformRecsChecked consRecs consRecsBare)

private theorem forall₂_iff_getElem_mrh {α β : Type _} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} :
    List.Forall₂ R l₁ l₂ ↔
      ∃ _ : l₁.length = l₂.length, ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i] := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a tl ih =>
    cases l₂ with
    | nil => simp
    | cons b tl' =>
      simp only [List.forall₂_cons, List.length_cons, Nat.add_right_cancel_iff, ih]
      constructor
      · rintro ⟨hab, hl, htl⟩
        refine ⟨hl, fun i h₁ h₂ => ?_⟩
        cases i with
        | zero => exact hab
        | succ i' => exact htl i' (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
      · rintro ⟨hl, h⟩
        exact ⟨h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hl,
          fun i h₁ h₂ => h (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩

private theorem piDomAt_of_stripPis :
    ∀ {n : Nat} {e dom body : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {bm : BinderMeta},
      e.stripPis n = some (bs, .forallE dom body bm) →
      Core.piDomAt n e = some dom
  | 0, _, _, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩; rfl
  | n + 1, .forallE _ b _, _, _, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h
    injection hp with _ hr; dsimp only at hr; rw [hr] at h1
    simp only [Core.piDomAt]
    exact piDomAt_of_stripPis h1
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h
  | _ + 1, .sort _, _, _, _, _, h | _ + 1, .const _ _, _, _, _, _, h
  | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

private theorem stripPis_add_left :
    ∀ (a b : Nat) {e : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {r : Core.KExpr},
      e.stripPis (a + b) = some (bs, r) → ∃ bs1 r1, e.stripPis a = some (bs1, r1)
  | 0, _, e, _, _, _ => ⟨[], e, rfl⟩
  | a + 1, b, .forallE d body m, _, _, h => by
    rw [Nat.succ_add] at h
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, _⟩ := h
    obtain ⟨bs1, r1, h2⟩ := stripPis_add_left a b h1
    exact ⟨(d, m) :: bs1, r1, by simp [Expr.stripPis, h2]⟩
  | a + 1, b, .bvar _, _, _, h | a + 1, b, .fvar _ _, _, _, h
  | a + 1, b, .sort _, _, _, h | a + 1, b, .const _ _, _, _, h
  | a + 1, b, .app _ _, _, _, h | a + 1, b, .lam _ _ _, _, _, h
  | a + 1, b, .letE _ _ _ _, _, _, h | a + 1, b, .lit _, _, _, h
  | a + 1, b, .proj _ _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h

private theorem held_of_agree_mrh {E₀ R : Ixon.Env}
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    {y : _root_.Address} {c : Ixon.Constant} (hh : Held R y) (hE₀ : recordOf E₀ y = some c) :
    recordOf R y = some c := by
  obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hh
  rwa [hagree y c₁ c hc₁ hE₀] at hc₁

/-! ## Section 1: Store-level, `invPosOf`, `recRuleEtaOf`, and arity helpers -/

/-- `StoreLevelsOk t Ec (Held (unionBasis R₁))` from `RecordsFor R₁ Ec` and `StoreLevelsParams`. -/
theorem unionBasis_storeLevelsOk_at_Ec {t : Ix.Kernel.RoleTable} {R₁ Ec : Ixon.Env}
    (hRc : RecordsFor R₁ Ec) (hLP : StoreLevelsParams t R₁) :
    StoreLevelsOk t Ec (Held (unionBasis R₁)) :=
  unionBasis_storeLevelsOk hRc (fun _ _ h => h) (fun _ _ h => h) hLP

private theorem recRuleEtaOf_append_recs {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hnewRec : ∀ cn ∈ new, ∃ cv mI rP rls, cn = .recInfo cv mI rP rls)
    (recName ctor : Key .anon) :
    Ix.Kernel.recRuleEtaOf (⟨new ++ env.consts⟩ : Env .anon).find? recName ctor =
      Ix.Kernel.recRuleEtaOf env.find? recName ctor := by
  unfold Ix.Kernel.recRuleEtaOf
  cases hc : env.find? ctor with
  | none =>
    cases hc2 : (⟨new ++ env.consts⟩ : Env .anon).find? ctor with
    | none => rfl
    | some ci =>
      obtain ⟨hmem, -⟩ := find?_append_new hc2 hc
      obtain ⟨cv, mI, rP, rls, rfl⟩ := hnewRec ci hmem
      rfl
  | some ci =>
    rw [hext.find hc]
    cases ci with
    | ctorInfo cvj nP nF =>
      dsimp only
      cases hfn : (cvj.type.piResult).getAppFn with
      | const T us =>
        dsimp only
        cases hT : env.find? T with
        | none =>
          cases hT2 : (⟨new ++ env.consts⟩ : Env .anon).find? T with
          | none => rfl
          | some ciT =>
            obtain ⟨hmem, -⟩ := find?_append_new hT2 hT
            obtain ⟨cv, mI, rP, rls, rfl⟩ := hnewRec ciT hmem
            rfl
        | some ciT =>
          rw [hext.find hT]
      | _ => rfl
    | _ => rfl

private theorem stripPis_invPosOf (lps : List LevelParam) :
    ∀ (n : Nat) {e body : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ bs', (invPosOf lps e).stripPis n = some (bs', invPosOf lps body)
  | 0, e, body, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [h.2]; rfl⟩
  | n + 1, .forallE d b m, body, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs1, r1⟩, h1, hp⟩ := h
    injection hp with _ hr; dsimp only at hr; rw [hr] at h1
    obtain ⟨bs', hbs'⟩ := stripPis_invPosOf lps n h1
    refine ⟨(invPosOf lps d, { m with pw := Ix.Kernel.Level.substPW (List.range lps.length) (lps.map .param) m.pw }) :: bs', ?_⟩
    simp only [invPosOf, Expr.instantiateLevelParams, Expr.stripPis]
    change Option.map (fun p => ((invPosOf lps d, { m with pw := Ix.Kernel.Level.substPW (List.range lps.length) (lps.map .param) m.pw }) :: p.1, p.2))
      ((invPosOf lps b).stripPis n) = _
    rw [hbs']; rfl
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem recRulePlain_inv {ty D B : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)}
    {bm : BinderMeta} {mI rP cnP : Nat} {cjLps : List LevelParam}
    (hpl : Ix.Kernel.Expr.recRulePlain ty mI rP cnP cjLps = true)
    (hst : ty.stripPis mI = some (bs, .forallE D B bm)) :
    ∃ T, D.getAppFn = .const T (cjLps.map .param) ∧
      D.getAppArgs.take cnP = (List.range cnP).map (fun k => (Expr.bvar (mI - 1 - k) : Core.KExpr)) := by
  unfold Ix.Kernel.Expr.recRulePlain at hpl
  rw [hst] at hpl
  simp only [Bool.and_eq_true, beq_iff_eq] at hpl
  obtain ⟨⟨_, _⟩, hfn, htake⟩ := hpl
  generalize hf : D.getAppFn = fhead at hfn
  cases fhead with
  | const T ls =>
    simp only [decide_eq_true_eq] at hfn
    exact ⟨T, by rw [hfn], htake⟩
  | _ => cases hfn

private theorem constsResolve_envBare_to_env2 {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    {e : Core.KExpr} (h : e.constsResolve (consRecsBare recs env) = true) :
    e.constsResolve (consRecs recs env) = true := by
  refine Expr.constsResolve_of_find (fun n hn => ?_) h
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
  unfold consRecsBare at hci
  rw [Ix.Kernel.Model.Uniform.consInfos_eq_append] at hci
  unfold consRecs
  rw [Ix.Kernel.Model.Uniform.consInfos_eq_append]
  rcases find?_append_cases _ hci with hm | ho
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    have hnm : r.cv.name = n := Ix.Kernel.Semantics.Env.find?_name hci
    have hmem2 : UniformBlockSpec.recInfo r ∈ (recs.map UniformBlockSpec.recInfo).reverse :=
      List.mem_reverse.mpr (List.mem_map_of_mem hr)
    cases hf : (⟨(recs.map UniformBlockSpec.recInfo).reverse ++ env.consts⟩ : Env .anon).find? n with
    | some _ => rfl
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf (UniformBlockSpec.recInfo r)
        (List.mem_append_left _ hmem2)
      simp [UniformBlockSpec.recInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hnm] at hnone
  · cases hf : (⟨(recs.map UniformBlockSpec.recInfo).reverse ++ env.consts⟩ : Env .anon).find? n with
    | some _ => rfl
    | none =>
      exfalso
      have hmem_e := Ix.Kernel.Semantics.Env.find?_mem ho
      have hnm := Ix.Kernel.Semantics.Env.find?_name ho
      have hnone := List.find?_eq_none.mp hf ci (List.mem_append_right _ hmem_e)
      simp [hnm] at hnone

private theorem ruleBodies_getElem? {V : ReconView} {f : Nat} {es : List FlatEntry}
    {fop : List Nat} {peers : List _root_.Address} {nP nMot nMin : Nat}
    {us recLvls : List Level} {aux : Bool} {sp : List Core.KExpr} {elim : Level}
    {blk : _root_.Address} {idx off : Nat} :
    ∀ {cs : List Nat} {bodies : List Core.KExpr} {j c : Nat} {cb_r : Core.KExpr},
      ruleBodies V f es fop peers nP nMot nMin us recLvls aux sp elim blk idx off cs = some bodies →
      cs[j]? = some c →
      bodies[j]? = some cb_r →
      ∃ cty cnp, V.ctor blk idx c = some (cty, cnp) ∧
        ruleBody V f es fop peers cty (off + c) nP nMot nMin cnp us recLvls aux sp elim = some cb_r
  | [], _, _, _, _, h, hcs, _ => by cases hcs
  | c0 :: cs, bodies, j, c, cb_r, h, hcs, hbod => by
    simp only [ruleBodies] at h
    cases hct : V.ctor blk idx c0 with
    | none => rw [hct] at h; cases h
    | some p =>
      rcases p with ⟨cty0, cnp0⟩
      rw [hct] at h; dsimp only at h
      cases hrb : ruleBody V f es fop peers cty0 (off + c0) nP nMot nMin cnp0 us recLvls aux sp elim with
      | none => rw [hrb] at h; cases h
      | some b0 =>
        rw [hrb] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨rest, hrest, rfl⟩ := h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hcs hbod
          subst hcs; subst hbod
          exact ⟨cty0, cnp0, hct, hrb⟩
        | succ j' =>
          exact ruleBodies_getElem? hrest hcs hbod

private theorem arRes_stripPis_dom {env : Env .anon} :
    ∀ {n : Nat} {e dom body : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {bm : BinderMeta},
      ArRes env e → e.stripPis n = some (bs, .forallE dom body bm) → ArRes env dom
  | 0, e, dom, body, _, bm, he, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    exact ⟨(Bool.and_eq_true _ _ |>.mp he.ar).1, (Bool.and_eq_true _ _ |>.mp he.res).1⟩
  | n + 1, .forallE t b m, dom, body, _, bm, he, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h
    injection hp with _ hr; subst hr
    exact arRes_stripPis_dom
      ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩ h1
  | _ + 1, .bvar _, _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, _, h
  | _ + 1, .sort _, _, _, _, _, _, h | _ + 1, .const _ _, _, _, _, _, _, h
  | _ + 1, .app _ _, _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, _, h => by simp [Expr.stripPis] at h

private theorem constsResolve_getAppArgs_mrh {env : Env .anon} :
    ∀ {e : Core.KExpr}, e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f x, h, a, ha => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact constsResolve_getAppArgs_mrh h.1 a hf
    · exact h.2
  | .bvar _, _, _, ha | .fvar _ _, _, _, ha | .sort _, _, _, ha | .const _ _, _, _, ha
  | .lam _ _ _, _, _, ha | .forallE _ _ _, _, _, ha | .letE _ _ _ _, _, _, ha
  | .lit _, _, _, ha | .proj _ _ _, _, _, ha => by simp [Expr.getAppArgs] at ha

private theorem constsResolve_lowerBVars_mrh {env : Env .anon} (s : Nat) :
    ∀ (e : Core.KExpr) (c : Nat), (e.lowerBVars s c).constsResolve env = e.constsResolve env
  | .bvar _, _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars_mrh s f c, constsResolve_lowerBVars_mrh s a c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars_mrh s t c, constsResolve_lowerBVars_mrh s b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars_mrh s t c, constsResolve_lowerBVars_mrh s v c,
      constsResolve_lowerBVars_mrh s b (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mrh s e c]

private theorem binderDomAfter_eq_of_stripPis {n : Nat} {e dom body : Core.KExpr}
    {bs : List (Core.KExpr × BinderMeta)} {bm : BinderMeta}
    (h : e.stripPis n = some (bs, .forallE dom body bm)) :
    Binding.FamilyFlat.binderDomAfter n e = some dom := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩; rfl
  | succ n ih =>
    cases e with
    | forallE _ b _ =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h
      injection hp with _ hr; dsimp only at hr; rw [hr] at h1
      simpa [Binding.FamilyFlat.binderDomAfter, Binding.FamilyFlat.peelForalls] using ih h1
    | _ => simp [Expr.stripPis] at h

private theorem constAddrOf_recBlock_cases {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} (hmuts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc)
    {x : _root_.Address} (hx : ConstAddrOf rb crb x) :
    ∃ k rc, rs[k]? = some (.recr rc) ∧ x = IxVM.V05.memberAddr rb k (.recr rc) := by
  rcases hx with ⟨-, hst⟩ | ⟨rs', k, m, hmuts', hget, hxm⟩
  · exact (standalone_not_block hst ⟨rs, hmuts⟩).elim
  · have he : rs' = rs := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hmuts)
    subst he
    obtain ⟨rc, rfl⟩ := hrecrs m (by simpa using Array.mem_of_getElem? hget)
    rcases hxm with rfl | ⟨ind, j, hind, -, -⟩
    · exact ⟨k, rc, hget, rfl⟩
    · cases hind

private theorem recLps_eq_recLevelParams {bnl off : Nat} (hoff : off ≤ 1) :
    Ix.Kernel.Reader.recLps (decide (bnl + off = bnl + 1)) (List.range bnl) =
      recLevelParams bnl off := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
  · simp [Ix.Kernel.Reader.recLps, recLevelParams]
  · simp [Ix.Kernel.Reader.recLps, recLevelParams]

/-! ## Section 2: `ModeledRecsPrepared` and `modeledRecs_prepare` -/

/-- Complete prepared bundle for a checked modeled recursor block `crb` (members `rs`) at `rb`,
ready to step both `EnvModelNU` (`UniformRecsChecked rulesJW`) and `FoldClauseWith` at any target
store `E` holding `R_use` and `E₀`'s blobs. -/
structure ModeledRecsPrepared (t : Ix.Kernel.RoleTable) (E₀ R_use : Ixon.Env)
    (env : Env .anon) (rb : _root_.Address) (crb : Ixon.Constant)
    (rs : Array Ixon.MutConst) : Type where
  spec : UniformBlockSpec .anon
  w : UniformRecsWitness .anon
  new : List (ConstantInfo .anon)
  new_eq : new = (spec.recs.map UniformBlockSpec.recInfo).reverse
  env_eq : consRecs spec.recs env = ⟨new ++ env.consts⟩
  hproof : UniformRecsProof (rulesJW (md := .anon)) env spec (consRecs spec.recs env) w
  hext : EnvExt env ⟨new ++ env.consts⟩
  hnd : (new.map ConstantInfo.name).Nodup
  hfr : ∀ ci ∈ new, env.find? ci.name = none
  hstore : Ix.Kernel.Open.StoreInv ⟨new ++ env.consts⟩
  hrecShape : RecShape ⟨new ++ env.consts⟩
  hlv : LvClauses ⟨new ++ env.consts⟩
  hnewRec : ∀ cn ∈ new,
    (∃ cv mI rP rls, cn = .recInfo cv mI rP rls) ∧
    ∃ x, ConstAddrOf rb crb x ∧ cn.name = Core.keyOf t x
  hnotOp : ∀ ci ∈ new, ci.name ∉ RoleOps.opNames
  hreads : ∀ x, ConstAddrOf rb crb x →
    ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀
  hnames : ∀ ci ∈ new, (∃ x, ConstAddrOf rb crb x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s
  hfound : ∀ x, ConstAddrOf rb crb x →
    ∃ ci, (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t x) = some ci
  hrecForm₀ : ∀ (p : Ixon.RecursorProj) (rc : Ixon.Recursor), p.block = rb →
    rs[p.idx.toNat]? = some (.recr rc) →
    ∃ (ps : List LevelParam) (ty₀ : Core.KExpr)
      (rules₀ : List (RecRule .anon)) (cv' : ConstantVal .anon)
      (rules' : List (RecRule .anon)),
      ps.Perm (List.range ps.length) ∧
      (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
        (blockSelf t rb rs)).read rc.typ = .ok ty₀ ∧
      List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
        rl₀.nfields = ru.fields.toNat ∧
        (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
          (blockSelf t rb rs)).read ru.rhs = .ok rl₀.rhs) rc.rules.toList rules₀ ∧
      ModeledRecMemberLoaded crb rs p rc ps ty₀ rules₀ cv' rules' ∧
      (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.rprjAddr rb p.idx.toNat)) =
        some (.recInfo ⟨Core.keyOf t (Core.rprjAddr rb p.idx.toNat), ps, cv'.type⟩
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules')
  hcompanions : ∀ {E : Ixon.Env} {lim : Option Nat},
    Ingress.EnvDecoded E →
    (∀ y c, recordOf R_use y = some c → recordOf E y = some c) →
    ∀ cv mI rP rls, ConstantInfo.recInfo cv mI rP rls ∈ new →
      ModeledRecCompanionFacts ⟨E, ⟨new ++ env.consts⟩, t, lim⟩ cv mI rP rls

/-- **Full modeled recursor block preparation**: runs observation extraction, certificate recovery,
and `build_uniform_recs_proof`, then discharges `StoreInv`, `RecShape`, `LvClauses`, `Reads`,
`ModeledRecMemberLoaded`, and `ModeledRecCompanionFacts`. -/
theorem modeledRecs_prepare {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_use Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hrs_pos : 0 < rs.size)
    (hmem : ∀ k < rs.size, Claim.MemberCheckedLimAt calls bAddr t rb rs k lim)
    (hused₀ : Decl.UsedRefsStored t env crb)
    (hfresh : ∀ x, ConstAddrOf rb crb x → env.find? (Core.keyOf t x) = none)
    (hkeys : ∀ x, ConstAddrOf rb crb x → Decl.KeyFree (keyOf t x))
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hR_lv_Ec : StoreLevelsOk t Ec (Held R_use))
    (hR_par : StoreIndParamsOk E₀ (Held R_use))
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    Nonempty (ModeledRecsPrepared t E₀ R_use env rb crb rs) := by
  -- Stages 1A, 1B, 2
  obtain ⟨B⟩ := extract_obs_and_typed ht htwf hC hpin hRc hpins hnd hS hH hst hfr hrs_pos hmem
    hused₀ hfresh hR_agree hR_le_Ec hR_cl hR_blob hR_lv hR_par hR_env hR_bas hprov
  obtain ⟨C⟩ := recover_cert_and_shift B ht htwf hC hpin hRc hpins hnd hH hst hfr
    hR_agree hR_le_Ec hR_bas hprov
  obtain ⟨G⟩ := build_uniform_recs_proof B C ht htwf hC hpin hRc hpins hnd hS hH hst hfr
    hused₀ hfresh hR_agree hR_le_Ec hR_cl hR_blob hR_lv hR_lv_Ec hR_env hR_bas hprov
  set lpsR := recLevelParams B.obs.bnl B.obs.off
  let new : List (ConstantInfo .anon) := (G.spec.recs.map UniformBlockSpec.recInfo).reverse
  let env₂ : Env .anon := ⟨new ++ env.consts⟩
  have henv_eq : consRecs G.spec.recs env = env₂ :=
    Ix.Kernel.Model.Uniform.consInfos_eq_append env (G.spec.recs.map UniformBlockSpec.recInfo)
  have hrc_of_lt : ∀ k (hk : k < rs.size), ∃ rc, rs[k]? = some (.recr rc) := fun k hk => by
    obtain ⟨rc, hrc⟩ := hfr.recrs (rs[k]'hk) (by simp)
    exact ⟨rc, by rw [Array.getElem?_eq_getElem hk, hrc]⟩
  have hnew_names : new.map ConstantInfo.name = (G.spec.recs.map (·.cv.name)).reverse := by
    simp only [new, List.map_reverse, List.map_map]
    rfl
  have hnd_new : (new.map ConstantInfo.name).Nodup := by
    rw [hnew_names, List.nodup_reverse]; exact G.hproof.recs_nodup
  have hfr_new : ∀ ci ∈ new, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hci)
    exact G.hproof.recs_fresh r hr
  have hext : EnvExt env env₂ :=
    Ix.Kernel.Model.Uniform.UniformRecsChecked.envExt ⟨G.w, henv_eq ▸ G.hproof⟩
  -- Indexing bijection between `new` and `k < rs.size`
  have hmem_new_idx : ∀ ci ∈ new,
      ∃ (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc)) (r : UniformRecSpec .anon),
        G.spec.recs[k]? = some r ∧ ci = UniformBlockSpec.recInfo r := by
    intro ci hci
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hci)
    obtain ⟨k, hk_r, rfl⟩ := List.mem_iff_getElem.mp hr
    have hk : k < rs.size := G.hrecs_len ▸ hk_r
    obtain ⟨rc, hrc⟩ := hrc_of_lt k hk
    exact ⟨k, rc, hrc, G.spec.recs[k]'hk_r, List.getElem?_eq_getElem hk_r, rfl⟩
  have hfind_rec : ∀ (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc))
      (r : UniformRecSpec .anon), G.spec.recs[k]? = some r →
      env₂.find? r.cv.name = some (UniformBlockSpec.recInfo r) := by
    intro k rc hrc r hr
    have hmem_r : UniformBlockSpec.recInfo r ∈ new :=
      List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_of_getElem? hr))
    have hnd₂ : (env₂.consts.map ConstantInfo.name).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hnd_new, hnd, fun n hn1 n' hn2 hne => ?_⟩
      subst hne
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hn1
      obtain ⟨ci', hci', hnm'⟩ := List.mem_map.mp hn2
      have hf : env.find? ci'.name = some ci' := Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci' hci'
      rw [hnm', hfr_new ci hci] at hf; cases hf
    exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd₂ (UniformBlockSpec.recInfo r)
      (List.mem_append_left _ hmem_r)
  have hnewRec : ∀ cn ∈ new,
      (∃ cv mI rP rls, cn = .recInfo cv mI rP rls) ∧
      ∃ x, ConstAddrOf rb crb x ∧ cn.name = Core.keyOf t x := by
    intro cn hcn
    obtain ⟨k, rc, hrc, r, hr, rfl⟩ := hmem_new_idx cn hcn
    obtain ⟨r', hr', hcv', -⟩ := G.hrec_at k rc hrc
    have heq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
    refine ⟨⟨r.cv, r.majorIdx, r.numRecParams, r.rules, rfl⟩,
      IxVM.V05.memberAddr rb k (.recr rc),
      Or.inr ⟨rs, k, .recr rc, hfr.muts, hrc, Or.inl rfl⟩, ?_⟩
    show r.cv.name = Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))
    rw [hcv']
  have hnotOp : ∀ ci ∈ new, ci.name ∉ RoleOps.opNames := by
    intro ci hci
    obtain ⟨-, x, hx, hnm⟩ := hnewRec ci hci
    rw [hnm]
    exact not_mem_opNames_of_keyFree (hkeys x hx)
  have hnames : ∀ ci ∈ new, (∃ x, ConstAddrOf rb crb x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s := by
    intro ci hci
    obtain ⟨-, x, hx, hnm⟩ := hnewRec ci hci
    exact Or.inl ⟨x, hx, by rw [hnm]; exact LoadedReads.keyOf_eq t x⟩
  have hfound : ∀ x, ConstAddrOf rb crb x → ∃ ci, env₂.find? (Core.keyOf t x) = some ci := by
    intro x hx
    obtain ⟨k, rc, hrc, rfl⟩ := constAddrOf_recBlock_cases hfr.muts hfr.recrs hx
    obtain ⟨r, hr, hcv, -⟩ := G.hrec_at k rc hrc
    exact ⟨UniformBlockSpec.recInfo r, by
      have hf := hfind_rec k rc hrc r hr
      rwa [hcv] at hf⟩
  -- `StoreInv env₂` via `storeInv_append_recs`
  have hstore : Ix.Kernel.Open.StoreInv env₂ := by
    refine storeInv_append_recs hC.store hext (fun c hc => ?_)
      (fun c hc tbl he => by obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec c hc; rw [h1] at he; cases he)
      (fun cv mI rP rls hmem_c rl hrl => ?_)
    · -- `ConstWF env₂ c`
      obtain ⟨k, rc, hrc, r, hr, rfl⟩ := hmem_new_idx c hc
      obtain ⟨r', hr', hcv', -, -, -, hrlen', hrules'⟩ := G.hrec_at k rc hrc
      have heq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
      set T := B.entries k rc hrc
      have hk_cls : k < G.w.g.cls.length := by
        rw [← G.hproof.recs_len, G.hrecs_len]; exact (Array.getElem?_eq_some_iff.mp hrc).1
      obtain ⟨r₂, ci₂, cvRi, xs, gty, hr₂, -, -, -, -, -, -, -, hcv_chk, -, hty_arm, hrl_len, hrl_ok⟩ :=
        G.hproof.recs_ok k hk_cls
      have hr2_eq : r₂ = r := Option.some.inj (hr₂.symm.trans hr); subst r₂
      have hty_fv : r.cv.type.hasFvar = false := by
        rw [hcv', Decl.invPosOf_hasFvar]; exact T.e.ty_hasFvar
      have hty_lpd : r.cv.type.allLevelParamsDefined r.cv.levelParams = true := by
        rw [hcv']
        exact Decl.invPosOf_allLevelParamsDefined
          (by rw [recLevelParams_length B.obs.off_le]; exact T.e.ty_lvls)
      have hty_cr : r.cv.type.constsResolve env₂ = true := by
        rw [hcv', Decl.invPosOf_constsResolve]
        exact Expr.constsResolve_of_find (fun n hn => by
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn; rw [hext.find hci]; rfl) T.hty_cr
      have hty_lb : r.cv.type.looseBVarsBounded 0 = true := by
        rw [hcv', Decl.invPosOf_looseBVarsBounded]; exact T.e.ty_loose
      refine constWF_recInfo hty_fv hty_lpd hty_cr hty_lb (fun rl hrl => ?_)
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_xs : j < xs.length := hrl_len ▸ hj_r
      obtain ⟨x, rl', gen, _, hrl', -, -, -, -, -, hrl_body, _, _, _, hpl_arm, hnst_arm⟩ := hrl_ok j hj_xs
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq]
      have hrl_ws : rl'.rhs.hasFvar = false ∧ rl'.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
          rl'.rhs.constsResolve env₂ = true ∧ rl'.rhs.looseBVarsBounded 0 = true := by
        rcases hrl_body with ⟨_, _, _, _, _, _, _, _, _, _, hcrA, _, _, _, hrhs_eq | hrhs_wf⟩ |
          ⟨_, _, _, hfv, hlb, hlpd, hcr_b, -⟩
        · have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
          have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
          obtain ⟨rl'', hrl'', _, _, _, hrhs'', -⟩ := hrules' j _ hru
          have heq'' : rl' = rl'' := Option.some.inj (hrl'.symm.trans hrl'')
          subst heq''
          set R := T.hrule_typed j _ hru
          refine ⟨by rw [hrhs'', Decl.invPosOf_hasFvar]; exact R.hrhs_fv,
            by rw [hrhs'', hcv']
               exact Decl.invPosOf_allLevelParamsDefined
                 (by rw [recLevelParams_length B.obs.off_le]; exact R.hrhs_lpd),
            ?_,
            by rw [hrhs'', Decl.invPosOf_looseBVarsBounded]; exact R.hrhs_lb⟩
          rw [← henv_eq]
          exact constsResolve_envBare_to_env2 (hrhs_eq ▸ hcrA)
        · exact ⟨hrhs_wf.1, hrhs_wf.2.2.1, henv_eq ▸ constsResolve_envBare_to_env2 hrhs_wf.2.2.2.1, hrhs_wf.2.1⟩
        · exact ⟨hfv, hlpd, henv_eq ▸ constsResolve_envBare_to_env2 hcr_b, hlb⟩
      refine ⟨hrl_ws.1, hrl_ws.2.1, hrl_ws.2.2.1, hrl_ws.2.2.2, fun lvls pins hfire => ?_⟩
      cases hmem_ci : ci₂.member with
      | some m =>
        have hp := hpl_arm (by rw [hmem_ci]; rfl)
        rw [hp] at hfire; cases hfire
      | none =>
        rcases hnst_arm (by rw [hmem_ci]; rfl) with hin | ⟨lvls', pins', hfn', hle, hlv, hpins', hst⟩
        · rw [hin] at hfire; cases hfire
        · rw [hfn'] at hfire
          injection hfire with hlv_eq hp_eq; subst hlv_eq; subst hp_eq
          refine ⟨hle, hlv, fun pin hpin' => ?_, hst⟩
          obtain ⟨p1, p2, p3, p4⟩ := hpins' pin hpin'
          exact ⟨p1, p2, Expr.constsResolve_of_find (fun n hn => by
            obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn; rw [hext.find hci]; rfl) p3, p4⟩
    · -- `RuleCtorOk`, `k`, `eta`
      obtain ⟨k, rc, hrc, r, hr, hci_eq⟩ := hmem_new_idx (.recInfo cv mI rP rls) hmem_c
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci_eq
      have hk_cls : k < G.w.g.cls.length := by
        rw [← G.hproof.recs_len, G.hrecs_len]; exact (Array.getElem?_eq_some_iff.mp hrc).1
      obtain ⟨r₂, _, _, xs, _, hr₂, -, -, -, -, -, -, -, -, -, -, hrl_len, hrl_ok⟩ :=
        G.hproof.recs_ok k hk_cls
      have hr2_eq : r₂ = r := Option.some.inj (hr₂.symm.trans hr); subst r₂
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      obtain ⟨_, rl', _, _, hrl', -, -, -, -, -, _, hrc_ok, hk_ok, heta_ok, -⟩ :=
        hrl_ok j (hrl_len ▸ hj_r)
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq]
      refine ⟨hrc_ok.mono (fun _ _ _ h => hext.find h),
        fun hk' => Ix.Kernel.recRuleKOf_mono (fun _ _ _ h => hext.find h) (hk_ok hk').1,
        fun he' => Ix.Kernel.recRuleEtaOf_mono (fun _ _ _ h => hext.find h) (heta_ok he')⟩
  -- `RecShape env₂` via `recShape_append_recs` + `recAt_of_modeledRec`
  have hrecShape : RecShape env₂ := by
    refine recShape_append_recs hC.store hC.recShape hext fun cv mI rP rls hmem_c => ?_
    obtain ⟨k, rc, hrc, r, hr, hci_eq⟩ := hmem_new_idx (.recInfo cv mI rP rls) hmem_c
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci_eq
    obtain ⟨r', hr', hcv', -, hrP', hmI', hrlen', hrules'⟩ := G.hrec_at k rc hrc
    have heq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
    set T := B.entries k rc hrc
    obtain ⟨bs_m, hm_strip⟩ := stripPis_invPosOf lpsR (B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni) T.e.maj_strip
    have hstrip_r : r.cv.type.stripPis r.majorIdx =
        some (bs_m, .forallE (invPosOf lpsR T.e.maj_dom) (invPosOf lpsR T.e.maj_body)
          { T.e.maj_bm with pw := Ix.Kernel.Level.substPW (List.range lpsR.length) (lpsR.map .param) T.e.maj_bm.pw }) := by
      rw [hcv', hmI']
      simpa [invPosOf, Expr.instantiateLevelParams] using hm_strip
    refine recAt_of_modeledRec (fun rl hrl => ?_) (fun rl hrl => ?_) (fun rl hrl hpl => ?_)
      (fun rl hrl cvj a b hfC bs D B' m hst T_k us hfn => ?_)
    · -- `eta`
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', -, -, -, -, -, heta', -⟩ := hrules' j _ hru
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq, heta', recRuleEtaOf_append_recs hext (fun cn hcn => (hnewRec cn hcn).1)]
    · -- `k = false`
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', -, -, -, -, hk', -⟩ := hrules' j _ hru
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq, hk']
    · -- `plainIdx`
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', -, -, hcP', -⟩ := hrules' j _ hru
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq]
      refine ⟨bs_m, invPosOf lpsR T.e.maj_dom, invPosOf lpsR T.e.maj_body, _, hstrip_r, ?_⟩
      rw [hcP', (T.hrule_typed j _ hru).hnPc_eq, hmI', hrP',
        show B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni - (B.obs.np + rs.size + B.obs.tot) = T.e.pInfo.ni by omega]
      unfold invPosOf
      rw [Decl.getAppArgs_instantiateLevelParams, ← List.map_drop, T.e.maj_args_eq, T.e.maj_args_drop, List.map_map]
      rfl
    · -- `ctorHead`
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', hctor', -, -, -, -, -, hpiRes⟩ := hrules' j _ hru
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq] at hfC
      set R := T.hrule_typed j _ hru
      have hnmC : R.cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
        Core.WhnfAux.name_of_find R.hfindC
      have hfC_old : env.find? rl'.ctor = some (.ctorInfo R.cvC R.nPc R.nFj) := by
        rw [hctor', hnmC]; exact R.hfindC
      have hcvj_eq : cvj = R.cvC :=
        (ConstantInfo.ctorInfo.inj (Option.some.inj (hfC.symm.trans (hext.find hfC_old)))).1
      subst cvj
      have hpair := Option.some.inj (hst.symm.trans hstrip_r)
      have hD_eq : D = invPosOf lpsR T.e.maj_dom := (Expr.forallE.inj (Prod.mk.inj hpair).2).1
      rw [hD_eq] at hfn; unfold invPosOf at hfn
      rw [Decl.getAppFn_instantiateLevelParams, T.e.maj_fn] at hfn
      simp only [Expr.instantiateLevelParams, Expr.const.injEq] at hfn
      obtain ⟨rfl, -⟩ := hfn
      exact hpiRes
  -- `LvClauses env₂` (`ThmLevels` + `StoreArR`) via `lvClauses_append_noVal`
  have hlv : LvClauses env₂ := by
    refine lvClauses_append_noVal ⟨hC.thmLevels, hC.storeArR⟩ hext
      (fun c hc cv v he => by obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec c hc; rw [h1] at he; cases he)
      (fun c hc cv v h he => by obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec c hc; rw [h1] at he; cases he)
      (fun c hc => ?_)
    obtain ⟨k, rc, hrc, r, hr, rfl⟩ := hmem_new_idx c hc
    obtain ⟨r', hr', hcv', -, hrP', hmI', hrlen', hrules'⟩ := G.hrec_at k rc hrc
    have heq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
    set T := B.entries k rc hrc
    have hty_arRes_env : ArRes env r.cv.type := by
      have hres := Ix.Kernel.Model.arRes_of_cvCheck T.hcv_check
      simpa only [hcv'] using hres
    have hty_arRes : ArRes env₂ r.cv.type := hty_arRes_env.mono hext.find
    -- Prepare `ArRes env` for all flat entries (ind, params, ctors) and `V₀.unfold`
    let V₀ := ReconView.ofStore t E₀
    have hUnf_arRes : ∀ k_u us v, (env.find? k_u).isSome = true →
        V₀.unfold k_u us = some (some v) → ArRes env v := fun k_u us v hfk hunf =>
      ⟨unfold_arOk_of_prov_mr htwf hpin hC.storeArR hR_agree hR_blob hR_bas hprov k_u us v hfk hunf,
       unfold_constsResolve_of_prov_mr htwf hpin hC.store.wf hR_agree hR_blob hR_bas hprov k_u us v hfk hunf⟩
    have hflat_params_arRes : ∀ e ∈ B.obs.flat, ∀ s ∈ e.params, ArRes env s := by
      intro e he s hs
      obtain ⟨c_e, hc_fl, hc_eq⟩ := List.getElem_of_mem he
      have hc_rs : c_e < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc_e, hrc_e⟩ := hrc_of_lt c_e hc_rs
      set Te := B.entries c_e rc_e hrc_e
      have he_at : B.obs.flat[c_e]? = some e := by rw [List.getElem?_eq_getElem hc_fl, hc_eq]
      have he_eq : e = Te.e.ek := Option.some.inj (he_at.symm.trans Te.e.ek_at)
      cases hax : e.aux with
      | false =>
        have hlt_os : c_e < B.obs.os.length := (B.obs.flat_aux_iff c_e e he_at).mp hax
        have hlt_msB : c_e < B.msB.size := B.obs.os_len ▸ hlt_os
        obtain ⟨ind_o, hind_o, -⟩ := C.cert.ms_indc c_e hlt_msB
        obtain ⟨eo, heo, -, hpar0, -⟩ := B.obs.flat_orig_at c_e ind_o hind_o
        have heo_eq : eo = e := Option.some.inj (heo.symm.trans he_at)
        rw [← heo_eq, hpar0] at hs; cases hs
      | true =>
        obtain ⟨ty_a, d_a, info_a, hld_a, hdom_a, -, -, hpar_a⟩ :=
          B.obs.flat_record_aux.2.2 c_e rc_e e hrc_e he_at
        have hty_eq : ty_a = Te.e.ty := Option.some.inj (hld_a.symm.trans Te.e.ty_loaded)
        subst ty_a
        have hdom_Te := binderDomAfter_eq_of_stripPis Te.e.maj_strip
        have hN_eq : rc_e.params.toNat + rc_e.motives.toNat + rc_e.minors.toNat + rc_e.indices.toNat =
            B.obs.np + rs.size + B.obs.tot + Te.e.pInfo.ni := by
          rw [Te.e.params_eq, Te.e.motives_eq, Te.e.minors_eq, Te.e.indices_eq]
        rw [hN_eq] at hdom_a
        have hd_eq : d_a = Te.e.maj_dom := Option.some.inj (hdom_a.symm.trans hdom_Te)
        subst d_a
        rw [← hpar_a hax] at hs
        obtain ⟨a, ha_take, rfl⟩ := List.mem_map.mp hs
        have ha_mem : a ∈ Te.e.maj_dom.getAppArgs := List.mem_of_mem_take ha_take
        have hdom_ar : ArRes env Te.e.maj_dom := arRes_stripPis_dom ⟨Te.hty_ar, Te.hty_cr⟩ Te.e.maj_strip
        exact ⟨by rw [arOk_lowerBVars]; exact arOk_getAppArgs hdom_ar.ar a ha_mem,
          by rw [constsResolve_lowerBVars_mrh]; exact constsResolve_getAppArgs_mrh hdom_ar.res a ha_mem⟩
    have hflat_ind_arRes : ∀ e ∈ B.obs.flat, ∀ info, V₀.ind e.addr = some (some info) →
        ArRes env info.ty ∧ (∀ s ∈ e.params, ArRes env s) ∧
        (∀ ci, env.find? (V₀.key e.addr) = some ci → ci.toConstantVal.levelParams.length = e.levels.length) := by
      intro e he info hinfo
      obtain ⟨c_e, hc_fl, hc_eq⟩ := List.getElem_of_mem he
      have hc_rs : c_e < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc_e, hrc_e⟩ := hrc_of_lt c_e hc_rs
      set Te := B.entries c_e rc_e hrc_e
      have he_at : B.obs.flat[c_e]? = some e := by rw [List.getElem?_eq_getElem hc_fl, hc_eq]
      have he_eq : e = Te.e.ek := Option.some.inj (he_at.symm.trans Te.e.ek_at)
      have haddr_e : e.addr = Te.e.paddr := by rw [he_eq]; exact Te.e.ek_addr
      have hinfo_eq : info = Te.e.pInfo :=
        Option.some.inj (Option.some.inj (hinfo.symm.trans (haddr_e.symm ▸ Te.e.pInfo_at)))
      subst info
      have hty_ar : Expr.arOk env Te.e.pInfo.ty = true :=
        arOk_of_exprEqPW (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem Te.hfindM)).1
          (exprLvEq_to_exprEqPW Te.hcvM_lvEq) (hC.storeArR.const Te.hfindM).type.ar
      refine ⟨⟨hty_ar, Te.hpInfo_cr⟩, hflat_params_arRes e he, fun ci hci => ?_⟩
      have hci_eq : ci = .indInfo Te.cvM Te.capsM :=
        Option.some.inj (hci.symm.trans (by show env.find? (Core.keyOf t e.addr) = _; rw [haddr_e]; exact Te.hfindM))
      subst ci
      simp only [ConstantInfo.toConstantVal, Te.hcvM_lps, List.length_range, he_eq, Te.hek_lvls_len]
    have hflat_ctor_arRes : ∀ e ∈ B.obs.flat, ∀ info, V₀.ind e.addr = some (some info) →
        ∀ j_c < info.nctors, ∀ cty cnp, V₀.ctor info.blk info.idx j_c = some (cty, cnp) →
          ArRes env cty ∧
          (∀ ci, env.find? (V₀.key (V₀.ctorAddr info.blk info.idx j_c)) = some ci →
            ci.toConstantVal.levelParams.length = e.levels.length) := by
      intro e he info hinfo j_c hj_c cty cnp hctor
      obtain ⟨c_e, hc_fl, hc_eq⟩ := List.getElem_of_mem he
      have hc_rs : c_e < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc_e, hrc_e⟩ := hrc_of_lt c_e hc_rs
      set Te := B.entries c_e rc_e hrc_e
      have he_at : B.obs.flat[c_e]? = some e := by rw [List.getElem?_eq_getElem hc_fl, hc_eq]
      have he_eq : e = Te.e.ek := Option.some.inj (he_at.symm.trans Te.e.ek_at)
      have haddr_e : e.addr = Te.e.paddr := by rw [he_eq]; exact Te.e.ek_addr
      have hinfo_eq : info = Te.e.pInfo :=
        Option.some.inj (Option.some.inj (hinfo.symm.trans (haddr_e.symm ▸ Te.e.pInfo_at)))
      subst info
      have hj_ru : j_c < rc_e.rules.size := Te.e.rules_len.symm ▸ hj_c
      have hru : rc_e.rules[j_c]? = some (rc_e.rules[j_c]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      set Re := Te.hrule_typed j_c _ hru
      have hcty_eq : cty = Re.cty := (Prod.mk.inj (Option.some.inj (hctor.symm.trans Re.hctor_E₀))).1
      subst cty
      have hcty_ar : Expr.arOk env Re.cty = true :=
        arOk_of_exprEqPW (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem Re.hfindC)).1
          (exprLvEq_to_exprEqPW Re.hcvC_lvEq) (hC.storeArR.const Re.hfindC).type.ar
      refine ⟨⟨hcty_ar, Re.hcty_cr⟩, fun ci hci => ?_⟩
      have hci_eq : ci = .ctorInfo Re.cvC Re.nPc Re.nFj := by
        have h1 : V₀.key (V₀.ctorAddr Te.e.pInfo.blk Te.e.pInfo.idx j_c) =
            Core.keyOf t (Core.cprjAddr Te.e.pInfo.blk Te.e.pInfo.idx j_c) := by
          simp only [V₀, ReconView.ofStore, LoadedReads.ctorAddr_eq_cprjAddr]; rfl
        rw [h1] at hci
        exact Option.some.inj (hci.symm.trans Re.hfindC)
      subst ci
      have hlpsC : Re.cvC.levelParams = List.range Te.e.pInfo.nl :=
        (C.hctor_lpd c_e rc_e hrc_e j_c _ hru).1
      simp only [ConstantInfo.toConstantVal, hlpsC, List.length_range, he_eq, Te.hek_lvls_len]
    -- Common fuel `f₀` at `V₀` for `T.e.Rty` and `T.e.bodies`
    obtain ⟨f₁, hf₁⟩ := T.e.Rty_ev
    obtain ⟨f₂, hf₂⟩ := T.e.bodies_ev
    let f₀ := max f₁ f₂
    have hRty₀ := hf₁ f₀ (Nat.le_max_left _ _)
    have hbodies₀ := hf₂ f₀ (Nat.le_max_right _ _)
    have hRty_cr : T.e.Rty.constsResolve env = true := by
      refine recTypeAt_constsResolve (fun k_u us v hfk hunf => (hUnf_arRes k_u us v hfk hunf).res)
        (fun e he => ?_) hRty₀
      obtain ⟨c_e, hc_fl, hc_eq⟩ := List.getElem_of_mem he
      have hc_rs : c_e < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc_e, hrc_e⟩ := hrc_of_lt c_e hc_rs
      set Te := B.entries c_e rc_e hrc_e
      have he_at : B.obs.flat[c_e]? = some e := by rw [List.getElem?_eq_getElem hc_fl, hc_eq]
      have he_eq : e = Te.e.ek := Option.some.inj (he_at.symm.trans Te.e.ek_at)
      have haddr_e : e.addr = Te.e.paddr := by rw [he_eq]; exact Te.e.ek_addr
      refine ⟨by change (env.find? (Core.keyOf t e.addr)).isSome = true; rw [haddr_e, Te.hfindM]; rfl,
        fun s hs => (hflat_params_arRes e he s hs).res, fun info hinfo => ?_⟩
      have hinfo_eq : info = Te.e.pInfo :=
        Option.some.inj (Option.some.inj (hinfo.symm.trans (haddr_e.symm ▸ Te.e.pInfo_at)))
      subst info
      refine ⟨Te.hpInfo_cr, fun j_c cty_c np_c hct_c => ?_⟩
      have hj_lt : j_c < Te.indM.ctors.size := by
        unfold V₀ ReconView.ofStore ctorAt at hct_c; dsimp only at hct_c
        rw [Te.hcbM₀] at hct_c; dsimp only at hct_c
        rw [Te.hcbM_muts] at hct_c; dsimp only at hct_c
        rw [Te.hmsM_at] at hct_c; dsimp only at hct_c
        cases hcj : Te.indM.ctors[j_c]? with
        | none => rw [hcj] at hct_c; cases hct_c
        | some _ => exact (Array.getElem?_eq_some_iff.mp hcj).1
      have hj_ru : j_c < rc_e.rules.size := by rw [Te.e.rules_len, Te.hpInfo_nctors]; exact hj_lt
      have hru : rc_e.rules[j_c]? = some (rc_e.rules[j_c]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      set Re := Te.hrule_typed j_c _ hru
      have hcty_eq : cty_c = Re.cty := (Prod.mk.inj (Option.some.inj (hct_c.symm.trans Re.hctor_E₀))).1
      exact ⟨by
        have h1 : V₀.key (V₀.ctorAddr Te.e.pInfo.blk Te.e.pInfo.idx j_c) =
            Core.keyOf t (Core.cprjAddr Te.e.pInfo.blk Te.e.pInfo.idx j_c) := by
          simp only [V₀, ReconView.ofStore, LoadedReads.ctorAddr_eq_cprjAddr]; rfl
        rw [h1, Re.hfindC]; rfl, hcty_eq ▸ Re.hcty_cr⟩
    have hRty_ar₂ : Expr.arOk env₂ T.e.Rty = true :=
      Ix.Kernel.Model.arOk_mono hext.find hRty_cr
        (recTypeAt_arOk hUnf_arRes hflat_ind_arRes hflat_ctor_arRes hRty₀)
    have hpeers_ar : ∀ p ∈ recAddrs rb rs, ∃ ci, env₂.find? (V₀.key p) = some ci ∧
        ci.toConstantVal.levelParams.length = ((List.range rc.lvls.toNat).map Level.param).length := by
      intro p hp
      obtain ⟨c_p, hc_p⟩ := List.mem_iff_getElem?.mp hp
      have hc_lt : c_p < rs.size := by
        have := (List.getElem?_eq_some_iff.mp hc_p).1
        simpa [recAddrs] using this
      obtain ⟨rc_p, hrc_p⟩ := hrc_of_lt c_p hc_lt
      have hp_eq : p = IxVM.V05.memberAddr rb c_p (.recr rc_p) := by
        simp only [recAddrs, List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, hrc_p,
          Option.map_some, Nat.zero_add, Option.some.injEq] at hc_p
        exact hc_p.symm
      obtain ⟨rp, hrp, hcvp, -⟩ := G.hrec_at c_p rc_p hrc_p
      refine ⟨UniformBlockSpec.recInfo rp, ?_, ?_⟩
      · have hf := hfind_rec c_p rc_p hrc_p rp hrp
        rw [hcvp] at hf
        simpa [V₀, ReconView.ofStore, hp_eq, LoadedReads.keyOf_eq] using hf
      · simp only [UniformBlockSpec.recInfo, ConstantInfo.toConstantVal, hcvp,
          lpsR, recLevelParams_length B.obs.off_le, T.e.lvls_eq, List.length_map, List.length_range]
    -- Apply `ConstArR.of_rec`
    have hk_cls : k < G.w.g.cls.length := by
      rw [← G.hproof.recs_len, G.hrecs_len]; exact (Array.getElem?_eq_some_iff.mp hrc).1
    obtain ⟨r₂, ci₂, _, xs, _, hr₂, -, -, -, -, -, -, -, -, -, -, hrl_len, hrl_ok⟩ :=
      G.hproof.recs_ok k hk_cls
    have hr2_eq : r₂ = r := Option.some.inj (hr₂.symm.trans hr); subst r₂
    refine Ix.Kernel.Model.ConstArR.of_rec hty_arRes fun rl hrl => ?_
    obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
    have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
    have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
    obtain ⟨rl', hrl', -, -, -, hrhs', -⟩ := hrules' j _ hru
    have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
    rw [hrl_eq]
    set R := T.hrule_typed j _ hru
    have hj_nct : j < T.e.pInfo.nctors := T.e.rules_len ▸ hj_ru
    obtain ⟨cty_j, cnp_j, hctor_j, hrb_j⟩ :=
      ruleBodies_getElem? hbodies₀ (List.getElem?_range hj_nct) R.hcb
    have hcty_eq : cty_j = R.cty := (Prod.mk.inj (Option.some.inj (hctor_j.symm.trans R.hctor_E₀))).1
    subst cty_j
    have hcty_ar : ArRes env R.cty :=
      ⟨arOk_of_exprEqPW (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)).1
        (exprLvEq_to_exprEqPW R.hcvC_lvEq) (hC.storeArR.const R.hfindC).type.ar, R.hcty_cr⟩
    have hcb_ar₂ : Expr.arOk env₂ R.cb_r = true :=
      ruleBody_arOk hext hUnf_arRes hcty_ar
        (hflat_params_arRes T.e.ek (List.mem_of_getElem? T.e.ek_at)) hpeers_ar hrb_j
    have hgen_ar₂ : Expr.arOk env₂ R.gen = true :=
      ruleGenPos_arOk hRty_ar₂ hcb_ar₂ (T.e.minors_eq ▸ R.hgen)
    have hgen_inv_ar₂ : Expr.arOk env₂ (invPosOf lpsR R.gen) = true := by
      unfold invPosOf; rw [arOk_instantiateLevelParams]; exact hgen_ar₂
    have hrhs_ar₂ : Expr.arOk env₂ rl'.rhs = true := by
      rw [hrhs']
      exact arOk_of_wrapRel R.hwrap_rule R.hlet_rhs
        (by rw [Decl.invPosOf_hasFvar]; exact R.hrhs_fv) hgen_inv_ar₂
    have hrhs_cr₂ : rl'.rhs.constsResolve env₂ = true := by
      have hwf_r := hstore.wf _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_of_getElem? hr))))
      exact (hwf_r.2.2.2.2.2.1 _ _ _ _ rfl rl' (hrl_eq ▸ List.getElem_mem hj_r)).2.2.1
    refine ⟨⟨hrhs_ar₂, hrhs_cr₂⟩, fun lvls pins hfire => ?_⟩
    obtain ⟨_, rl₂, _, _, hrl₂, -, -, -, -, -, -, -, -, -, hpl_arm, hnst_arm⟩ :=
      hrl_ok j (hrl_len ▸ hj_r)
    have heq₂ : rl₂ = rl' := Option.some.inj (hrl₂.symm.trans hrl'); subst heq₂
    cases hmem_ci : ci₂.member with
    | some _ =>
      have hp := hpl_arm (by rw [hmem_ci]; rfl)
      rw [hp] at hfire; cases hfire
    | none =>
      rcases hnst_arm (by rw [hmem_ci]; rfl) with hin | ⟨lvls', pins', hfn', _, _, _, pre, dom, body, bm, D, hst, _, hargs⟩
      · rw [hin] at hfire; cases hfire
      · rw [hfn'] at hfire
        injection hfire with h1 h2; subst h1; subst h2
        exact arRes_of_stripPis_major_pins hty_arRes hst hargs
  -- Per-entry canonical `Reads` and `ModeledRecMemberLoaded` bundle (shared by `hreads` and `hrecForm₀`)
  have hrec_entry_canon : ∀ (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc)),
      let p : Ixon.RecursorProj := ⟨k.toUInt64, rb⟩
      ∃ (ty₀ : Core.KExpr) (rules₀ rules₀_rd : List (RecRule .anon)) (r : UniformRecSpec .anon),
        G.spec.recs[k]? = some r ∧
        (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam lpsR)
          (blockSelf t rb rs)).read rc.typ = .ok ty₀ ∧
        List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
          rl₀.nfields = ru.fields.toNat ∧
          (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam lpsR)
            (blockSelf t rb rs)).read ru.rhs = .ok rl₀.rhs) rc.rules.toList rules₀ ∧
        ModeledRecMemberLoaded crb rs p rc lpsR ty₀ rules₀ r.cv r.rules ∧
        Reads t E₀ (IxVM.V05.memberAddr rb k (.recr rc))
          (.recInfo ⟨keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), lpsR, ty₀⟩
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules₀_rd) ∧
        StoredAs (UniformBlockSpec.recInfo r)
          (.recInfo ⟨keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), lpsR, ty₀⟩
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules₀_rd) := by
    intro k rc hrc
    have hk : k < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    have hk_u64 : k.toUInt64.toNat = k :=
      UInt64.toNat_ofNat_of_lt (by change k < 2 ^ 64; have := B.obs.rs_lt; omega)
    set T := B.entries k rc hrc
    obtain ⟨r, hr, hcv, -, hrP, hmI, hrlen, hrules_r⟩ := G.hrec_at k rc hrc
    obtain ⟨ind0, hmsB0, _, hbnl0, _⟩ := C.cert.ms_indc 0 B.obs.msB_pos
    have hbnl_ind0 : ind0.lvls.toNat = B.obs.bnl := hbnl0.trans C.hbnl_eq
    have hrc0_ex := hrc_of_lt 0 (Nat.lt_of_lt_of_le B.obs.msB_pos B.obs.msB_le_rs)
    obtain ⟨rc0, hrc0⟩ := hrc0_ex
    set T0 := B.entries 0 rc0 hrc0
    obtain ⟨e0, he0, -, -, he0_addr, -⟩ := B.obs.flat_orig_at 0 ind0 hmsB0
    have he0_iprj : e0.addr = Core.iprjAddr B.ib 0 := by
      rw [he0_addr, LoadedReads.memberAddr_indc]
    have hprim_strip : ∀ prim, (ReconView.ofStore t E₀).ind (Core.iprjAddr B.ib 0) = some (some prim) →
        ∃ bsP restP, prim.ty.stripPis B.obs.np = some (bsP, restP) := by
      intro prim hprim
      have hp0_addr : T0.e.paddr = Core.iprjAddr B.ib 0 := by
        have heq0 : e0 = T0.e.ek := Option.some.inj (he0.symm.trans T0.e.ek_at)
        rw [← T0.e.ek_addr, ← heq0, he0_iprj]
      have hprim_eq : prim = T0.e.pInfo :=
        Option.some.inj (Option.some.inj (hprim.symm.trans (hp0_addr ▸ T0.e.pInfo_at)))
      subst prim
      obtain ⟨cvM0, capsM0, bs0, s0, _, hfM0, _, hst0, -⟩ := C.cert.member_syn 0 B.obs.msB_pos
      have hf0_eq : env.find? (Core.keyOf t (Core.iprjAddr B.ib 0)) = some (.indInfo T0.cvM T0.capsM) := by
        rw [← hp0_addr]; exact T0.hfindM
      have hcv0_eq : cvM0 = T0.cvM := (ConstantInfo.indInfo.inj (Option.some.inj (hfM0.symm.trans hf0_eq))).1
      subst cvM0
      have hst_np : ∃ bsP restP, T0.cvM.type.stripPis B.obs.np = some (bsP, restP) :=
        stripPis_add_left B.obs.np (C.cert.nIdxs.getD 0 0) (by rw [← C.hnp_eq]; exact hst0)
      obtain ⟨bsP, restP, hstP⟩ := hst_np
      obtain ⟨bsP', restP', hstP', -⟩ := exprEqPW_stripPis B.obs.np (exprLvEq_to_exprEqPW T0.hcvM_lvEq) hstP
      exact ⟨bsP', restP', hstP'⟩
    have hfind0_ex : ∃ cv0 caps0, env.find? (Core.keyOf t (Core.iprjAddr B.ib 0)) = some (.indInfo cv0 caps0) := by
      obtain ⟨cvM0, capsM0, _, _, _, hfM0, -⟩ := C.cert.member_syn 0 B.obs.msB_pos
      exact ⟨cvM0, capsM0, hfM0⟩
    have hbd : Bounded calls := (hst.good env lim).2
    obtain ⟨tyP, htyP, htyP_lb, htyP_lpd, hrules_sc, hfamKey, hmajKey⟩ :=
      rec_raw_scoped_and_keys_of_header_lets ht hS hbd hfr.record hfr.muts (hfr.members k _ hrc) hrc
        B.obs.rs_gt_one B.obs.np_lt B.obs.rs_lt B.obs.tot_lt T.e
        ⟨e0, he0, he0_iprj⟩ hprim_strip hfind0_ex T.hwrap_raw
    have hlps_len : lpsR.length = rc.lvls.toNat := by
      rw [recLevelParams_length B.obs.off_le, T.e.lvls_eq]
    have hperm : lpsR.Perm (List.range lpsR.length) := recLevelParams_perm B.obs.off_le
    obtain ⟨ty₀, hty₀_rd, hty₀_lb, hty₀_lpd, hty₀_can, hty₀_ann⟩ :=
      loadedAt_to_recParam_canonAnn hperm (hlps_len.symm ▸ T.e.ty_loaded)
        (fun E_r hr => by
          have heq := Except.ok.inj (hr.symm.trans htyP); subst heq
          exact ⟨htyP_lb, hlps_len.symm ▸ htyP_lpd⟩)
    let rhss : List Core.KExpr := List.ofFn fun j : Fin rc.rules.size =>
      (T.hrule_typed j.1 (rc.rules[j.1]'j.2) (Array.getElem?_eq_getElem j.2)).rhs
    let ctors : List (Key .anon) := List.ofFn fun j : Fin rc.rules.size =>
      keyOf t (IxVM.V05.ctorAddr T.e.pInfo.blk T.e.pInfo.idx j.1)
    have hrhss_get : ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        rhss[j]? = some (T.hrule_typed j ru hru).rhs := by
      intro j ru hru
      have hj := (Array.getElem?_eq_some_iff.mp hru).1
      have hru_eq : rc.rules[j]'hj = ru := Option.some.inj ((Array.getElem?_eq_getElem hj).symm.trans hru)
      simp only [rhss, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
      cases hru_eq; rfl
    obtain ⟨rules₀, rls_c, hfa_read, hfa_ctors, hsc_rules, hcan_rules, hfa_can⟩ :=
      canonRules_of_loadedAt (cParams := rc.params.toNat) hperm
        (((Ingress.mutsRootOffset rs.toList k : Nat) : F) + 1)
        rc.rules.toList rhss ctors (by simp [rhss]) (by simp [ctors])
        (fun j ru rhs hru_l hrhs_l => by
          have hru : rc.rules[j]? = some ru := by rwa [← Array.getElem?_toList]
          have hrhs_eq : rhs = (T.hrule_typed j ru hru).rhs :=
            Option.some.inj (hrhs_l.symm.trans (hrhss_get j ru hru))
          subst rhs
          refine ⟨?_, fun E_r hr => hlps_len.symm ▸ hrules_sc j ru hru E_r hr⟩
          have hld := (T.hrule_typed j ru hru).hld
          simpa only [hlps_len, mutsRoot] using hld)
    have hcan_agree : List.Forall₂ (fun rl rl' : RecRule .anon => rl'.nfields = rl.nfields ∧ rl'.rhs = rl.rhs)
        rls_c r.rules := by
      rw [forall₂_iff_getElem_mrh]
      have hlen_c : rls_c.length = rc.rules.size := by
        have := hfa_can.length_eq; simp [rhss] at this; exact this
      refine ⟨hlen_c.trans hrlen.symm, fun j h1 h2 => ?_⟩
      have hj : j < rc.rules.size := hlen_c ▸ h1
      have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
      obtain ⟨rl_r, hrl_r, _, hnf_r, _, hrhs_r, -⟩ := hrules_r j _ hru
      have hget_r : r.rules[j]'h2 = rl_r := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hrl_r)
      have hget_c := (forall₂_iff_getElem_mrh.mp hfa_can).2 j h1 (by simp [rhss, hj])
      have hzip_j : (rc.rules.toList.zip rhss)[j]'(by simp [rhss, hj]) =
          (rc.rules[j]'hj, (T.hrule_typed j _ hru).rhs) := by
        simp [rhss, hj]
      rw [hzip_j] at hget_c
      rw [hget_r, hget_c.1, hget_c.2, hnf_r, hrhs_r, (T.hrule_typed j _ hru).hru_nf,
        (T.hrule_typed j _ hru).hnFj_eq]
      exact ⟨rfl, rfl⟩
    have hML : ModeledRecMemberLoaded crb rs ⟨k.toUInt64, rb⟩ rc lpsR ty₀ rules₀ r.cv r.rules :=
      { lvls := hlps_len
        tyBounded := hty₀_lb
        tyLevels := hty₀_lpd
        rulesScoped := hsc_rules
        kFalse := T.e.k_false
        ty := by rw [hk_u64, hcv]; simpa [mutsRoot] using hty₀_can
        rules := ⟨rls_c, by rw [hk_u64, T.e.k_false]; exact hcan_rules, hcan_agree⟩ }
    -- Construct `IndKeyAt` for family `B.ib, 0, ind0` and major `T.e.pInfo.blk, T.e.pInfo.idx, T.indM`
    have hInd0 : IndKeyAt t (recordOf E₀) (Core.keyOf t (Core.iprjAddr B.ib 0)) B.ib 0 ind0 := by
      have hp0_addr : T0.e.paddr = Core.iprjAddr B.ib 0 := by
        have heq0 : e0 = T0.e.ek := Option.some.inj (he0.symm.trans T0.e.ek_at)
        rw [← T0.e.ek_addr, ← heq0, he0_iprj]
      have hcm0 : recordOf E₀ (Core.iprjAddr B.ib 0) = some T0.cm := by rw [← hp0_addr]; exact T0.hcm₀
      have hkey_addr : Binding.FamilyFlat.keyAddr t (Core.keyOf t (Core.iprjAddr B.ib 0)) = some (Core.iprjAddr B.ib 0) := by
        rw [LoadedReads.keyOf_eq]; exact Binding.FamilyFlat.keyAddr_keyOf htwf _
      have hfind0_is : (env.find? (Core.keyOf t (Core.iprjAddr B.ib 0))).isSome = true := by
        obtain ⟨cv0, caps0, hf0⟩ := hfind0_ex; rw [hf0]; rfl
      have hblk0 : T0.ip.block = B.ib := by
        have h1 : recordOf B.obs.R' B.ib = some B.cib :=
          held_of_agree_mrh B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
        have hm0 := (B.obs.R'_usedClosed.2 B.ib B.cib B.msB h1 B.hmsB 0 (.indc ind0) hmsB0).1
        rw [LoadedReads.memberAddr_indc] at hm0
        have hceq : T0.cm = memberProjection B.ib 0 (.indc ind0) := (B.obs.R'_agree _ _ _ hm0 hcm0).symm
        have hip := T0.hcm_info; rw [hceq] at hip
        exact (congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj hip)).symm
      have hidx0 : T0.ip.idx.toNat = 0 := by
        have h1 : recordOf B.obs.R' B.ib = some B.cib :=
          held_of_agree_mrh B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
        have hm0 := (B.obs.R'_usedClosed.2 B.ib B.cib B.msB h1 B.hmsB 0 (.indc ind0) hmsB0).1
        rw [LoadedReads.memberAddr_indc] at hm0
        have hceq : T0.cm = memberProjection B.ib 0 (.indc ind0) := (B.obs.R'_agree _ _ _ hm0 hcm0).symm
        have hip := T0.hcm_info; rw [hceq] at hip
        have := congrArg (fun x => x.idx.toNat) (Ixon.ConstantInfo.iPrj.inj hip)
        simpa using this.symm
      have ⟨_, _, hind_at⟩ := iprj_canon_and_indKeyAt_of_prov_mr htwf hpin hR_agree hR_bas hprov
        hfind0_is hkey_addr hcm0 T0.hcm_info (hblk0.symm ▸ B.hcib₀) B.hmsB (hidx0.symm ▸ hmsB0)
      simpa [hblk0, hidx0] using hind_at
    have hIndM : IndKeyAt t (recordOf E₀) (Core.keyOf t T.e.paddr) T.e.pInfo.blk T.e.pInfo.idx T.indM := by
      have hfindM_is : (env.find? (Core.keyOf t T.e.paddr)).isSome = true := by rw [T.hfindM]; rfl
      have hkey_addr : Binding.FamilyFlat.keyAddr t (Core.keyOf t T.e.paddr) = some T.e.paddr := by
        rw [LoadedReads.keyOf_eq]; exact Binding.FamilyFlat.keyAddr_keyOf htwf _
      have ⟨_, _, hind_at⟩ := iprj_canon_and_indKeyAt_of_prov_mr htwf hpin hR_agree hR_bas hprov
        hfindM_is hkey_addr T.hcm₀ T.hcm_info (T.hblk_eq ▸ T.hcbM₀) T.hcbM_muts (T.hidx_eq ▸ T.hmsM_at)
      simpa [T.hblk_eq, T.hidx_eq] using hind_at
    -- Build `rules₀_rd` with `ctorParams := 0` matching `RuleReads` exactly, and prove `Reads` + `StoredAs`
    let rules₀_rd : List (RecRule .anon) := rules₀.map fun rl =>
      RecRule.mk rl.ctor rl.nfields 0 .inert rl.rhs false false false
    have hrules₀_len : rules₀.length = rc.rules.size := by simpa using hfa_read.length_eq.symm
    have hfa_ruleReads : List.Forall₂
        (RuleReads t (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam lpsR)
          (blockSelf t rb rs)) T.e.pInfo.blk T.e.pInfo.idx)
        rc.rules.toList.zipIdx rules₀_rd := by
      rw [forall₂_iff_getElem_mrh]
      refine ⟨by simp [rules₀_rd, hrules₀_len], fun j h1 h2 => ?_⟩
      have hj : j < rc.rules.size := by simpa using h1
      have hj_r : j < rules₀.length := hrules₀_len.symm ▸ hj
      have h1' := (forall₂_iff_getElem_mrh.mp hfa_read).2 j (by simpa using hj) hj_r
      have h2' := (forall₂_iff_getElem_mrh.mp hfa_ctors).2 j (by simp [ctors, hj]) hj_r
      have hzip : (rc.rules.toList.zipIdx)[j]'h1 = (rc.rules[j]'hj, j) := by simp [hj]
      have hct_j : ctors[j]'(by simp [ctors, hj]) = keyOf t (IxVM.V05.ctorAddr T.e.pInfo.blk T.e.pInfo.idx j) := by
        simp [ctors, hj]
      rw [hzip]
      refine ⟨(rules₀[j]'hj_r).rhs, h1'.2, ?_⟩
      simp only [rules₀_rd, List.getElem_map, h1'.1, h2', hct_j, Array.getElem_toList]
    have hfa_ruleStored : List.Forall₂ RuleStored r.rules rules₀_rd := by
      rw [forall₂_iff_getElem_mrh]
      refine ⟨by simp [rules₀_rd, hrlen, hrules₀_len], fun j h1 h2 => ?_⟩
      have hj : j < rc.rules.size := hrlen ▸ h1
      have hj_r : j < rules₀.length := hrules₀_len.symm ▸ hj
      have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
      obtain ⟨rl_r, hrl_r, hctor_r, hnf_r, _, hrhs_r, -⟩ := hrules_r j _ hru
      have hget_r : r.rules[j]'h1 = rl_r := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hrl_r)
      have h1' := (forall₂_iff_getElem_mrh.mp hfa_read).2 j (by simpa using hj) hj_r
      have h2' := (forall₂_iff_getElem_mrh.mp hfa_ctors).2 j (by simp [ctors, hj]) hj_r
      have hct_j : ctors[j]'(by simp [ctors, hj]) = keyOf t (IxVM.V05.ctorAddr T.e.pInfo.blk T.e.pInfo.idx j) := by
        simp [ctors, hj]
      set R := T.hrule_typed j _ hru
      obtain ⟨rhs₀, hrhs₀_rd, _, _, _, hrhs₀_ann⟩ :=
        loadedAt_to_recParam_canonAnn hperm
          (by simpa only [hlps_len, mutsRoot] using R.hld)
          (fun E_r hr => hlps_len.symm ▸ hrules_sc j _ hru E_r hr)
      have hrhs_eq : rhs₀ = (rules₀[j]'hj_r).rhs := Except.ok.inj (hrhs₀_rd.symm.trans h1'.2)
      rw [hget_r]
      simp only [RuleStored, rules₀_rd, List.getElem_map, hctor_r, hnf_r, hrhs_r, h1'.1, h2', hct_j,
        Array.getElem_toList]
      have hnmC : R.cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
        Core.WhnfAux.name_of_find R.hfindC
      refine ⟨?_, by rw [R.hnFj_eq, R.hru_nf], hrhs_eq ▸ hrhs₀_ann⟩
      rw [hnmC, LoadedReads.ctorAddr_eq_cprjAddr, LoadedReads.keyOf_eq]
    have hreads_k : Reads t E₀ (IxVM.V05.memberAddr rb k (.recr rc))
        (.recInfo ⟨keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), lpsR, ty₀⟩
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules₀_rd) := by
      refine ⟨memberProjection rb k (.recr rc), hfr.members k _ hrc,
        crb, rs, rc, ⟨hfr.record, hfr.muts, by simpa [hk_u64] using hrc,
          by simp [memberProjection, hk_u64], by simp [IxVM.V05.memberAddr, hk_u64], hfr.logic⟩,
        tyP, ty₀, Core.keyOf t (Core.iprjAddr B.ib 0), Core.keyOf t T.e.paddr,
        B.ib, T.e.pInfo.blk, 0, T.e.pInfo.idx, ind0, T.indM, lpsR, rules₀_rd,
        htyP, hfamKey, hInd0, hmajKey, hIndM, ?_, hty₀_rd, T.e.rules_len.trans T.hpInfo_nctors,
        hfa_ruleReads, rfl⟩
      rw [T.e.lvls_eq, hbnl_ind0]
      exact (recLps_eq_recLevelParams B.obs.off_le).symm
    have hstored_k : StoredAs (UniformBlockSpec.recInfo r)
        (.recInfo ⟨keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), lpsR, ty₀⟩
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules₀_rd) := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hfa_ruleStored⟩
      · show r.cv.name = keyOf t (IxVM.V05.memberAddr rb k (.recr rc))
        rw [hcv, LoadedReads.keyOf_eq]
      · show r.cv.levelParams = lpsR
        rw [hcv]
      · show Annotates r.cv.type ty₀
        rw [hcv]; exact hty₀_ann
      · rw [hmI, T.e.params_eq, T.e.motives_eq, T.e.minors_eq, T.e.indices_eq]
      · rw [hrP, T.e.params_eq, T.e.motives_eq, T.e.minors_eq]
    exact ⟨ty₀, rules₀, rules₀_rd, r, hr, hty₀_rd, hfa_read, hML, hreads_k, hstored_k⟩
  -- `hreads`
  have hreads : ∀ x, ConstAddrOf rb crb x →
      ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀ := by
    intro x hx
    obtain ⟨k, rc, hrc, rfl⟩ := constAddrOf_recBlock_cases hfr.muts hfr.recrs hx
    obtain ⟨ty₀, rules₀, rules₀_rd, r, hr, -, -, -, hreads_k, hstored_k⟩ := hrec_entry_canon k rc hrc
    have hmem_r : UniformBlockSpec.recInfo r ∈ new :=
      List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_of_getElem? hr))
    exact ⟨UniformBlockSpec.recInfo r, hmem_r, _, hstored_k.1.1, hreads_k, hstored_k⟩
  -- `hrecForm₀`
  have hrecForm₀ : ∀ (p : Ixon.RecursorProj) (rc : Ixon.Recursor), p.block = rb →
      rs[p.idx.toNat]? = some (.recr rc) →
      ∃ (ps : List LevelParam) (ty₀ : Core.KExpr)
        (rules₀ : List (RecRule .anon)) (cv' : ConstantVal .anon)
        (rules' : List (RecRule .anon)),
        ps.Perm (List.range ps.length) ∧
        (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
          (blockSelf t rb rs)).read rc.typ = .ok ty₀ ∧
        List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
          rl₀.nfields = ru.fields.toNat ∧
          (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
            (blockSelf t rb rs)).read ru.rhs = .ok rl₀.rhs) rc.rules.toList rules₀ ∧
        ModeledRecMemberLoaded crb rs p rc ps ty₀ rules₀ cv' rules' ∧
        env₂.find? (Core.keyOf t (Core.rprjAddr rb p.idx.toNat)) =
          some (.recInfo ⟨Core.keyOf t (Core.rprjAddr rb p.idx.toNat), ps, cv'.type⟩
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
            (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules') := by
    intro p rc hp_blk hrc
    rcases p with ⟨idx, blk⟩
    simp only at hp_blk; subst blk
    set k := idx.toNat
    have hidx_eq : idx = k.toUInt64 := (UInt64.ofNat_toNat (x := idx)).symm
    obtain ⟨ty₀, rules₀, _, r, hr, hty₀_rd, hfa_read, hML, -, -⟩ := hrec_entry_canon k rc hrc
    obtain ⟨r', hr', hcv', -, hrP', hmI', -, -⟩ := G.hrec_at k rc hrc
    have hr_eq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
    set T := B.entries k rc hrc
    refine ⟨lpsR, ty₀, rules₀, r.cv, r.rules, recLevelParams_perm B.obs.off_le,
      hty₀_rd, hfa_read, by rw [hidx_eq]; exact hML, ?_⟩
    have hf := hfind_rec k rc hrc r hr
    have hmI_eq : r.majorIdx = rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat := by
      rw [hmI', T.e.params_eq, T.e.motives_eq, T.e.minors_eq, T.e.indices_eq]
    have hrP_eq : r.numRecParams = rc.params.toNat + rc.motives.toNat + rc.minors.toNat := by
      rw [hrP', T.e.params_eq, T.e.motives_eq, T.e.minors_eq]
    have hnm : r.cv.name = Core.keyOf t (Core.rprjAddr rb k) := by rw [hcv']; rfl
    have hrec_eq : UniformBlockSpec.recInfo r =
        .recInfo ⟨Core.keyOf t (Core.rprjAddr rb k), lpsR, r.cv.type⟩
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) r.rules := by
      unfold UniformBlockSpec.recInfo; rw [hmI_eq, hrP_eq, hcv']; rfl
    rw [hrec_eq, hnm] at hf
    exact hf
  -- `hcompanions`: parametric over any decoded `E` holding `R_use`
  have hcompanions : ∀ {E : Ixon.Env} {lim' : Option Nat},
      Ingress.EnvDecoded E →
      (∀ y c, recordOf R_use y = some c → recordOf E y = some c) →
      ∀ cv mI rP rls, ConstantInfo.recInfo cv mI rP rls ∈ new →
        ModeledRecCompanionFacts ⟨E, env₂, t, lim'⟩ cv mI rP rls := by
    intro E lim' hdec hR_E cv mI rP rls hmem_c
    obtain ⟨k, rc, hrc, r, hr, hci_eq⟩ := hmem_new_idx (.recInfo cv mI rP rls) hmem_c
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci_eq
    obtain ⟨r', hr', hcv', -, hrP', hmI', hrlen', hrules'⟩ := G.hrec_at k rc hrc
    have heq : r' = r := Option.some.inj (hr'.symm.trans hr); subst r'
    set T := B.entries k rc hrc
    have hk_cls : k < G.w.g.cls.length := by
      rw [← G.hproof.recs_len, G.hrecs_len]; exact (Array.getElem?_eq_some_iff.mp hrc).1
    obtain ⟨r₂, _, _, xs, _, hr₂, -, -, -, -, -, -, -, -, -, -, hrl_len, hrl_ok⟩ :=
      G.hproof.recs_ok k hk_cls
    have hr2_eq : r₂ = r := Option.some.inj (hr₂.symm.trans hr); subst r₂
    obtain ⟨bs_m, hm_strip⟩ := stripPis_invPosOf lpsR (B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni) T.e.maj_strip
    have hstrip_r : r.cv.type.stripPis r.majorIdx =
        some (bs_m, .forallE (invPosOf lpsR T.e.maj_dom) (invPosOf lpsR T.e.maj_body)
          { T.e.maj_bm with pw := Ix.Kernel.Level.substPW (List.range lpsR.length) (lpsR.map .param) T.e.maj_bm.pw }) := by
      rw [hcv', hmI']
      simpa [invPosOf, Expr.instantiateLevelParams] using hm_strip
    have hpiDom : Core.piDomAt r.majorIdx r.cv.type = some (invPosOf lpsR T.e.maj_dom) :=
      piDomAt_of_stripPis hstrip_r
    have hpiDom_fn : (invPosOf lpsR T.e.maj_dom).getAppFn =
        .const (Core.keyOf t T.e.paddr) (T.e.maj_lvls.map (invPosLevel lpsR)) := by
      unfold invPosOf
      rw [Decl.getAppFn_instantiateLevelParams, T.e.maj_fn]
      simp [Expr.instantiateLevelParams, invPosLevel]
    have hcm_R : recordOf R_use T.e.paddr = some T.cm :=
      held_of_agree_mrh hR_agree (hR_env T.e.paddr (by rw [T.hfindM]; rfl)) T.hcm₀
    have hcm_E : Ix.Cert.recordAt E T.e.paddr = some T.cm :=
      recordAt_of_recordOf hdec (hR_E T.e.paddr T.cm hcm_R)
    have hp_eq_of_dom : ∀ (p : _root_.Address) (us : List Core.KLevel),
        (Core.piDomAt r.majorIdx r.cv.type).map (·.getAppFn) = some (.const (Core.keyOf t p) us) →
        p = T.e.paddr := by
      intro p us hdom
      rw [hpiDom, Option.map_some, hpiDom_fn, Option.some.injEq, Expr.const.injEq] at hdom
      exact Core.keyOf_inj htwf hdom.1.symm
    refine {
      major := fun p us _ hdom => by
        have hp := hp_eq_of_dom p us hdom
        exact ⟨T.cm, hp ▸ hcm_E⟩
      rules := ⟨?_, fun p cm ip us hdom hcm hip j rl hrl => ?_⟩
      plain := fun rl cvj nP nF hrl hpl hfC => ?_
      headOrNotK := Or.inl fun rl cvj nP nF T_k us hrl hfC hdom => ?_
    }
    · -- `(r.rules.map (·.ctor)).Nodup`
      rw [List.nodup_iff_injective_getElem]
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hct_eq
      simp only [List.length_map] at hj₁ hj₂
      simp only [List.getElem_map] at hct_eq
      have h1_ru : j₁ < rc.rules.size := hrlen' ▸ hj₁
      have h2_ru : j₂ < rc.rules.size := hrlen' ▸ hj₂
      have hru1 : rc.rules[j₁]? = some (rc.rules[j₁]'h1_ru) := Array.getElem?_eq_getElem h1_ru
      have hru2 : rc.rules[j₂]? = some (rc.rules[j₂]'h2_ru) := Array.getElem?_eq_getElem h2_ru
      obtain ⟨rl₁, hrl₁, hct₁, -⟩ := hrules' j₁ _ hru1
      obtain ⟨rl₂, hrl₂, hct₂, -⟩ := hrules' j₂ _ hru2
      have he1 : r.rules[j₁]'hj₁ = rl₁ := Option.some.inj ((List.getElem?_eq_getElem hj₁).symm.trans hrl₁)
      have he2 : r.rules[j₂]'hj₂ = rl₂ := Option.some.inj ((List.getElem?_eq_getElem hj₂).symm.trans hrl₂)
      have hnm1 : (T.hrule_typed j₁ _ hru1).cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j₁) :=
        Core.WhnfAux.name_of_find (T.hrule_typed j₁ _ hru1).hfindC
      have hnm2 : (T.hrule_typed j₂ _ hru2).cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j₂) :=
        Core.WhnfAux.name_of_find (T.hrule_typed j₂ _ hru2).hfindC
      rw [he1, he2, hct₁, hct₂, hnm1, hnm2] at hct_eq
      have ha_eq := Core.keyOf_inj htwf hct_eq
      have hcb_R' : recordOf B.obs.R' T.e.pInfo.blk = some T.cbM :=
        held_of_agree_mrh B.obs.R'_agree T.e.pblk_held T.hcbM₀
      have hsz_u64 : T.indM.ctors.size < UInt64.size := by
        have := T.e.selfOff_le; have := B.obs.tot_lt
        rw [← T.hpInfo_nctors]; change _ < 2 ^ 64; omega
      have hj1_ct : j₁ < T.indM.ctors.size := by rw [← T.hpInfo_nctors, ← T.e.rules_len]; exact h1_ru
      have hj2_ct : j₂ < T.indM.ctors.size := by rw [← T.hpInfo_nctors, ← T.e.rules_len]; exact h2_ru
      have hj_eq := cprjAddr_inj_of_usedClosed B.obs.R'_usedClosed hcb_R' T.hcbM_muts T.hmsM_at
        hsz_u64 hj1_ct hj2_ct ha_eq
      exact Fin.ext hj_eq
    · -- `rl.ctor = keyOf t (cprjAddr ip.block ip.idx.toNat j)`
      have hp := hp_eq_of_dom p us hdom
      subst hp
      have hcm_eq : cm = T.cm := Option.some.inj (hcm.symm.trans hcm_E)
      have hip_eq : ip = T.ip := Ixon.ConstantInfo.iPrj.inj ((hcm_eq ▸ hip).symm.trans T.hcm_info)
      have hj_r : j < r.rules.length := (List.getElem?_eq_some_iff.mp hrl).1
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', hct', -⟩ := hrules' j _ hru
      have hrl_eq : rl = rl' := Option.some.inj (hrl.symm.trans hrl')
      have hnmC : (T.hrule_typed j _ hru).cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
        Core.WhnfAux.name_of_find (T.hrule_typed j _ hru).hfindC
      rw [hrl_eq, hct', hnmC, hip_eq, T.hblk_eq, T.hidx_eq]
    · -- `plain`
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', -, -, hcP', -⟩ := hrules' j _ hru
      obtain ⟨_, rl₂, _, _, hrl₂, -, -, -, -, -, -, hrc_ok, -⟩ := hrl_ok j (hrl_len ▸ hj_r)
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      have hrl₂_eq : rl₂ = rl' := Option.some.inj (hrl₂.symm.trans hrl')
      rw [hrl_eq] at hpl hfC
      rw [hrl₂_eq] at hrc_ok
      obtain ⟨cvj', hfC_old, hpl_ok, -⟩ := hrc_ok
      have hfC_eq := Option.some.inj (hfC.symm.trans (hext.find hfC_old))
      injection hfC_eq with h1 h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨T_k, hfn_T, htake⟩ := recRulePlain_inv (hpl_ok hpl) hstrip_r
      refine ⟨invPosOf lpsR T.e.maj_dom, T_k, hpiDom, hfn_T, htake, ?_⟩
      rw [hcP', (T.hrule_typed j _ hru).hnPc_eq, hmI', hrP',
        show B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni - (B.obs.np + rs.size + B.obs.tot) = T.e.pInfo.ni by omega]
      unfold invPosOf
      rw [Decl.getAppArgs_instantiateLevelParams, ← List.map_drop, T.e.maj_args_eq, T.e.maj_args_drop, List.map_map]
      rfl
    · -- `headOrNotK` (`Or.inl`)
      obtain ⟨j, hj_r, rfl⟩ := List.mem_iff_getElem.mp hrl
      have hj_ru : j < rc.rules.size := hrlen' ▸ hj_r
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨rl', hrl', hctor', -, -, -, -, -, hpiRes⟩ := hrules' j _ hru
      have hrl_eq : r.rules[j]'hj_r = rl' := Option.some.inj ((List.getElem?_eq_getElem hj_r).symm.trans hrl')
      rw [hrl_eq] at hfC
      set R := T.hrule_typed j _ hru
      have hnmC : R.cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
        Core.WhnfAux.name_of_find R.hfindC
      have hfC_old : env.find? rl'.ctor = some (.ctorInfo R.cvC R.nPc R.nFj) := by
        rw [hctor', hnmC]; exact R.hfindC
      have hcvj_eq : cvj = R.cvC :=
        (ConstantInfo.ctorInfo.inj (Option.some.inj (hfC.symm.trans (hext.find hfC_old)))).1
      subst cvj
      rw [hpiDom, Option.map_some, hpiDom_fn, Option.some.injEq, Expr.const.injEq] at hdom
      obtain ⟨rfl, -⟩ := hdom
      exact hpiRes
  exact ⟨{
    spec := G.spec
    w := G.w
    new := new
    new_eq := rfl
    env_eq := henv_eq
    hproof := G.hproof
    hext := hext
    hnd := hnd_new
    hfr := hfr_new
    hstore := hstore
    hrecShape := hrecShape
    hlv := hlv
    hnewRec := hnewRec
    hnotOp := hnotOp
    hreads := hreads
    hnames := hnames
    hfound := hfound
    hrecForm₀ := hrecForm₀
    hcompanions := hcompanions
  }⟩

/-- Lift `ModeledRecsPrepared` to `ModeledRecsLoadCtx` at any target store `E` holding `E₀`'s
blobs and the recursor block's record and member projections. -/
theorem ModeledRecsPrepared.loadCtx {t : Ix.Kernel.RoleTable} {E₀ R_use E : Ixon.Env}
    {lim : Option Nat} {env : Env .anon}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (P : ModeledRecsPrepared t E₀ R_use env rb crb rs)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hdec : Ingress.EnvDecoded E)
    (hE₀_E_blob : ∀ y b, E₀.blobs.get? y = some b → E.blobs.get? y = some b)
    (hrec : recordOf E rb = some crb) (hmuts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc)
    (hrmems : ∀ i m, rs[i]? = some m →
      recordOf E (IxVM.V05.memberAddr rb i m) = some (memberProjection rb i m))
    (hused₀ : Decl.UsedRefsStored t env crb) :
    ModeledRecsLoadCtx ⟨E, env, t, lim⟩ P.new rb crb rs where
  wf := htwf
  check := ht
  decoded := hdec
  rmuts := hmuts
  recrs := hrecrs
  rmembers := hrmems
  rrecord := hrec
  newRec := P.hnewRec
  found := P.hfound
  usedRecs := fun i hi x hx => let ⟨ci, hci⟩ := hused₀ i hi x hx; ⟨ci, P.hext.find hci⟩
  recForm := fun p rc hp hrc => by
    obtain ⟨ps, ty₀, rules₀, cv', rules', hperm, hty, hrules, hML, hfind⟩ := P.hrecForm₀ p rc hp hrc
    refine ⟨ps, ty₀, rules₀, cv', rules', hperm,
      ReaderReads.exprReader_mono hE₀_E_blob hty,
      lforall₂_mono_ms (fun _ _ h => ⟨h.1, ReaderReads.exprReader_mono hE₀_E_blob h.2⟩) hrules,
      hML, hfind⟩

end IxVM.Refinement.Typing
