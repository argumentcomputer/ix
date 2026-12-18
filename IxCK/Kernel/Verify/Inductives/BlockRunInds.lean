module

public import IxCK.Kernel.Verify.Inductives.BlockRunKit

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

@[expose] public section

/-!
# Inverting the uniform installer's stages (`BlockRunInds`)

Generic (over any error-or-value monad observed by `X : ExcObs md m` and any
soundness bundle `hO : OpsPackW X ops J W P`) inversions of the stages of
`checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`) into the base-layer
stage records of `IxCK/Kernel/Semantics/Inductives/DeclUniformJ.lean`:
* `checkBlockInds_inv`, `checkBlockCtors_inv`, `checkBlockIdxSorts_inv`,
  `checkBlockTables_inv`, `blockNestCtx_inv`, `nestUniform_inv`;
* `P`-preservation of every push (`pred_consBlockInds`, `pred_consBlockCtors`,
  `pred_consBlockRecsT`);
* plumbing (`checkBlock_inv`, `checkBlockPass_inv`, `checkBlockTail_inv`).
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

/-! ## List helpers -/

theorem zip_getElem?_of {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β} {i : Nat} {a : α} {b : β},
      l₁[i]? = some a → l₂[i]? = some b → (l₁.zip l₂)[i]? = some (a, b)
  | [], _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h2 => by simp at h2
  | x :: xs, y :: ys, 0, a, b, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2; rfl
  | x :: xs, y :: ys, i + 1, a, b, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simpa using zip_getElem?_of h1 h2

theorem length_zip_of_eq {α β : Type} {l₁ : List α} {l₂ : List β}
    (h : l₂.length = l₁.length) : (l₁.zip l₂).length = l₁.length := by
  simp [h]

/-! ## `P`-preservation of the block's pushes -/

section Pred

variable {P : Env md → Prop}

theorem pred_consBlockInds (hB : BlockEnvPred md P) (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (env : Env md),
      P env → (∀ cv ∈ cvTas, cv.type.hasFvar = false) →
      P (consBlockInds p₁ isRec cvTas i env)
  | [], _, _, hp, _ => hp
  | cv :: rest, i, _, hp, hfv =>
    pred_consBlockInds hB p₁ isRec rest (i + 1) _
      (hB.ind hp (hfv cv List.mem_cons_self))
      (fun c hc => hfv c (List.mem_cons_of_mem _ hc))

theorem pred_consSumCtors (hB : BlockEnvPred md P) (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (env : Env md),
      P env → (∀ c ∈ cs, c.1.type.hasFvar = false) →
      P (consSumCtors nP cs env)
  | [], _, hp, _ => hp
  | c :: rest, _, hp, hfv =>
    pred_consSumCtors hB nP rest _ (hB.ctor hp (hfv c List.mem_cons_self))
      (fun x hx => hfv x (List.mem_cons_of_mem _ hx))

theorem pred_consBlockCtors (hB : BlockEnvPred md P) (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (env : Env md),
      P env → (∀ cs ∈ css, ∀ c ∈ cs, c.1.type.hasFvar = false) →
      P (consBlockCtors nP css env)
  | [], _, hp, _ => hp
  | cs :: rest, env, hp, hfv =>
    pred_consBlockCtors hB nP rest _
      (pred_consSumCtors hB nP cs env hp (fun c hc => hfv cs List.mem_cons_self c hc))
      (fun xs hxs c hc => hfv xs (List.mem_cons_of_mem _ hxs) c hc)

/-- `nestedRuleSyn`'s pins pass its `!p.hasFvar` guard. -/
theorem nestedRuleSyn_pins_closed {resolves : Expr md → Bool} {lps : List LevelParam}
    {tyA : Expr md} {mI rP cnP : Nat} {lvls : List Level} {pins : List (Expr md)}
    (h : nestedRuleSyn resolves lps tyA mI rP cnP = some (lvls, pins)) :
    ∀ q ∈ pins, q.hasFvar = false := by
  unfold nestedRuleSyn at h
  split at h
  · split at h
    · split at h
      · dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          intro q hq
          have hq' := List.all_eq_true.mp hc.2.2.2.1 q hq
          simp only [Bool.and_eq_true] at hq'
          exact bang_eq_true_eq_false hq'.1.1.1
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- `sumRules`' rules carry the given right-hand sides and fire plainly or inertly. -/
theorem sumRules_closed {find? : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      (∀ r ∈ rhss, r.hasFvar = false) →
      ∀ rl ∈ sumRules find? recName nP mI rP recTy cs rhss,
        rl.rhs.hasFvar = false ∧ (rl.fire = .plain ∨ rl.fire = .inert)
  | [], _, _ => fun rl hrl => by simp [sumRules] at hrl
  | _ :: _, [], _ => fun rl hrl => by simp [sumRules] at hrl
  | c :: cs, rhs :: rhss, hr => by
    intro rl hrl
    simp only [sumRules, List.mem_cons] at hrl
    rcases hrl with rfl | hrl
    · refine ⟨hr rhs List.mem_cons_self, ?_⟩
      by_cases hp : Expr.recRulePlain recTy mI rP nP c.1.levelParams = true
      · simp [recRuleBits, hp]
      · simp [recRuleBits, hp]
    · exact sumRules_closed cs rhss (fun r hr' => hr r (List.mem_cons_of_mem _ hr')) rl hrl

theorem pred_consBlockRecsT (hB : BlockEnvPred md P)
    (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (k : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      P env →
      (∀ e ∈ out, e.1.type.hasFvar = false ∧ ∀ r ∈ e.2.2, r.hasFvar = false) →
      P (consBlockRecsT find? resolves p k out env)
  | _, [], _, hp, _ => hp
  | k, (cv, M, rhss) :: rest, env, hp, hcl => by
    obtain ⟨ht, hr⟩ := hcl (cv, M, rhss) List.mem_cons_self
    refine pred_consBlockRecsT hB find? resolves p (k + 1) rest _ (hB.rec_ hp ht ?_)
      (fun e he => hcl e (List.mem_cons_of_mem _ he))
    intro rl hrl
    unfold tgtStoredRules at hrl
    cases hM : M.member with
    | some _ =>
      simp only [hM] at hrl
      obtain ⟨h1, h2⟩ := sumRules_closed _ _ hr rl hrl
      refine ⟨h1, fun lvls pins hf => ?_⟩
      rcases h2 with h2 | h2 <;> simp [h2] at hf
    | none =>
      simp only [hM, List.mem_map] at hrl
      obtain ⟨rl0, hrl0, rfl⟩ := hrl
      refine ⟨(sumRules_closed _ _ hr rl0 hrl0).1, fun lvls pins hf => ?_⟩
      simp only [auxRuleFireR] at hf
      split at hf
      · rename_i hsyn
        obtain ⟨-, rfl⟩ := RecRuleFire.nested.inj hf
        exact nestedRuleSyn_pins_closed hsyn
      · exact nomatch hf

end Pred

/-! ## Stage inversions -/

section Inv

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-! ### Stage 1: the formers -/

theorem checkSumTele_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {cv cvTa₀ cvTa : ConstantVal md} {n : Nat} {s : Level}
    (hc0 : ConstantValCheckJ J env cv cvTa₀) (hf0 : cvTa₀.type.hasFvar = false)
    (h : checkSumTele ops env cv n cvTa₀ = X.ok (cvTa, s)) :
    (∃ rawTy, ConstantValCheckJ J env ⟨cv.name, cv.levelParams, rawTy⟩ cvTa) ∧
      cvTa.type.hasFvar = false := by
  unfold checkSumTele at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
    exact ⟨⟨cv.type, hc0⟩, hf0⟩
  · obtain ⟨⟨bs, s'⟩, _, h⟩ := X.bind_ok h
    obtain ⟨cvTa', hccv, h⟩ := X.bind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
    obtain ⟨hc, hfv⟩ := checkConstantVal_inv hO hP hccv
    exact ⟨⟨closeTelescope bs 0 (.sort s'), hc⟩, hfv⟩

theorem checkBlockTele_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {nP : Nat} {ms : MemberShape md} {cvTa : ConstantVal md} {s : Level}
    (h : checkBlockTele ops env nP ms = X.ok (cvTa, s)) :
    (∃ rawTy bs,
      ConstantValCheckJ J env ⟨ms.cvT.name, ms.cvT.levelParams, rawTy⟩ cvTa ∧
      cvTa.type.stripPis (nP + ms.nIdx) = some (bs, .sort s)) ∧
    cvTa.type.hasFvar = false := by
  unfold checkBlockTele at h
  obtain ⟨cvTa₀, hc0, h⟩ := X.bind_ok h
  obtain ⟨⟨cvTa', s'⟩, htele, h⟩ := X.bind_ok h
  obtain ⟨⟨bs, tbody⟩, hst, h⟩ := X.bind_ok h
  have hst' := X.unwrapOr_ok hst
  by_cases heq : (tbody == Expr.sort s') = true
  case neg => simp only [heq, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [heq, ↓reduceIte] at h
  obtain rfl : tbody = Expr.sort s' := beq_iff_eq.mp heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
  obtain ⟨hc0', hf0⟩ := checkConstantVal_inv hO hP hc0
  obtain ⟨⟨rawTy, hccv⟩, hfv⟩ := checkSumTele_inv hO hP hc0' hf0 htele
  exact ⟨⟨rawTy, bs, hccv, hst'⟩, hfv⟩

theorem checkBlockTeles_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {res : List (ConstantVal md × Level)},
      checkBlockTeles ops env nP mss = X.ok res →
      res.length = mss.length ∧
      (∀ r ∈ res, r.1.type.hasFvar = false) ∧
      ∀ (i : Nat) (ms : MemberShape md) (cv : ConstantVal md) (s : Level), mss[i]? = some ms → res[i]? = some (cv, s) →
        ∃ rawTy bs,
          ConstantValCheckJ J env ⟨ms.cvT.name, ms.cvT.levelParams, rawTy⟩ cv ∧
          cv.type.stripPis (nP + ms.nIdx) = some (bs, .sort s)
  | [], res, h => by
    unfold checkBlockTeles at h
    obtain rfl := (X.pure_ok h).symm
    exact ⟨rfl, (fun _ hm => nomatch hm), (fun _ _ _ _ hm => nomatch hm)⟩
  | ms :: mss, res, h => by
    unfold checkBlockTeles at h
    obtain ⟨⟨cv0, s0⟩, hr, h⟩ := X.bind_ok h
    obtain ⟨rs, hrs, h⟩ := X.bind_ok h
    obtain rfl := (X.pure_ok h).symm
    obtain ⟨hlen, hfvs, hall⟩ := checkBlockTeles_inv hO hP hrs
    obtain ⟨h0, hf0⟩ := checkBlockTele_inv hO hP hr
    refine ⟨by simp [hlen], fun r hrm => ?_, fun i ms' cv s hm hres => ?_⟩
    · rcases List.mem_cons.mp hrm with rfl | hrm'
      · exact hf0
      · exact hfvs r hrm'
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm hres
        obtain ⟨rfl, rfl⟩ := hres
        subst hm
        exact h0
      | succ i => exact hall i ms' cv s hm hres

theorem checkBlockAgree_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {nP : Nat} {cvTa0 : ConstantVal md} {s0 : Level} :
    ∀ {cvs : List (ConstantVal md × Level)},
      checkBlockAgree ops env nP cvTa0 s0 cvs = X.ok () →
      ∀ (i : Nat) (cv : ConstantVal md) (s : Level), cvs[i]? = some (cv, s) →
        (∃ tq0 tq,
          openPisAtFvars nP cvTa0.type 0 = some tq0 ∧
          openPisAtFvars nP cv.type 0 = some tq ∧
          tq.1.length = tq0.1.length ∧
          StructDomsJ J env 0 tq.1 (tq0.1.map Expr.fvarTypeD) nP) ∧
        ∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ s0
  | [], _ => fun _ _ _ h => nomatch h
  | (cv, s) :: rest, h => by
    unfold checkBlockAgree at h
    obtain ⟨tq0, htq0, h⟩ := X.bind_ok h
    have htq0' := X.unwrapOr_ok htq0
    obtain ⟨tq, htq, h⟩ := X.bind_ok h
    have htq' := X.unwrapOr_ok htq
    by_cases hlen : (tq.1.length == tq0.1.length) = true
    case neg => simp only [hlen, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [hlen, ↓reduceIte] at h
    obtain ⟨⟨⟩, hdoms, h⟩ := X.bind_ok h
    obtain ⟨ok, heq, h⟩ := X.bind_ok h
    have heq' := X.liftFueled_ok heq
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    | true =>
      simp only [↓reduceIte] at h
      have hrest := checkBlockAgree_inv hO hP h
      intro i cv' s' hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨⟨tq0, tq, htq0', htq', beq_iff_eq.mp hlen, checkBlockDomsAt_inv hO hP hdoms⟩,
          Level.isEquiv_sound heq'⟩
      | succ i => exact hrest i cv' s' hi

/-- **Stage 1 (`checkBlockInds`)**: the formers' run gives `BlockIndsRunJ`, keeps `P`,
and stores closed former types. -/
theorem checkBlockInds_inv (hO : OpsPackW X ops J W P) {env env₁ : Env md} (hP : P env)
    {p₀ : BlockParts md} {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : checkBlockInds ops env p₀ isRec = X.ok (env₁, cvTas, p₁)) :
    (∃ sorts, BlockIndsRunJ J env p₀ isRec env₁ cvTas sorts p₁) ∧ P env₁ ∧
      ∀ cv ∈ cvTas, cv.type.hasFvar = false := by
  unfold checkBlockInds at h
  cases hm : p₀.members with
  | nil =>
    rw [hm] at h
    exact absurd h (X.throw_ne _ _)
  | cons ms0 rest =>
    rw [hm] at h
    obtain ⟨⟨cvTa0, s0⟩, h0, h⟩ := X.bind_ok h
    obtain ⟨cvs, hcvs, h⟩ := X.bind_ok h
    obtain ⟨⟨⟩, hag, h⟩ := X.bind_ok h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨⟨raw0, bs0, hccv0, hst0⟩, hfv0⟩ := checkBlockTele_inv hO hP h0
    obtain ⟨hlen, hfvs, hall⟩ := checkBlockTeles_inv hO hP hcvs
    have hagree := checkBlockAgree_inv hO hP hag
    have hclosed : ∀ cv ∈ cvTa0 :: cvs.map (·.1), cv.type.hasFvar = false := by
      intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv'
      · exact hfv0
      · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hcv'
        exact hfvs pair hp
    refine ⟨⟨s0 :: cvs.map Prod.snd, ?_⟩, pred_consBlockInds hO.pred _ isRec _ 0 env hP hclosed,
      hclosed⟩
    refine {
      k_pos := by simp [hm]
      len_eq := by simp [hm, hlen]
      sorts_len := by simp [hm, hlen]
      head_sort := rfl
      members_ok := fun i ms cvTa s hmi hcvi hsi => ?_
      agree_doms := fun i cvTa0' cvTa h0' hi hpos => ?_
      env_eq := rfl }
    · rw [hm] at hmi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmi hcvi hsi
        subst hmi; subst hcvi; subst hsi
        exact ⟨raw0, bs0, hccv0, hst0, fun _ => rfl⟩
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hmi hcvi hsi
        cases hcv : cvs[i]? with
        | none => simp [hcv] at hcvi
        | some pair =>
          simp only [hcv, Option.map_some, Option.some.injEq] at hcvi hsi
          subst hcvi; subst hsi
          obtain ⟨rawTy, bs, hccv, hst⟩ := hall i ms pair.1 pair.2 hmi hcv
          exact ⟨rawTy, bs, hccv, hst, (hagree i pair.1 pair.2 hcv).2⟩
    · cases i with
      | zero => exact absurd hpos (Nat.lt_irrefl _)
      | succ i =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0'
        subst h0'
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hi
        cases hcv : cvs[i]? with
        | none => simp [hcv] at hi
        | some pair =>
          simp only [hcv, Option.map_some, Option.some.injEq] at hi
          subst hi
          exact (hagree i pair.1 pair.2 hcv).1

/-! ### Stage 1b: the constructors -/

theorem checkBlockCtor_inv (hO : OpsPackW X ops J W P) {env₀ env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} {ms : MemberShape md} {cvTa cvC cvCa : ConstantVal md} {nF : Nat}
    {sorts : List Level} {sub : Bool}
    (h : checkBlockCtor ops env₀ env₁ p ms cvTa cvC nF = X.ok (cvCa, sorts, sub)) :
    BlockCtorRunJ J env₀ env₁ p ms cvTa cvC nF cvCa sorts sub ∧ cvCa.type.hasFvar = false := by
  unfold checkBlockCtor at h
  obtain ⟨cvCa', hccv, h⟩ := X.bind_ok h
  obtain ⟨⟨cbs, cbody⟩, hst, h⟩ := X.bind_ok h
  have hst' := X.unwrapOr_ok hst
  by_cases hres : structCtorResidOk ms.cvT.name p.lps p.nP nF ms.nIdx cbody = true
  case neg => simp only [hres, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hres, ↓reduceIte] at h
  obtain ⟨cq, hcq, h⟩ := X.bind_ok h
  have hcq' := X.unwrapOr_ok hcq
  obtain ⟨tq, htq, h⟩ := X.bind_ok h
  have htq' := X.unwrapOr_ok htq
  obtain ⟨⟨⟩, hdoms, h⟩ := X.bind_ok h
  obtain ⟨xq, hxq, h⟩ := X.bind_ok h
  have hxq' := X.unwrapOr_ok hxq
  by_cases hhead : (xq.2.getAppFn == Expr.const ms.cvT.name (p.lps.map .param) &&
      xq.2.getAppArgs.take p.nP == cq.1 && xq.2.getAppArgs.length == p.nP + ms.nIdx) = true
  case neg => simp only [hhead, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hhead, ↓reduceIte] at h
  by_cases hfd : (xq.1.all fun x => x.fvarTypeD.constsResolve env₁) = true
  case neg => simp only [hfd, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hfd, ↓reduceIte] at h
  by_cases hidx : ((xq.2.getAppArgs.drop p.nP).all
      (fun e => e.constsResolve env₀ && e.memberFree p.memberNames)) = true
  case neg => simp only [hidx, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hidx, ↓reduceIte] at h
  obtain ⟨⟨sorts', sub'⟩, hfs, h⟩ := X.bind_ok h
  have h' := X.pure_ok h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  simp only [Bool.and_eq_true, beq_iff_eq] at hhead
  obtain ⟨⟨hfn, htk⟩, hlen⟩ := hhead
  obtain ⟨hc, hfv⟩ := checkConstantVal_inv hO hP₁ hccv
  exact ⟨⟨hc, ⟨cbs, cbody, hst', hres⟩, cq, tq, xq, hcq', htq',
    checkStructDomsAt_inv hO hP₁ hdoms, hxq', hfn, htk, hlen, List.all_eq_true.mp hfd,
    fun e he => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hidx e he),
    checkBlockFieldSorts_inv hO hP₁ hfs⟩, hfv⟩

theorem checkBlockMemberCtors_inv (hO : OpsPackW X ops J W P) {env₀ env₁ : Env md}
    (hP₁ : P env₁) {p : BlockShape md} {ms : MemberShape md} {cvTa : ConstantVal md} :
    ∀ {cs : List (ConstantVal md × Nat)} {csA : List (ConstantVal md × Nat)}
      {ss : List (List Level)} {sub : Bool},
      checkBlockMemberCtors ops env₀ env₁ p ms cvTa cs = X.ok (csA, ss, sub) →
      csA.length = cs.length ∧ ss.length = cs.length ∧
      (∀ cA ∈ csA, cA.1.type.hasFvar = false) ∧
      ∀ (ci : Nat) (c cA : ConstantVal md × Nat) (sorts : List Level), cs[ci]? = some c → csA[ci]? = some cA → ss[ci]? = some sorts →
        cA.2 = c.2 ∧ ∃ subC, (sub = true → subC = true) ∧
          BlockCtorRunJ J env₀ env₁ p ms cvTa c.1 c.2 cA.1 sorts subC
  | [], csA, ss, sub, h => by
    unfold checkBlockMemberCtors at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, (fun _ hm => nomatch hm), (fun _ _ _ _ hc => nomatch hc)⟩
  | c :: cs, csA, ss, sub, h => by
    unfold checkBlockMemberCtors at h
    obtain ⟨⟨cvCa, sorts, subC⟩, hc1, h⟩ := X.bind_ok h
    obtain ⟨⟨rest, srest, subRest⟩, hrest, h⟩ := X.bind_ok h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨hcr, hfv⟩ := checkBlockCtor_inv hO hP₁ hc1
    obtain ⟨hl1, hl2, hfvRest, hall⟩ := checkBlockMemberCtors_inv hO hP₁ hrest
    refine ⟨by simp [hl1], by simp [hl2], fun x hx => ?_, fun ci c' cA' s' h1 h2 h3 => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hfv
      · exact hfvRest x hx'
    · cases ci with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
        subst h1; subst h2; subst h3
        exact ⟨rfl, subC, fun hs => (Bool.and_eq_true _ _ |>.mp hs).1, hcr⟩
      | succ ci =>
        simp only [List.getElem?_cons_succ] at h1 h2 h3
        obtain ⟨hnf, sub', hsub', hcr'⟩ := hall ci c' cA' s' h1 h2 h3
        exact ⟨hnf, sub', fun hs => hsub' (Bool.and_eq_true _ _ |>.mp hs).2, hcr'⟩

theorem checkBlockCtorsL_inv (hO : OpsPackW X ops J W P) {env₀ env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} :
    ∀ {pairs : List (MemberShape md × ConstantVal md)}
      {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))} {allSub : Bool},
      checkBlockCtors ops env₀ env₁ p pairs = X.ok (ctorsAs, sortsss, allSub) →
      ctorsAs.length = pairs.length ∧ sortsss.length = pairs.length ∧
      (∀ csA ∈ ctorsAs, ∀ cA ∈ csA, cA.1.type.hasFvar = false) ∧
      ∀ (mi : Nat) (ms : MemberShape md) (cvTa : ConstantVal md)
        (csA : List (ConstantVal md × Nat)) (ss : List (List Level)),
        pairs[mi]? = some (ms, cvTa) → ctorsAs[mi]? = some csA → sortsss[mi]? = some ss →
        csA.length = ms.ctors.length ∧ ss.length = ms.ctors.length ∧
        ∀ (ci : Nat) (c cA : ConstantVal md × Nat) (sorts : List Level),
          ms.ctors[ci]? = some c → csA[ci]? = some cA → ss[ci]? = some sorts →
          cA.2 = c.2 ∧ ∃ subC, (allSub = true → subC = true) ∧
            BlockCtorRunJ J env₀ env₁ p ms cvTa c.1 c.2 cA.1 sorts subC
  | [], ctorsAs, sortsss, allSub, h => by
    unfold checkBlockCtors at h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, (fun _ hm => nomatch hm), (fun _ _ _ _ _ hp => nomatch hp)⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, allSub, h => by
    unfold checkBlockCtors at h
    obtain ⟨⟨csA, ss, sub⟩, hm1, h⟩ := X.bind_ok h
    obtain ⟨⟨restC, restS, restSub⟩, hrest, h⟩ := X.bind_ok h
    have h' := X.pure_ok h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨hl1, hl2, hfv1, hall1⟩ := checkBlockMemberCtors_inv hO hP₁ hm1
    obtain ⟨hr1, hr2, hfvR, hallR⟩ := checkBlockCtorsL_inv hO hP₁ hrest
    refine ⟨by simp [hr1], by simp [hr2], fun cs hcs c hc => ?_,
      fun mi ms' cvTa' csA' ss' h1 h2 h3 => ?_⟩
    · rcases List.mem_cons.mp hcs with rfl | hcs'
      · exact hfv1 c hc
      · exact hfvR cs hcs' c hc
    · cases mi with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2 h3
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro h1 (And.intro h2 h3)
        refine ⟨hl1, hl2, fun ci c cA s hc1 hc2 hc3 => ?_⟩
        obtain ⟨hnf, subC, hsubC, hcr⟩ := hall1 ci c cA s hc1 hc2 hc3
        exact ⟨hnf, subC, fun hs => hsubC (Bool.and_eq_true _ _ |>.mp hs).1, hcr⟩
      | succ mi =>
        simp only [List.getElem?_cons_succ] at h1 h2 h3
        obtain ⟨h1', h2', h3'⟩ := hallR mi ms' cvTa' csA' ss' h1 h2 h3
        refine ⟨h1', h2', fun ci c cA s hc1 hc2 hc3 => ?_⟩
        obtain ⟨hnf, subC, hsubC, hcr⟩ := h3' ci c cA s hc1 hc2 hc3
        exact ⟨hnf, subC, fun hs => hsubC (Bool.and_eq_true _ _ |>.mp hs).2, hcr⟩

/-- **Stage 1b (`checkBlockCtors`)** at the zipped members: `BlockCtorsRunJ` and closed
stored constructor types. -/
theorem checkBlockCtors_inv (hO : OpsPackW X ops J W P) {env₀ env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} {cvTas : List (ConstantVal md)} (hlen : cvTas.length = p.members.length)
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    {allSub : Bool}
    (h : checkBlockCtors ops env₀ env₁ p (p.members.zip cvTas) = X.ok (ctorsAs, sortsss, allSub)) :
    BlockCtorsRunJ J env₀ env₁ p cvTas ctorsAs sortsss allSub ∧
      ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false := by
  obtain ⟨h1, h2, hfv, hall⟩ := checkBlockCtorsL_inv hO hP₁ h
  have hz := length_zip_of_eq (l₁ := p.members) hlen
  exact ⟨⟨h1.trans hz, h2.trans hz, fun mi ms cvTa csA ss hm ht hc hs =>
    hall mi ms cvTa csA ss (zip_getElem?_of hm ht) hc hs⟩, hfv⟩

/-! ### Stage 1c: the walk's context and Gate G2 -/

theorem blockNestCtx_inv {p : BlockShape md} {cvTas : List (ConstantVal md)}
    {find? : Key md → Option (ConstantInfo md)} {ctx : NestCtx md} {holes : List (Expr md)}
    (h : blockNestCtx p cvTas find? = X.ok (ctx, holes)) :
    ∃ cvTa0 rest, cvTas[0]? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (ctx.params, rest) ∧
      ctx = p.nestCtx ctx.params find? ∧ nestHoles ctx = some holes := by
  unfold blockNestCtx at h
  obtain ⟨cvTa0, h0, h⟩ := X.bind_ok h
  have h0' := X.unwrapOr_ok h0
  obtain ⟨⟨params, rest⟩, hq, h⟩ := X.bind_ok h
  have hq' := X.unwrapOr_ok hq
  obtain ⟨hs, hhs, h⟩ := X.bind_ok h
  have hhs' := X.unwrapOr_ok hhs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
  have h00 : cvTas[0]? = some cvTa0 := by
    cases cvTas with
    | nil => exact absurd h0' (by simp)
    | cons a as => simpa using h0'
  exact ⟨cvTa0, rest, h00, hq', rfl, hhs'⟩

theorem nestUniform_inv {ctx : NestCtx md} {ctorss : List (List (ConstantVal md × Nat))}
    (h : (nestUniform ctx ctorss : m Unit) = X.ok ()) :
    ∀ cs ∈ ctorss, ∀ c ∈ cs, nestUniformOk ctx c.1 = true := by
  unfold nestUniform at h
  split at h
  · exact absurd h (X.throw_ne _ _)
  · rename_i hf
    intro cs hcs c hc
    have h1 := List.findSome?_eq_none_iff.mp hf cs hcs
    have h2 := List.find?_eq_none.mp h1 c hc
    simpa using h2

/-! ### Stage 2a: index sorts -/

theorem checkBlockIdxSortsL_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} :
    ∀ {pairs : List (MemberShape md × ConstantVal md)} {isortss : List (List Level)},
      checkBlockIdxSorts ops env₁ p pairs = X.ok isortss →
      isortss.length = pairs.length ∧
      ∀ (mi : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (isorts : List Level), pairs[mi]? = some (ms, cvTa) → isortss[mi]? = some isorts →
        ∃ tq, openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0 = some tq ∧
          FieldSortsJ J env₁ true false p.resSort p.nP (tq.1.drop p.nP) [] ms.nIdx isorts
  | [], isortss, h => by
    unfold checkBlockIdxSorts at h
    obtain rfl := (X.pure_ok h).symm
    exact ⟨rfl, fun _ _ _ _ hp => nomatch hp⟩
  | (ms, cvTa) :: rest, isortss, h => by
    unfold checkBlockIdxSorts at h
    obtain ⟨tq, htq, h⟩ := X.bind_ok h
    have htq' := X.unwrapOr_ok htq
    obtain ⟨isorts, his, h⟩ := X.bind_ok h
    obtain ⟨rs, hrs, h⟩ := X.bind_ok h
    obtain rfl := (X.pure_ok h).symm
    obtain ⟨hlen, hall⟩ := checkBlockIdxSortsL_inv hO hP₁ hrs
    refine ⟨by simp [hlen], fun mi ms' cvTa' is' h1 h2 => ?_⟩
    cases mi with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := And.intro h1 h2
      exact ⟨tq, htq', checkStructFieldSortsI_inv hO hP₁ his⟩
    | succ mi =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact hall mi ms' cvTa' is' h1 h2

/-- **Stage 2a (`checkBlockIdxSorts`)** at the zipped members. -/
theorem checkBlockIdxSorts_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} {cvTas : List (ConstantVal md)} (hlen : cvTas.length = p.members.length)
    {isortss : List (List Level)}
    (h : checkBlockIdxSorts ops env₁ p (p.members.zip cvTas) = X.ok isortss) :
    BlockIdxSortsRunJ J env₁ p cvTas isortss := by
  obtain ⟨h1, hall⟩ := checkBlockIdxSortsL_inv hO hP₁ h
  exact ⟨h1.trans (length_zip_of_eq hlen), fun mi ms cvTa isorts hm ht hi =>
    hall mi ms cvTa isorts (zip_getElem?_of hm ht) hi⟩

/-! ### Stage 2c: projection tables -/

theorem checkStructProjTable_invX {T C : Key md} {lps : List LevelParam} {nP nF : Nat}
    {rs : Level} {guards : List Level} {off : Nat} {cvCa : ConstantVal md} {env envOut : Env md}
    (h : (checkStructProjTable T C lps nP nF rs guards off cvCa env : m (Env md)) = X.ok envOut) :
    ∃ bodies : Array (Expr md),
      structProjBodies T nP nF cvCa.type = some bodies ∧
      bodies.size = nF ∧
      (∀ b ∈ bodies.toList, !b.hasFvar = true ∧ b.allLevelParamsDefined lps = true ∧
        b.constsResolve env = true ∧ b.looseBVarsBounded (nP + 1) = true) ∧
      (∀ j, j < nF → env.find? (projFnName T j) = none) ∧
      env.find? (projTableName T) = none ∧
      envOut = ⟨.projInfo ⟨T, lps, nP, C, nF, rs, bodies, guards, off⟩ :: env.consts⟩ := by
  unfold checkStructProjTable at h
  obtain ⟨bodies, hb, h⟩ := X.bind_ok h
  have hb' := X.unwrapOr_ok hb
  by_cases hg : bodies.size = nF ∧ bodies.all (fun b => !b.hasFvar &&
      b.allLevelParamsDefined lps && b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true
  case neg => simp only [if_neg hg] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [if_pos hg] at h
  by_cases hfn : ((List.range nF).all fun j => (env.find? (projFnName T j)).isNone) = true
  case neg => simp only [hfn, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hfn, ↓reduceIte] at h
  by_cases htb : (env.find? (projTableName T)).isNone = true
  case neg => simp only [htb, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [htb, ↓reduceIte] at h
  obtain rfl := (X.pure_ok h).symm
  refine ⟨bodies, hb', hg.1, fun b hb => ?_, fun j hj => ?_,
    Option.isNone_iff_eq_none.mp htb, rfl⟩
  · have hmem : b ∈ bodies := by simpa using hb
    have hb2 := (Array.all_eq_true_iff_forall_mem.mp hg.2) b hmem
    simp only [Bool.and_eq_true] at hb2
    exact ⟨by simpa using hb2.1.1.1, hb2.1.1.2, hb2.1.2, hb2.2⟩
  · exact Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp hfn j (List.mem_range.mpr hj))

/-- **Stage 2c (`checkBlockTables`)**: the tables' run gives `BlockTablesRunJ` and keeps `P`
(the table bodies are closed by `checkStructProjTable`'s scoping guard). -/
theorem checkBlockTables_inv (hB : BlockEnvPred md P) {p : BlockShape md} :
    ∀ {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {env env' : Env md},
      (checkBlockTables p rows env : m (Env md)) = X.ok env' →
      BlockTablesRunJ p rows env env' ∧ (P env → P env')
  | [], env, env', h => by
    unfold checkBlockTables at h
    obtain rfl := (X.pure_ok h).symm
    exact ⟨.nil, id⟩
  | (ms, ctorsA, sortss) :: rest, env, env', h => by
    unfold checkBlockTables at h
    obtain ⟨env₁, h1, h⟩ := X.bind_ok h
    obtain ⟨ih, ihP⟩ := checkBlockTables_inv hB h
    rcases ctorsA with _ | ⟨cA, _ | ⟨cA', cs⟩⟩ <;>
      rcases sortss with _ | ⟨sorts, _ | ⟨sorts', ss⟩⟩
    all_goals first
      | (obtain rfl := (X.pure_ok h1).symm
         exact ⟨.cons_skip (by simp) ih, ihP⟩)
      | skip
    by_cases hz : ms.nIdx = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte] at h1
      obtain ⟨bodies, hb, hsz, hall, hfn, htb, rfl⟩ := checkStructProjTable_invX h1
      refine ⟨.cons_table hz hb hsz hall hfn htb ih, fun hp => ihP (hB.proj hp ?_)⟩
      intro i hi
      have hi' : i < bodies.size := by rw [hsz]; exact hi
      have hmem : bodies[i] ∈ bodies.toList := by simp
      have hcl : bodies[i].hasFvar = false := by simpa using (hall _ hmem).1
      simp only [ProjTable.entry, Array.getD, hi', dite_true]
      exact hcl
    · have hz' : (ms.nIdx == 0) = false := by simpa using hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte] at h1
      obtain rfl := (X.pure_ok h1).symm
      exact ⟨.cons_skip (by simp [hz]) ih, ihP⟩

/-! ## Plumbing: `checkBlock`, the pass and the tail -/

/-- **`checkBlock`'s guards and split**: the four name guards, the pass, and the tail. -/
theorem checkBlock_inv {env env₂ : Env md} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : checkBlock ops env block p₀ = X.ok env₂) :
    (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
      boolTrueName ∉ p₀.memberNames ∧ boolFalseName ∉ p₀.memberNames ∧
      ∃ q, checkBlockPass ops env p₀ (blockRawRec p₀) = X.ok q ∧
        checkBlockTail ops block q = X.ok env₂ := by
  unfold checkBlock at h
  by_cases h1 : (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup
  case neg => simp only [if_neg h1] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [if_pos h1] at h
  by_cases h2 : (!p₀.memberNames.contains boolTrueName &&
      !p₀.memberNames.contains boolFalseName) = true
  case neg => simp only [h2, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [h2, ↓reduceIte] at h
  obtain ⟨q, hq, h⟩ := X.bind_ok h
  simp only [Bool.and_eq_true] at h2
  have ht := bang_eq_true_eq_false h2.1
  have hf := bang_eq_true_eq_false h2.2
  refine ⟨h1.1, h1.2, fun hm => ?_, fun hm => ?_, q, hq, h⟩
  · have : p₀.memberNames.contains boolTrueName = true := List.contains_iff_mem.mpr hm
    rw [ht] at this; exact nomatch this
  · have : p₀.memberNames.contains boolFalseName = true := List.contains_iff_mem.mpr hm
    rw [hf] at this; exact nomatch this

/-- **The pass, decomposed into its stage runs.** -/
theorem checkBlockPass_inv {env : Env md} {p₀ : BlockParts md} {isRec : Bool}
    {q : BlockPass md (Env md)}
    (h : checkBlockPass ops env p₀ isRec = X.ok q) :
    ∃ (p₁ : BlockShape md) (ctx : NestCtx md) (holes : List (Expr md)) (pos st : NestState md),
      checkBlockInds ops env p₀ isRec = X.ok (q.env₁, q.cvTas, p₁) ∧
      checkBlockCtors ops env q.env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip q.cvTas) = X.ok (q.ctorsAs, q.sortsss, q.singleCtorSub) ∧
      blockNestCtx (p₀.complete p₁).toBlockShape q.cvTas q.env₁.find? = X.ok (ctx, holes) ∧
      checkBlockClasses ops (mkFEnv q.env₁) q.env₁ (p₀.complete p₁).toBlockShape ctx.params
        q.ctorsAs = X.ok (q.rd, q.cls, q.auxList) ∧
      checkBlockPositivity ops q.env₁ q.env₁.find? (p₀.complete p₁) q.cvTas q.ctorsAs =
        X.ok (q.kinds, q.nfs, pos) ∧
      nestSeeds ops q.env₁ ctx (classSeeds ctx holes q.cls) pos = X.ok st ∧
      q.params = ctx.params ∧ q.tbl = st.ctorNfs ∧ q.p = p₀.complete p₁ := by
  unfold checkBlockPass at h
  obtain ⟨⟨env₁, cvTas, p₁⟩, hInd, h⟩ := X.bind_ok h
  obtain ⟨⟨ctorsAs, sortsss, sub⟩, hCtors, h⟩ := X.bind_ok h
  obtain ⟨⟨ctx, holes⟩, hctx, h⟩ := X.bind_ok h
  obtain ⟨⟨rd, Ms, aux⟩, hcls, h⟩ := X.bind_ok h
  obtain ⟨⟨kinds, nfs, pos⟩, hK, h⟩ := X.bind_ok h
  obtain ⟨st, hst, h⟩ := X.bind_ok h
  obtain rfl := (X.pure_ok h).symm
  exact ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, rfl, rfl, rfl⟩

/-- **The tail, decomposed into its stage runs.** -/
theorem checkBlockTail_inv {block : List (ConstantInfo md)} {q : BlockPass md (Env md)}
    {env₂ : Env md}
    (h : checkBlockTail ops block q = X.ok env₂) :
    ∃ (isortss : List (List Level))
      (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
      (feR : FEnv md) (cvRis : List (ConstantVal md)),
      checkBlockIdxSorts ops q.env₁ q.p.toBlockShape (q.p.members.zip q.cvTas) = X.ok isortss ∧
      checkBlockRec ops (consBlockCtors q.p.nP q.ctorsAs q.env₁) q.p
        (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList q.rd
        q.cls q.auxList block q.cvTas = X.ok (out, feR, cvRis) ∧
      streamRecsCheck ops feR q.p.toBlockShape q.auxList.length q.p.recs out = X.ok () ∧
      checkBlockTables q.p.toBlockShape (q.p.members.zip (q.ctorsAs.zip q.sortsss))
        (consBlockRecsT (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
          (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape 0 out
          (consBlockCtors q.p.nP q.ctorsAs q.env₁)) = X.ok env₂ := by
  unfold checkBlockTail at h
  obtain ⟨isortss, hIs, h⟩ := X.bind_ok h
  obtain ⟨⟨out, feR, cvRis⟩, hRec, h⟩ := X.bind_ok h
  obtain ⟨⟨⟩, hStr, h⟩ := X.bind_ok h
  exact ⟨isortss, out, feR, cvRis, hIs, hRec, hStr, h⟩

end Inv

end Ix.Kernel.BlockRun
