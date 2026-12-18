module

public import IxCK.Kernel.Model.StoreRecShape
public import IxCK.Kernel.Model.StoreCompanionsU
public import IxCK.Kernel.Model.StoreFoldU
public import IxCK.Kernel.Model.Inductives.BlockRouteStoreRecK
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
public import IxCK.Kernel.Model.Inductives.BlockRouteRecMajor

@[expose] public section

/-!
# The stored recursors' major premise and rule bits, along a run over the uniform route

The four facts of `RecAt` (`Model/StoreRecShape.lean`) at every recursor the uniform inductive
route (`BlockRouteJ`) stores:

* `eta`: a rule's η bit is stamped at the constructors' environment, and the route's later
  entries are neither inductives nor constructors, so the verdict is the store's at the route's
  end (`blockRoute_eta_new`).
* `kParams`: a rule with the K bit sits at a member major (`AuxRulesNoK`: the rules of an
  auxiliary recursor are stored without K), and the stored recursors' check passes only when
  such a recursor's rule prefix is its parameters, one motive and one minor premise
  (`StoredRecsKShape`); the rule's parameter count is the major's (`blockRoute_kParams_new`).
* `plainIdx`, `ctorHead`: the installed type is built from the generated one, whose major
  premise is the major's family applied to its parameters and the index variables
  (`blockRoute_majorDom_new`).

Along a run the facts hold given the two installer facts (`recShape_declsRunJU`,
`recShape_of_runU`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel.Open (StoreInv)
open Ix.Kernel (Env Key Expr Level ConstantInfo ConstantVal RecRule IndCaps BlockShape
  MemberShape TargetMajor CheckerOps CheckM ClassRead BlockParts consBlockCtors consBlockRecsT
  tgtStoredRules sumRules recRuleKOf recRuleEtaOf exceptBind_ok)

variable {md : Ix.Kernel.Mode}

/-! ## The two installer facts -/

/-- **The rules of an auxiliary recursor are stored without K**: every rule `tgtStoredRules`
builds at a major outside the block has `k = false`. -/
def AuxRulesNoK (md : Ix.Kernel.Mode) : Prop :=
  ∀ (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool) (cv : ConstantVal md)
    (mI rP : Nat) (M : TargetMajor md) (rhss : List (Expr md)) (rl : RecRule md),
    M.member = none → rl ∈ tgtStoredRules find? resolves cv mI rP M rhss → rl.k = false

/-- **The stored recursors' check passes only at the K shape**: at every position whose major is
a member, a constructor with the K verdict at the check's lookup puts the recursor's rule prefix
at the major's parameters, one motive and one minor premise. -/
def StoredRecsKShape (md : Ix.Kernel.Mode) : Prop :=
  ∀ (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md) (rd : ClassRead md)
    (block : List (ConstantInfo md))
    (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
    Ix.Kernel.checkStoredRecs (m := CheckM md) find? p rd block out = .ok out' →
    ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
      t.2.1.member.isSome = true → ∀ c ∈ t.2.1.ctors, recRuleKOf find? c.1.name = true →
        p.rulePrefixAt j = t.2.1.nPc + 2

/-- **The install stores an auxiliary recursor's rules without K** (`tgtStoredRules`). -/
theorem auxRulesNoK : AuxRulesNoK md :=
  fun _ _ _ _ _ _ _ _ hM hrl => Ix.Kernel.tgtStoredRules_k_of_outside hM hrl

/-- **The stored recursors' check passes only at the K shape**: it runs `kShapeOk` at every
position (`checkStoredRecs_kShape`). -/
theorem storedRecsKShape : StoredRecsKShape md := by
  intro find? p rd block out out' h j t hj hm c hc hk
  have hs := Ix.Kernel.checkStoredRecs_kShape h j t hj
  simp only [Ix.Kernel.kShapeOk, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hs
  rcases hs with hn | hall
  · cases hx : t.2.1.member <;> simp [hx] at hn hm
  · rcases hall c hc with h1 | h2
    · rw [hk] at h1
      exact nomatch h1
    · exact h2

/-! ## The stored rules -/

/-- A stored rule's parameter count is its major's, and its η bit is the verdict at the stamping
lookup. -/
theorem tgtStoredRules_params_eta {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    {r : RecRule md} (hr : r ∈ tgtStoredRules f res cv mI rP M rhss) :
    r.ctorParams = M.nPc ∧ r.eta = recRuleEtaOf f cv.name r.ctor := by
  have key : ∀ r' ∈ sumRules f cv.name M.nPc mI rP cv.type M.ctors rhss,
      r'.ctorParams = M.nPc ∧ r'.eta = recRuleEtaOf f cv.name r'.ctor := by
    intro r' hr'
    refine ⟨?_, (Ix.Kernel.sumRules_bits hr').2⟩
    obtain ⟨j, cA, rhs, -, -, rfl⟩ := Ix.Kernel.sumRules_getElem? hr'
    rfl
  unfold Ix.Kernel.tgtStoredRules at hr
  split at hr
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact key r' hr'
  · exact key r hr

/-- **A stored rule with the K bit has the K shape's parameter count**, given the two installer
facts at its recursor. -/
theorem tgtStoredRules_kParams (hL1 : AuxRulesNoK md) {f : Key md → Option (ConstantInfo md)}
    {res : Expr md → Bool} {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md}
    {rhss : List (Expr md)}
    (hK : M.member.isSome = true → ∀ c ∈ M.ctors, recRuleKOf f c.1.name = true → rP = M.nPc + 2)
    {r : RecRule md} (hr : r ∈ tgtStoredRules f res cv mI rP M rhss) (hk : r.k = true) :
    r.ctorParams + 2 = rP := by
  rw [(tgtStoredRules_params_eta hr).1]
  cases hM : M.member with
  | none =>
    rw [hL1 f res cv mI rP M rhss r hM hr] at hk
    exact nomatch hk
  | some _ =>
    obtain ⟨hkr, c, hc, hrc⟩ := tgtStoredRules_mem hr
    exact (hK (by rw [hM]; rfl) c hc (by rw [← hrc, ← hkr hk]; exact hk)).symm

/-- The η verdict is kept by an extension whose new entries are neither inductives nor
constructors. -/
theorem recRuleEtaOf_eq_of_newEntries {f g : Key md → Option (ConstantInfo md)}
    (hext : ∀ {k : Key md} {x : ConstantInfo md}, f k = some x → g k = some x)
    (hnew : ∀ k x, g k = some x → f k = some x ∨
      ((∀ cv caps, x ≠ .indInfo cv caps) ∧ ∀ cv a b, x ≠ .ctorInfo cv a b))
    (n c : Key md) : recRuleEtaOf f n c = recRuleEtaOf g n c := by
  unfold Ix.Kernel.recRuleEtaOf
  cases hfc : f c with
  | some x =>
    rw [hext hfc]
    cases x with
    | ctorInfo cvj a b =>
      dsimp only
      split
      · next T us _ =>
        cases hfT : f T with
        | some y => rw [hext hfT]
        | none =>
          cases hgT : g T with
          | none => rfl
          | some y =>
            rcases hnew T y hgT with h | ⟨hi, -⟩
            · rw [hfT] at h; exact nomatch h
            · cases y with
              | indInfo cv caps => exact absurd rfl (hi cv caps)
              | _ => rfl
      · rfl
    | _ => rfl
  | none =>
    cases hgc : g c with
    | none => rfl
    | some y =>
      rcases hnew c y hgc with h | ⟨-, hc⟩
      · rw [hfc] at h; exact nomatch h
      · cases y with
        | ctorInfo cv a b => exact absurd rfl (hc cv a b)
        | _ => rfl

/-! ## The route -/

/-- **The uniform route's η bits are the store's verdict** at every recursor it stores. -/
theorem blockRoute_eta_new {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      ∀ r ∈ rules, r.eta = recRuleEtaOf env₂.find? n r.ctor := by
  obtain ⟨envC, -, hext, hnew, hrec⟩ := blockRoute_newRec hB
  intro n cv mI rP rules hf hn r hr
  obtain ⟨res, M, rhss, rfl, -⟩ := hrec n cv mI rP rules hf hn
  have hname : cv.name = n := Ix.Kernel.Semantics.Env.find?_name hf
  rw [(tgtStoredRules_params_eta hr).2, hname]
  exact recRuleEtaOf_eq_of_newEntries hext hnew n r.ctor

/-- **Every recursor the uniform route stores is a checked entry, consed at its position**: the
route's constructors' environment `envC`, the checked family `out'` of the stored recursors'
check, and per new recursor its position `j` in `out'`, with the rule prefix and major index the
install conses it at and the rules `tgtStoredRules` builds at `envC`. -/
theorem blockRoute_newRecAt {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∃ (envC : Env md) (q : BlockShape md) (rd : ClassRead md)
      (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
      Ix.Kernel.checkStoredRecs (m := CheckM md) envC.find? q rd block out = .ok out' ∧
      ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
        ∃ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)),
          out'[j]? = some t ∧ cv = t.1 ∧ mI = q.majorIdxAt j ∧ rP = q.rulePrefixAt j ∧
          rules = tgtStoredRules envC.find? (·.constsResolve envC) t.1 mI rP t.2.1 t.2.2 := by
  obtain ⟨p₀, -, hnd, -, ops, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, hcls, -, -, -, -, hRec, hSt, -,
    hTbl, -⟩ := hB
  subst hp
  simp only [BlockParts.complete_toBlockShape] at hCtors hcls hRec hSt hTbl
  obtain ⟨henv₁, -, -, -⟩ := checkBlockInds_freshAt hInd
  have hnoRec : ∀ k cv mI rP rules, (consBlockCtors p₁.nP ctorsAs env₁).find? k
      = some (.recInfo cv mI rP rules) → env.find? k = some (.recInfo cv mI rP rules) := by
    obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
    obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p₁.nP ctorsAs
    have hE : consBlockCtors p₁.nP ctorsAs env₁ = ⟨(AC ++ AI) ++ env.consts⟩ := by
      rw [henv₁, hAC, hAI, List.append_assoc]
    have hQ : StoresNew env ⟨(AC ++ AI) ++ env.consts⟩
        (fun x => ∀ cv mI rP rules, x ≠ .recInfo cv mI rP rules) := by
      refine newSat_append fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, -, _, -, rfl⟩ := hACm c hc; exact fun _ _ _ _ h => nomatch h
      · obtain ⟨_, -, _, rfl⟩ := hAIm c hc; exact fun _ _ _ _ h => nomatch h
    intro k cv mI rP rules hf
    rw [hE] at hf
    rcases hQ k _ hf with h0 | h0
    · exact h0
    · exact absurd rfl (h0 cv mI rP rules)
  generalize consBlockCtors p₁.nP ctorsAs env₁ = envC at hSt hTbl hnoRec
  have hnew₂ := checkBlockTables_newSat (Q := fun x => ∃ t, x = .projInfo t)
    (fun t => ⟨t, rfl⟩) hTbl
  refine ⟨envC, p₁, rd, out, out', hSt, fun n cv mI rP rules hf hn0 => ?_⟩
  have h1 : (consBlockRecsT envC.find? (·.constsResolve envC) p₁ 0 out' envC).find? n
      = some (.recInfo cv mI rP rules) := by
    rcases hnew₂ n _ hf with h1 | ⟨t, ht⟩
    · exact h1
    · exact nomatch ht
  rcases consBlockRecsT_find?_inv h1 with h2 | ⟨j, t, hj, heq⟩
  · rw [hnoRec n cv mI rP rules h2] at hn0
    exact nomatch hn0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
  exact ⟨j, t, hj, rfl, by rw [Nat.zero_add], by rw [Nat.zero_add], by rw [Nat.zero_add]⟩

/-- **The uniform route's single K rules have the K shape's parameter count**, given the two
installer facts. -/
theorem blockRoute_kParams_new (hL1 : AuxRulesNoK md) (hL2 : StoredRecsKShape md)
    {J : Judgements md} {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      ∀ r ∈ rules, r.k = true → r.ctorParams + 2 = rP := by
  obtain ⟨envC, q, rd, out, out', hSt, hrec⟩ := blockRoute_newRecAt hB
  intro n cv mI rP rules hf hn r hr hk
  obtain ⟨j, t, hj, rfl, rfl, rfl, rfl⟩ := hrec n cv mI rP rules hf hn
  exact tgtStoredRules_kParams hL1 (hL2 envC.find? q rd block out out' hSt j t hj) hr hk

/-- **The uniform route stores recursors keeping `RecAt`**, given the two installer facts. -/
theorem blockRoute_recShape_new (hL1 : AuxRulesNoK md) (hL2 : StoredRecsKShape md)
    {J : Judgements md} {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      RecAt env₂ n cv mI rP rules := by
  intro n cv mI rP rules hf hn
  obtain ⟨hpl, hch⟩ := blockRoute_majorDom_new hB n cv mI rP rules hf hn
  exact ⟨blockRoute_eta_new hB n cv mI rP rules hf hn, fun _ => hpl, fun _ => hch,
    fun _ r hrs hk => blockRoute_kParams_new hL1 hL2 hB n cv mI rP rules hf hn r
      (by rw [hrs]; exact List.mem_singleton_self r) hk⟩

/-- **One declaration step over the uniform route keeps the facts**, given the two installer
facts. -/
theorem recShape_declRunJU (hL1 : AuxRulesNoK md) (hL2 : StoredRecsKShape md)
    {J : Judgements md} {env env₂ : Env md}
    {d : Ix.Kernel.Declaration md} (h : StoreInv env) (hS : RecShape env)
    (hrun : DeclRunJ J (BlockRouteJ J env) env d env₂) : RecShape env₂ := by
  have hext := declRunJ_envExt_routesU hrun
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact recShape_step_noRec h hS hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact recShape_step_noRec h hS hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact recShape_step_noRec h hS hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact hS
    · exact recShape_step_noRec h hS hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
    · exact hS
  | basisDecl kind => exact recShape_step h hS hext.find (basis_recShape_new hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact recShape_step h hS hext.find (basis_recShape_new hrun)
    · exact recShape_step h hS hext.find (blockRoute_recShape_new hL1 hL2 hrun)
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact recShape_step h hS hext.find (basis_recShape_new hrun)
    · subst hrun
      exact hS

/-- **Along a run over the uniform route, the facts hold**, from an environment keeping them
and the store invariant, given the two installer facts. -/
theorem recShape_declsRunJU (hL1 : AuxRulesNoK md) (hL2 : StoredRecsKShape md)
    {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e) {env env' : Env md}
    {ds : List (Ix.Kernel.Declaration md)} (hds : DeclsRunJ J (BlockRouteJ J) env ds env') :
    StoreInv env → RecShape env → RecShape env' := by
  induction hds with
  | nil => exact fun _ hS => hS
  | cons hd _ ih =>
    intro h hS
    exact ih (storeInv_declRunJ hfr (fun hI => storeInv_indRoutesJU hfr h hI) h hd)
      (recShape_declRunJU hL1 hL2 h hS hd)

/-- **Every environment a run over derivations on the uniform route reaches from the empty one
has the facts**, given the two installer facts. -/
theorem recShape_of_runU (hL1 : AuxRulesNoK md) (hL2 : StoredRecsKShape md)
    {env' : Env md} {ds : List (Ix.Kernel.Declaration md)}
    (h : DeclsRunJ rulesJ (BlockRouteJ rulesJ) Env.empty ds env') : RecShape env' :=
  recShape_declsRunJU hL1 hL2 judgeFrames_rulesJ h StoreInv.empty RecShape.empty

end Ix.Kernel.Model
