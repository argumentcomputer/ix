module

import IxCK.Kernel.Model.Inductives.BlockRecAssembly
import IxCK.Kernel.Model.Inductives.BlockRecLaw
public import IxCK.Kernel.Model.Inductives.BlockRecData
import IxCK.Kernel.Model.Inductives.ClassGenRead
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.Inductives.RecStage
import IxCK.Kernel.Verify.Inductives.TargetAuxFire
import IxCK.Kernel.Verify.Inductives.NestedRuleSyn
import IxCK.Kernel.Verify.Inductives.ClassGenMinorSyn
import IxCK.Kernel.Verify.InstSpine
import IxCK.Kernel.Verify.Denote.OpenVars
import IxCK.Kernel.Verify.Denote.IndFrame
import IxCK.Kernel.Verify.BridgeWfImp
import IxCK.Kernel.Verify.InferLemmas
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Verify.BinderLoop
import IxCK.Kernel.Model.Inductives.NestedRecPins
import IxCK.Kernel.Model.Inductives.TargetOutSat
import IxCK.Kernel.Model.Inductives.BlockRecMem
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
import IxCK.Kernel.Model.Inductives.BlockRecTyping
import IxCK.Kernel.Model.Inductives.StructFrameKit
import IxCK.Kernel.Model.Inductives.StructRecKit
import IxCK.Kernel.Model.Inductives.ClassGenMinor
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.IndOpenRev
import IxCK.Kernel.Model.IndFrame
import IxCK.Kernel.Model.RecRulesCons
import IxCK.Kernel.Model.Levels
import IxCK.Kernel.Model.Tiers
import IxCK.Kernel.Model.WellDenotedTransport
import IxCK.Kernel.Semantics.Tower.SumTower

import IxCK.Kernel.Verify.Rules.InferPeel
import IxCK.Kernel.Model.JudgeRules
public section

/-!
# The `.nested` pins' law, off the stored recursor type alone

`recStagePinsOk`: `RecRulePinsOk` at every stored rule of ANY recursor
stage (`RecStageG`) whose rules fire by `tgtFireOf` — in particular the
GENERATED stage (`genRecStage`'s `hpins`).  A `.nested` firing is an
outside major's; its pins are the stored type's major-domain parameters
closed over the rule prefix (`nestedRuleSyn_open`), so what the law asks
is that each parameter's reading is graded at every prefix spine.

That grading comes from the stored type's OWN inference
(`checkConstantVal`): inferring the telescope infers the major's domain
at the major's depth `mI`, hence every argument of it
(`storedMajorArg_graded`).  The argument mentions only prefix openers, so
its typing claim is taken in a context whose index positions are
replaced by the always-inhabited `Sort 0` — a prefix spine then always
extends to a context spine, and the grading comes back down to the
prefix by lifting.  (The stored index domains themselves may be empty:
the stored type's own grading says nothing below them.)
-/

namespace Ix.Kernel

variable {md : Mode}

variable {mode : CheckMode}

/-- **An inferred application infers its arguments.** -/
theorem inferTypeCore_mkAppN_args {env : (Env md)} {F d : Nat} :
    ∀ (as : List (Expr md)) {f t : (Expr md)},
      inferTypeCore mode env F d (Expr.mkAppN f as) = .ok t →
      ∀ a ∈ as, ∃ ta, inferTypeCore mode env F d a = .ok ta
  | [], _, _, _, a, ha => nomatch ha
  | b :: as, f, t, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨tfa, hfa⟩ := Model.inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
      obtain ⟨-, -, -, -, -, -, -, ta, hta, -⟩ := inferTypeCore_app_inv' hfa
      exact ⟨ta, hta⟩
    · exact inferTypeCore_mkAppN_args as (f := .app f b) h a ha

/-- **An inferred `∀` infers its domain.** -/
theorem inferTypeCore_forallE_dom' {env : (Env md)} {F d : Nat} {ty bd s : (Expr md)} {mb : BinderMeta}
    (h : inferTypeCore mode env F d (.forallE ty bd mb) = .ok s) :
    ∃ t, inferTypeCore mode env F d ty = .ok t := by
  cases F with
  | zero => rw [inferTypeCore_zero] at h; exact nomatch h
  | succ F₀ =>
    rw [inferTypeCore_forallE_eq] at h
    obtain ⟨tty, htty, -⟩ := exceptBind_ok h
    exact ⟨tty, inferTypeCore_mono (Nat.le_succ _) htty⟩

/-- **A term whose prefix abstraction is closed is scoped at the prefix**:
abstracting `fvar 0 … n-1` away leaves no free variable only if every
free variable (outside the annotations, which are scoped below their
own index) is below `n`. -/
theorem WScoped.of_abstractRange_noFvar {n : Nat} :
    ∀ {e : (Expr md)} {D c : Nat}, Expr.WScoped D e → (e.abstractRange 0 n c).hasFvar = false →
      Expr.WScoped n e := by
  intro e
  induction e with
  | bvar i => intro D c _ _; simp [Expr.WScoped]
  | fvar idx ty _ =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange] at hf
    by_cases hi : 0 ≤ idx ∧ idx < 0 + n
    · exact ⟨by omega, hw.2⟩
    · rw [if_neg hi] at hf; simp [Expr.hasFvar] at hf
  | sort u => intro D c _ _; simp [Expr.WScoped]
  | const n us => intro D c _ _; simp [Expr.WScoped]
  | lit l => intro D c _ _; simp [Expr.WScoped]
  | app f a ihf iha =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange, Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact ⟨ihf hw.1 hf.1, iha hw.2 hf.2⟩
  | lam ty b m iht ihb =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange, Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact ⟨iht hw.1 hf.1, ihb hw.2 hf.2⟩
  | forallE ty b m iht ihb =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange, Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact ⟨iht hw.1 hf.1, ihb hw.2 hf.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange, Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact ⟨iht hw.1 hf.1.1, ihv hw.2.1 hf.1.2, ihb hw.2.2 hf.2⟩
  | proj sn i e ih =>
    intro D c hw hf
    simp only [Expr.WScoped] at hw ⊢
    simp only [Expr.abstractRange, Expr.hasFvar] at hf
    exact ih hw hf

end Ix.Kernel

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo BlockParts TargetMajor)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- A spine of `truthVal True`s fits a run of `Sort 0`s. -/
theorem spineFit_replicate_sort0 (σ : Nat → V) :
    ∀ k : Nat, SpineFit σ (List.replicate k (.sort 0 : AnnotTerm))
      (List.replicate k (truthVal True : V))
  | 0 => trivial
  | k + 1 => ⟨by simpa using truthVal_mem_univ (V := V) True 0, spineFit_replicate_sort0 _ k⟩

section Pins

variable {F : Nat} {envC : (Env md)} {pp : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {memR : Nat → Prop}

/-- An application spine's head is scoped where the spine is. -/
theorem WScoped.mkAppN_head {d : Nat} :
    ∀ (as : List (Expr md)) {f : (Expr md)}, Expr.WScoped d (Expr.mkAppN f as) → Expr.WScoped d f
  | [], _, h => h
  | a :: as, f, h => by
    have := WScoped.mkAppN_head as (f := .app f a) h
    simp only [Expr.WScoped] at this
    exact this.1

/-- An application spine's head is bounded where the spine is. -/
theorem looseBVarsBounded_mkAppN_head {k : Nat} :
    ∀ (as : List (Expr md)) {f : (Expr md)}, (Expr.mkAppN f as).looseBVarsBounded k = true →
      f.looseBVarsBounded k = true
  | [], _, h => h
  | a :: as, f, h => by
    have := looseBVarsBounded_mkAppN_head as (f := .app f a) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at this
    exact this.1

/-- A leaf of an application spine's head is a leaf of the spine. -/
theorem fvarLeaves_mkAppN_head' {l : Nat × (Expr md)} :
    ∀ (as : List (Expr md)) {f : (Expr md)}, l ∈ f.fvarLeaves → l ∈ (Expr.mkAppN f as).fvarLeaves
  | [], _, h => h
  | a :: as, f, h => fvarLeaves_mkAppN_head' as (f := .app f a)
      (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)

set_option maxHeartbeats 2000000 in
/-- **A stored major-domain argument, or a head of its application spine,
over the prefix is graded at every prefix spine** — from the stored
type's own inference (see the module docstring). -/
theorem storedMajorSub_graded_ops {O : RulesOps md} (mpC : EnvModelM V μ envC)
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs rs memR)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) (ψ : LevelParam → Nat) {fvs : List (Expr md)} {concl maj : (Expr md)}
    (hop : openPisAtFvars (pp.toBlockShape.majorIdxAt j + 1) r.1.type 0 = some (fvs, concl))
    (hmaj : fvs[pp.toBlockShape.majorIdxAt j]? = some maj)
    {x : (Expr md)} (hxA : x ∈ maj.fvarTypeD.getAppArgs ∨
      ∃ args, maj.fvarTypeD = Expr.mkAppN x args)
    (hlt : ∀ l ∈ x.fvarLeaves, l.1 < pp.toBlockShape.rulePrefixAt j) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ (pp.toBlockShape.rulePrefixAt j) x = some w ∧
      ∀ σ : Nat → V,
        Sat V (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape rs ψ j).reverse σ →
        WellDenotedV V σ w := by
  generalize hmIdef : pp.toBlockShape.majorIdxAt j = mI at hop hmaj
  generalize hrPdef : pp.toBlockShape.rulePrefixAt j = rP at hlt ⊢
  obtain ⟨_, _, -, ⟨TE⟩⟩ := Ix.Kernel.recStageG_tyGen h hr
  have hle : rP ≤ mI := by have := TE.hmI'; omega
  obtain ⟨stype, u0, hinfT, -⟩ := TE.hcv.sorted
  generalize hrty : r.1.type = tyA at hinfT
  have hinfR := O.judged.infer _ _ _ _ hinfT
  obtain ⟨hw0, hb0⟩ := recStage_tyClosed h hr
  -- the major's domain, inferred at `mI`
  obtain ⟨fvsA, fvsB, o₀, hA, hB, hfe⟩ := openPisAtFvars_split mI (m := 1) hop
  obtain ⟨dom, bd, mb, rfl⟩ : ∃ dom bd mb, o₀ = .forallE dom bd mb := by
    match o₀, hB with
    | .forallE dom bd mb, _ => exact ⟨dom, bd, mb, rfl⟩
  have hAlen : fvsA.length = mI := Ix.Kernel.Verify.openPisAtFvars_length _ hA
  have hmajE : maj = .fvar mI dom := by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, -⟩ := hB
    rw [hfe, List.getElem?_append_right (by omega), hAlen, Nat.sub_self] at hmaj
    simpa using hmaj.symm
  have hdomInf : ∃ t, Rules.Infer envC .full mI dom t := by
    rw [hrty] at hA
    cases mI with
    | zero =>
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨-, rfl⟩ := hA
      exact Rules.Infer.forallE_dom hinfR
    | succ n =>
      obtain ⟨bt, -, hbt, -⟩ := Rules.Infer.openPis_body n hA hinfR
      rw [Nat.zero_add] at hbt
      exact Rules.Infer.forallE_dom hbt
  obtain ⟨tdom, htdom⟩ := hdomInf
  rw [hmajE] at hxA
  simp only [Expr.fvarTypeD] at hxA
  have hwsDom : Expr.WScoped mI dom := by
    have := openPisAtFvars_typeWScoped (mI + 1) hop hw0 mI maj hmaj
    rw [hmajE, Nat.zero_add] at this; exact this
  have hbFvs := (openPisAtFvars_bounded _ hop hb0).2
  have hbDom : dom.looseBVarsBounded 0 = true := by
    have := hbFvs maj (List.mem_of_getElem? hmaj); rw [hmajE] at this; exact this
  -- the sub-term's inference, scoping and leaves
  obtain ⟨⟨tx, htx⟩, hwsX, hbX, hlD⟩ : (∃ tx, Rules.Infer envC .full mI x tx) ∧
      Expr.WScoped mI x ∧ x.looseBVarsBounded 0 = true ∧
      ∀ l ∈ x.fvarLeaves, l ∈ dom.fvarLeaves := by
    rcases hxA with hxA | ⟨args, hdE⟩
    · exact ⟨Rules.Infer.mkAppN_args _ (f := dom.getAppFn)
          (by rw [Ix.Kernel.Expr.mkAppN_getApp]; exact htdom) x hxA,
        wscoped_of_getAppArgs hwsDom x hxA, Ix.Kernel.looseBVarsBounded_getAppArgs hbDom x hxA,
        fun l hl => Ix.Kernel.fvarLeaves_getAppArgs hxA l hl⟩
    · rw [hdE] at htdom hwsDom hbDom
      exact ⟨Rules.Infer.mkAppN_fn args htdom, WScoped.mkAppN_head args hwsDom,
        looseBVarsBounded_mkAppN_head args hbDom,
        fun l hl => by rw [hdE]; exact fvarLeaves_mkAppN_head' args hl⟩
  have hnil : r.1.type.fvarLeaves = [] := fvarLeaves_nil_of_wscoped_zero hw0
  have hleafF : ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvs := by
    intro l hl
    have hlD : l ∈ dom.fvarLeaves := hlD l hl
    have hlM : l ∈ maj.fvarLeaves := by
      rw [hmajE]; simp only [Expr.fvarLeaves, List.mem_cons]; exact Or.inr hlD
    rcases openPisAtFvars_leaves _ hop l (Or.inr ⟨maj, List.mem_of_getElem? hmaj, hlM⟩) with
      h' | h'
    · rw [hnil] at h'; exact nomatch h'
    · exact h'
  -- the prefix openers
  obtain ⟨oP, hopP⟩ := Ix.Kernel.openPisAtFvars_prefix rP (mI + 1) r.1.type 0 (by omega) hop
  have hleafP : ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ fvs.take rP := by
    intro l hl
    obtain ⟨pos, hpos⟩ := List.getElem?_of_mem (hleafF l hl)
    obtain ⟨ty', hty'⟩ := Ix.Kernel.openPisAtFvars_index _ _ _ hop pos _ hpos
    have h1 : l.1 = pos := by injection hty' with a b; omega
    have hpt : (fvs.take rP)[pos]? = some (Expr.fvar l.1 l.2) := by
      rw [List.getElem?_take, if_pos (show pos < rP by have := hlt l hl; omega)]; exact hpos
    exact List.mem_of_getElem? hpt
  have hLX : Expr.LeavesBounded x :=
    leavesBounded_of_openers (fun y hy => hbFvs y (List.mem_of_mem_take hy)) hleafP
  -- the recursor type's reading: its prefix domains
  obtain ⟨fvs', concl', hop', -, hTyE, hlenRds, -, hdomsR, -, hwdTy⟩ :=
    recStage_tyPis_ops (V := V) mpC h hr ψ
  rw [hmIdef] at hop' hlenRds
  obtain ⟨hff, -⟩ := Prod.mk.inj (Option.some.inj (hop'.symm.trans hop))
  rw [hff] at hdomsR
  generalize hPd : blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape rs ψ j = pdoms
  have hPdE : pdoms = ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape rs ψ j).take
      rP).map (·.2.2) := by
    rw [← hPd, blockRulePdomsAV, hrPdef]
  have hlenPd : pdoms.length = rP := by
    rw [hPdE, List.length_map, List.length_take, hlenRds]; omega
  have hAa : ∀ i, i < rP → ∀ y, fvs[i]? = some y →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y) = some (pdoms.getD i default) := by
    intro i hi y hy
    obtain ⟨pd, hpd, -, hrd⟩ := hdomsR i y hy
    rw [hrd, hPdE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      if_pos hi, hpd]
    rfl
  have hokTower : ∀ l, l < rP → ∀ (σ : Nat → V) (ys : List V),
      SpineFit σ ((pdoms ++ [] ++ []).take l) ys →
      WellDenotedV V (consList ys σ) ((pdoms ++ [] ++ []).getD l default) := by
    intro l hl σ ys hys
    simp only [List.append_nil] at hys ⊢
    rw [hPdE] at hys ⊢
    exact prefixDoms_graded_of_tower
      (cc := blockRecConclAV mpC.base2.acval envC pp.toBlockShape rs ψ j)
      (by rw [hlenRds]; omega) (fun ρ' => by rw [← hTyE]; exact hwdTy ρ') hl hys
  have hokΔ := blockRuleHokΔ_of (V := V) (pdoms := pdoms) (fdoms := []) (ihdoms := [])
    (nF := 0) (nR := 0) hlenPd rfl rfl (by simpa using hokTower)
  simp only [List.reverse_nil, List.append_nil, List.nil_append, Nat.add_zero] at hokΔ
  -- the context at `mI`: the prefix, then `Sort 0` at every index position
  generalize hk : mI - rP = k
  have hmIk : mI = rP + k := by omega
  let Δa : List AnnotTerm := List.replicate k (.sort 0) ++ pdoms.reverse
  have hΔlen : Δa.length = mI := by simp [Δa, hlenPd]; omega
  have hent : ∀ i, i < rP → Δa[mI - 1 - i]? = some (pdoms.getD i default) := by
    intro i hi
    simp only [Δa]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.getElem?_reverse (by omega), hlenPd,
      show rP - 1 - (mI - 1 - i - k) = i from by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have hwsP := (Ix.Kernel.openPisAtFvars_WScoped _ _ 0 hopP hw0).1
  rw [Nat.zero_add] at hwsP
  have hCE : CtxOk mpC.base2 ψ mI Δa x :=
    ctxOk_of_openers mpC.base2.acval_closed (Aa := fun i => pdoms.getD i default) hΔlen
      (fun i y hy => by simpa using Ix.Kernel.openPisAtFvars_index _ _ _ hopP i y hy)
      (fun y hy => (hwsP y hy).mono (by omega))
      (fun i y hy => by
        have hi : i < rP := by
          have := (List.getElem?_eq_some_iff.mp hy).1
          rw [List.length_take] at this; omega
        rw [List.getElem?_take, if_pos hi] at hy
        exact hAa i hi y hy)
      hleafP hlt hent
      (fun i hi ρ hρ => by
        have hs := Sat_drop hρ k
        have hdrop : Δa.drop k = pdoms.reverse := by
          simp only [Δa]; rw [List.drop_append_of_le_length (by simp), List.drop_replicate]
          simp
        rw [hdrop] at hs
        have hq := hokΔ i hi _ hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hlenPd,
          show rP - 1 - (rP - 1 - i) = i from by omega] at hq
        rw [show (fun j => ρ (j + (mI - 1 - i) + 1))
            = (fun j => (fun j => ρ (j + k)) (j + (rP - 1 - i) + 1)) from by
          funext j; congr 1; omega]
        exact hq)
  -- its reading, graded
  obtain ⟨wa, hwa⟩ := (judgeSound_rulesJ_of mpC).accepted ψ htx hwsX hbX hLX
  obtain ⟨-, -, -, -, hgr, -⟩ :=
    Rules.infer_sound (φ := ψ) (fun ψ' => Rules.RulesInputs.ofSem mpC ψ') htx
      ⟨hwsX, hbX, hLX⟩ hCE hwa
  -- the reading at the prefix
  have hwsR : Expr.WScoped rP x := Ix.Kernel.WScoped.of_leaves_below hwsX hlt
  have hlift := denoteMeta_lift (env := envC) (φ := ψ) mpC.base2.acval_closed hwsR mI hle
  rw [hwa] at hlift
  obtain ⟨w, hw, rfl⟩ : ∃ w, denoteMeta mpC.base2.acval envC ψ rP x = some w ∧
      wa = w.liftN (mI - rP) 0 := by
    cases h0 : denoteMeta mpC.base2.acval envC ψ rP x with
    | none => rw [h0] at hlift; exact nomatch hlift
    | some w => rw [h0] at hlift; exact ⟨w, rfl, Option.some.inj hlift⟩
  refine ⟨w, hw, fun σ hσ => ?_⟩
  have hsat : Sat V Δa (consList (List.replicate k (truthVal True : V)) σ) := by
    have := sat_of_spineFit (Δ₀ := pdoms.reverse) hσ (spineFit_replicate_sort0 σ k)
    simpa [Δa] using this
  have hg := hgr _ hsat
  rw [hk, WellDenotedV_liftN, shiftE_zero_consList (by simp)] at hg
  exact hg

theorem storedMajorSub_graded (hμ : μ.verifiedChecks = true) (mpC : EnvModelM V μ envC)
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs rs memR)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) (ψ : LevelParam → Nat) {fvs : List (Expr md)} {concl maj : (Expr md)}
    (hop : openPisAtFvars (pp.toBlockShape.majorIdxAt j + 1) r.1.type 0 = some (fvs, concl))
    (hmaj : fvs[pp.toBlockShape.majorIdxAt j]? = some maj)
    {x : (Expr md)} (hxA : x ∈ maj.fvarTypeD.getAppArgs ∨
      ∃ args, maj.fvarTypeD = Expr.mkAppN x args)
    (hlt : ∀ l ∈ x.fvarLeaves, l.1 < pp.toBlockShape.rulePrefixAt j) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ (pp.toBlockShape.rulePrefixAt j) x = some w ∧
      ∀ σ : Nat → V,
        Sat V (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape rs ψ j).reverse σ →
        WellDenotedV V σ w := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact storedMajorSub_graded_ops (O := runOps F) mpC h hr ψ hop hmaj hxA hlt

/-- **A stored major-domain argument over the prefix is graded at every
prefix spine** (`storedMajorSub_graded` at an argument). -/
theorem storedMajorArg_graded_ops {O : RulesOps md} (mpC : EnvModelM V μ envC)
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs rs memR)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) (ψ : LevelParam → Nat) {fvs : List (Expr md)} {concl maj : (Expr md)}
    (hop : openPisAtFvars (pp.toBlockShape.majorIdxAt j + 1) r.1.type 0 = some (fvs, concl))
    (hmaj : fvs[pp.toBlockShape.majorIdxAt j]? = some maj)
    {x : (Expr md)} (hxA : x ∈ maj.fvarTypeD.getAppArgs)
    (hlt : ∀ l ∈ x.fvarLeaves, l.1 < pp.toBlockShape.rulePrefixAt j) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ (pp.toBlockShape.rulePrefixAt j) x = some w ∧
      ∀ σ : Nat → V,
        Sat V (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape rs ψ j).reverse σ →
        WellDenotedV V σ w :=
  storedMajorSub_graded_ops mpC h hr ψ hop hmaj (.inl hxA) hlt

theorem storedMajorArg_graded (hμ : μ.verifiedChecks = true) (mpC : EnvModelM V μ envC)
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs rs memR)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) (ψ : LevelParam → Nat) {fvs : List (Expr md)} {concl maj : (Expr md)}
    (hop : openPisAtFvars (pp.toBlockShape.majorIdxAt j + 1) r.1.type 0 = some (fvs, concl))
    (hmaj : fvs[pp.toBlockShape.majorIdxAt j]? = some maj)
    {x : (Expr md)} (hxA : x ∈ maj.fvarTypeD.getAppArgs)
    (hlt : ∀ l ∈ x.fvarLeaves, l.1 < pp.toBlockShape.rulePrefixAt j) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ (pp.toBlockShape.rulePrefixAt j) x = some w ∧
      ∀ σ : Nat → V,
        Sat V (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape rs ψ j).reverse σ →
        WellDenotedV V σ w := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact storedMajorArg_graded_ops (O := runOps F) mpC h hr ψ hop hmaj hxA hlt

end Pins

section StagePins

variable {F : Nat} {envC : (Env md)} {pp : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))} {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

set_option maxHeartbeats 2000000 in
/-- **The `.nested` pins' law at every stored rule, of ANY recursor
stage** (`tgtRecPinsOk` without the target check's run).  A `.nested`
firing is an outside major's; the pins are the stored type's major-domain
parameters closed over the rule prefix (`nestedRuleSyn_open`), so opened
back at the prefix openers they ARE those parameters
(`instSeq_abstractRange_open`), graded at every prefix spine by the
stored type's own inference (`storedMajorArg_graded`); `nestedPinGrade`
carries the grading to the chain of any graded fit of the recursor
type. -/
theorem recStagePinsOk_ops {O : RulesOps md} (mpC : EnvModelM V μ envC)
    {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR)
    {Rr : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) → List (Ix.Kernel.RecRule md)}
    {s : (LevelParam → Nat) → Nat} {eqs : (LevelParam → Nat) → List AnnotTerm}
    (m₃ : EnvModel V (Ix.Kernel.consBlockRecsR Rr pp.toBlockShape 0 (tgtRs out) envC))
    (hac : m₃.acval = blockRecAcv mpC.base2.acval envC (tgtRs out) s eqs)
    (φ : LevelParam → Nat) (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))
    (hr : (tgtRs out)[j]? = some r) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)) :
    RecRulePinsOk m₃ φ r.1 (pp.toBlockShape.rulePrefixAt j)
      (Ix.Kernel.recRuleBits envC.find? r.1.name
          { ctor := cA.1.name, nfields := cA.2, ctorParams := (Ix.Kernel.tgtMajorsOf out j).nPc,
            fire := (Ix.Kernel.tgtFireOf (·.constsResolve envC) pp.toBlockShape
              (Ix.Kernel.tgtMajorsOf out)) j r cA, rhs := rhs, paramsBlind := true }) := by
  intro us hus lvls pins hf q hq
  simp only [Ix.Kernel.recRuleBits_fire] at hf
  simp only [Ix.Kernel.recRuleBits_ctorParams] at hq
  obtain ⟨-, -, hpinsWf, -⟩ := Ix.Kernel.tgtFireOf_nested hf
  -- the major is outside
  have hMo : (Ix.Kernel.tgtMajorsOf out j).member = none := by
    cases hm : (Ix.Kernel.tgtMajorsOf out j).member with
    | none => rfl
    | some t =>
      revert hf
      simp only [Ix.Kernel.tgtFireOf, hm]
      split <;> simp
  unfold Ix.Kernel.tgtFireOf at hf
  rw [hMo] at hf
  simp only [Ix.Kernel.auxRuleFireR] at hf
  cases hsyn : Expr.nestedRuleSyn (·.constsResolve envC) r.1.levelParams r.1.type
      (pp.toBlockShape.majorIdxAt j) (pp.toBlockShape.rulePrefixAt j)
      (Ix.Kernel.tgtMajorsOf out j).nPc with
  | none => rw [hsyn] at hf; exact nomatch hf
  | some lp =>
  obtain ⟨lvls', pins'⟩ := lp
  rw [hsyn] at hf
  injection hf with hl hp
  rw [hl, hp] at hsyn
  -- the stored type's openers
  obtain ⟨_, _, -, ⟨TE⟩⟩ := Ix.Kernel.recStageG_tyGen h hr
  have hopen := TE.hopen
  have hmaj := TE.hmaj
  have hle0 : pp.toBlockShape.rulePrefixAt j ≤ pp.toBlockShape.majorIdxAt j := by
    have := TE.hmI'; omega
  -- the parameter's grading, at the rule prefix
  have hgradeAt := fun (ψ : LevelParam → Nat) {x : (Expr md)} (hxA : x ∈ TE.maj.fvarTypeD.getAppArgs)
      (hlt : ∀ l ∈ x.fvarLeaves, l.1 < pp.toBlockShape.rulePrefixAt j) =>
    storedMajorArg_graded_ops (V := V) mpC h hr ψ hopen hmaj hxA hlt
  obtain ⟨rP, hRP⟩ : ∃ n, pp.toBlockShape.rulePrefixAt j = n := ⟨_, rfl⟩
  obtain ⟨mI, hMI⟩ : ∃ n, pp.toBlockShape.majorIdxAt j = n := ⟨_, rfl⟩
  rw [hRP, hMI] at hsyn
  rw [hRP] at hgradeAt hle0 ⊢
  rw [hMI] at hopen hmaj hle0
  obtain ⟨-, hpinsE⟩ := Ix.Kernel.nestedRuleSyn_open hsyn hopen hmaj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hplen⟩ := Ix.Kernel.nestedRuleSyn_inv hsyn
  -- the `q`-th pin is the `q`-th parameter, closed
  generalize hds : TE.maj.fvarTypeD.getAppArgs.take (Ix.Kernel.tgtMajorsOf out j).nPc = ds
    at hpinsE
  have hqd : q < ds.length := by
    rw [← List.length_map (f := (·.abstractRange 0 rP)), hpinsE, hplen]; exact hq
  obtain ⟨x, hxdef⟩ : ∃ x, x = ds[q] := ⟨_, rfl⟩
  have hxA : x ∈ TE.maj.fvarTypeD.getAppArgs := by
    rw [hxdef]; exact List.mem_of_mem_take (by rw [hds]; exact List.getElem_mem hqd)
  have hpinq : (pins.getD q default) = x.abstractRange 0 rP := by
    rw [← hpinsE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hqd,
      hxdef]
    rfl
  have hpinMem : pins.getD q default ∈ pins := by
    rw [hpinq, hxdef, ← hpinsE]
    exact List.mem_map_of_mem (List.getElem_mem hqd)
  obtain ⟨hpF, -, hpR, hpB⟩ := hpinsWf _ hpinMem
  rw [hRP] at hpB
  -- the prefix openers
  obtain ⟨hw0, hb0⟩ := recStage_tyClosed h hr
  obtain ⟨oP, hopP⟩ := Ix.Kernel.openPisAtFvars_prefix rP (mI + 1) r.1.type 0
    (by omega) hopen
  have hoslen : (TE.fvs.take rP).length = rP := Ix.Kernel.Verify.openPisAtFvars_length _ hopP
  have hshape : ∀ (k : Nat) (y : (Expr md)), (TE.fvs.take rP)[k]? = some y →
      ∃ ty, y = Expr.fvar k ty := by
    intro k y hy
    simpa using Ix.Kernel.openPisAtFvars_index _ _ _ hopP k y hy
  have hpre : ∀ k (hk : k < (TE.fvs.take rP).length), ∃ ty,
      (TE.fvs.take rP)[k] = .fvar k ty := by
    intro k hk
    obtain ⟨ty, hty⟩ := hshape k _ (List.getElem?_eq_getElem hk)
    exact ⟨ty, hty⟩
  have hwsOs : ∀ y ∈ TE.fvs.take rP, Expr.WScoped (rP + 0) y := by
    intro y hy
    have := (openPisAtFvars_WScoped _ _ 0 hopP hw0).1 y hy
    simpa using this
  have hbOs : ∀ y ∈ TE.fvs.take rP, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨ty, hty⟩ := hpre k hk
    rw [hty]; rfl
  -- the parameter's scoping at the prefix
  have hwsM : Expr.WScoped mI TE.maj.fvarTypeD := by
    have := openPisAtFvars_typeWScoped (mI + 1) hopen hw0 mI TE.maj hmaj
    rwa [Nat.zero_add] at this
  have hwsX : Expr.WScoped rP x := Ix.Kernel.WScoped.of_abstractRange_noFvar
    (wscoped_of_getAppArgs hwsM x hxA) (by rw [← hpinq]; exact hpF)
  have hxb : x.looseBVarsBounded 0 = true :=
    Ix.Kernel.looseBVarsBounded_getAppArgs
      ((openPisAtFvars_bounded _ hopen hb0).2 TE.maj (List.mem_of_getElem? hmaj)) x hxA
  have hnil : r.1.type.fvarLeaves = [] := fvarLeaves_nil_of_wscoped_zero hw0
  have hxlt : ∀ l ∈ x.fvarLeaves, l.1 < rP :=
    fun l hl => Ix.Kernel.Expr.fvarLeaves_lt_of_wscoped hwsX l hl
  have hxl : ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ TE.fvs.take rP := by
    intro l hl
    obtain ⟨tyM, hmajE⟩ := Ix.Kernel.openPisAtFvars_index _ _ _ hopen mI TE.maj hmaj
    have hlM : l ∈ TE.maj.fvarLeaves := by
      have h1 := Ix.Kernel.fvarLeaves_getAppArgs hxA l hl
      rw [hmajE] at h1 ⊢
      simp only [Expr.fvarTypeD] at h1
      simp only [Expr.fvarLeaves, List.mem_cons]
      exact Or.inr h1
    rcases openPisAtFvars_leaves _ hopen l (Or.inr ⟨TE.maj, List.mem_of_getElem? hmaj, hlM⟩)
      with h' | h'
    · rw [hnil] at h'; exact nomatch h'
    · obtain ⟨pos, hpos⟩ := List.getElem?_of_mem h'
      obtain ⟨ty', hty'⟩ := Ix.Kernel.openPisAtFvars_index _ _ _ hopen pos _ hpos
      have h1 : l.1 = pos := by injection hty' with a b; omega
      have hpt : (TE.fvs.take rP)[pos]? = some (Expr.fvar l.1 l.2) := by
        rw [List.getElem?_take, if_pos (show pos < rP by have := hxlt l hl; omega)]
        exact hpos
      exact List.mem_of_getElem? hpt
  -- the round trip: the pin opened at the prefix openers IS the parameter
  have hround : Expr.instSpine (TE.fvs.take rP) (rP - 1) (pins.getD q default) = x := by
    rw [hpinq, Expr.instSpine_eq_instSeq]
    have := Ix.Kernel.instSeq_abstractRange_open hpre x 0 hxb hxl
    rw [hoslen, Nat.zero_add] at this
    exact this
  -- the level valuation the instantiation reads at
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Level.substFn φ r.1.levelParams us := ⟨_, rfl⟩
  -- the parameter's reading and its grading
  obtain ⟨w, hw, hwGr⟩ := hgradeAt ψ hxA hxlt
  -- the opened pin's reading, at the constructors' environment
  have hacl := mpC.base2.acval_closed
  have hainst : ∀ (n : Key md) (ψ' : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
      (mpC.base2.acval n ψ').inst y k = mpC.base2.acval n ψ' :=
    fun n ψ' y k => AVExprSubst.inst_eq_self_of_closed (mpC.base2.acval_closed n ψ') y k
  have hw' : denoteMeta mpC.base2.acval envC ψ (rP + 0)
      (Expr.instSpine (TE.fvs.take rP) (rP - 1) (pins.getD q default)) = some w := by
    rw [hround, Nat.add_zero]; exact hw
  obtain ⟨vpa, hvpden⟩ := pinOpenRevReads (acval := mpC.base2.acval) (cval := mpC.base2.cvalE)
    (env := envC) (φ := ψ) hacl hainst mpC.base2.acval_erase mpC.base2.cval_closed hoslen hshape
    hwsOs hbOs hpF hpB hw'
  -- carried to the recursors' environment and valuation
  have hcbP : ConstsBound envC (pins.getD q default) := constsBound_of_constsResolve _ hpR
  refine ⟨vpa, ?_, ?_⟩
  · rw [Ix.Kernel.openRev_instantiateLevelParams,
      denoteMeta_instLevels (acvalParamsAt_of_core m₃) φ, ← hψ]
    exact blockRecDenote_cross h hac ψ rP _ (constsBound_openRev hcbP 0 rP) hvpden
  · intro ρ zs TVa restR hzslen hzsOk hTVa hfit
    obtain rfl := blockRuleTVa_run_ops mpC h hac hr φ us hTVa
    rw [← hψ] at hfit
    -- the recursor type's prefix telescope
    obtain ⟨-, -, -, -, hTyE, hlenRds, -, -, -, -⟩ := recStage_tyPis_ops (V := V) mpC h hr ψ
    rw [hMI] at hlenRds
    have hPdE : blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j
        = ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j).take
            rP).map (·.2.2) := by
      rw [blockRulePdomsAV, hRP]
    have htake : ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j).take
        rP).length = rP := by
      rw [List.length_take, hlenRds]; omega
    have htower : PiTeleAV rP (blockRecTyAV mpC.base2.acval envC (tgtRs out) ψ j)
        (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j).reverse
        (mkPisAV ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j).drop
            rP)
          (blockRecConclAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j)) := by
      rw [hTyE, hPdE, ← List.take_append_drop rP
          (blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j), mkPisAV_append,
        List.take_append_drop]
      have := piTeleAV_mkPisAV ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape
        (tgtRs out) ψ j).take rP) (mkPisAV ((blockRecRdsAV mpC.base2.acval envC
          pp.toBlockShape (tgtRs out) ψ j).drop rP)
          (blockRecConclAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ j))
      rwa [htake] at this
    refine nestedPinGrade (acval := mpC.base2.acval) (cval := mpC.base2.cvalE) (env := envC)
      (φ := ψ) (cnF := 0) hacl hainst mpC.base2.acval_erase mpC.base2.cval_closed hoslen hshape
      hwsOs hbOs hpF hpB hvpden htower ?_ hzslen hzsOk hfit
    intro w0 hw0' σ hσ
    rw [hw'] at hw0'
    obtain rfl := Option.some.inj hw0'
    exact hwGr σ (by simpa using hσ)

theorem recStagePinsOk (hμ : μ.verifiedChecks = true) (mpC : EnvModelM V μ envC)
    {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR)
    {Rr : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) → List (Ix.Kernel.RecRule md)}
    {s : (LevelParam → Nat) → Nat} {eqs : (LevelParam → Nat) → List AnnotTerm}
    (m₃ : EnvModel V (Ix.Kernel.consBlockRecsR Rr pp.toBlockShape 0 (tgtRs out) envC))
    (hac : m₃.acval = blockRecAcv mpC.base2.acval envC (tgtRs out) s eqs)
    (φ : LevelParam → Nat) (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))
    (hr : (tgtRs out)[j]? = some r) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)) :
    RecRulePinsOk m₃ φ r.1 (pp.toBlockShape.rulePrefixAt j)
      (Ix.Kernel.recRuleBits envC.find? r.1.name
          { ctor := cA.1.name, nfields := cA.2, ctorParams := (Ix.Kernel.tgtMajorsOf out j).nPc,
            fire := (Ix.Kernel.tgtFireOf (·.constsResolve envC) pp.toBlockShape
              (Ix.Kernel.tgtMajorsOf out)) j r cA, rhs := rhs, paramsBlind := true }) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact recStagePinsOk_ops (O := runOps F) mpC h m₃ hac φ j r hr cA rhs

end StagePins

end Ix.Kernel.Model
