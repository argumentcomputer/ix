module

public import IxCK.Kernel.Model.Inductives.BlockData
public import IxCK.Kernel.Model.Inductives.StructEntryKit
public import IxCK.Kernel.Semantics.Tower.FixTower
public import IxCK.Kernel.Model.Inductives.FixChainFacts
public import IxCK.Kernel.Model.Inductives.FixCtorReads
public import IxCK.Kernel.Model.Inductives.FixRuleData
public import IxCK.Kernel.Model.Inductives.FixCtorCross
public import IxCK.Kernel.Model.Inductives.FixLeafOk
public import IxCK.Kernel.Model.Inductives.FixRecReadDefs
public import IxCK.Kernel.Model.Inductives.FixRecLaw
public import IxCK.Kernel.Model.Inductives.FixStageFormer
public import IxCK.Kernel.Model.Inductives.FixStageRec
public import IxCK.Kernel.Model.Inductives.FixAssemblyKit
public import IxCK.Kernel.Model.Inductives.FixEntryLaw
public import IxCK.Kernel.Model.Inductives.FixStageTable
public import IxCK.Kernel.Model.Inductives.FixZeroField
public import IxCK.Kernel.Model.Inductives.FixTeleBound
public import IxCK.Kernel.Model.Inductives.FixCtorsLoop
import IxCK.Kernel.Model.Inductives.StructStageTable
import IxCK.Kernel.Verify.Inductives.FixParts
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Verify.Inductives.SumWF
import IxCK.Kernel.Model.Inductives.WrapModel
import IxCK.Kernel.Semantics.Frame

public section

/-!
# Block library: the fixpoint route's kit

The index telescope (`FixChainFacts`, `FixAssemblyKit`), the recursive
constructor data (`FixCtorReads`, `FixRuleData`, `FixCtorCross`,
`FixRecReadDefs`), the one-constructor fibre and its entry laws
(`FixEntryLaw`), the projection table's P step (`FixStageTable`), the
fieldless block's laws (`FixZeroField`), the reflexive telescopes'
bounds (`FixTeleBound`) and the constructors' loop (`FixCtorsLoop`),
re-exported under one module, plus their forms at a block:

* `BlockCtorDataI.cross`: a block constructor's data cross a cons whose
  head is not the member's former;
* `stageCtorGenEtaJ`, `ctorsLoopEtaJ`: the constructor's cons and the
  constructors' loop over an abstract η invariant (at a block, up to `k`
  families are pending, so the prefix is not η-closed);
* `fixEntryTypingCoreL`, `fixEntryEtaCoreL`, `stageFixTableL`: the entry
  laws and the table stage over any former leaf `L` that is the
  parameters' λ-tower and folds to the one-constructor fibre;
* `teleBound_walk`: the telescope bound at the kernel's runs;
* `fibreUnitLaw`, `fibreEtaLaw0`: the fieldless laws over any leaf.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps InductiveShape
  BinderMeta RecRule ProjEntry ProjTable)

variable {md : Ix.Kernel.Mode}

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env md}

/-! ## The block constructor data across a cons -/

/-- **The block constructor data cross a cons** whose head is not the
member's former. -/
theorem BlockCtorDataI.cross {m : EnvModel V env} {T : Key md} {lps : List LevelParam}
    {cvC : ConstantVal md} {nP nF nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {idxArgs : List (Expr md)} {ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {Es : (LevelParam → Nat) → List AnnotTerm} {srcs : List (Option Nat)}
    {fvsP xFvs : List (Expr md)} {xrest : (Expr md)}
    (h : BlockCtorDataI m T lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs
      fvsP xFvs xrest)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    (hfresh : env.find? c₀.name = none) (hT : T ≠ c₀.name)
    (hat : ∀ e : (Expr md), ConsCrossAt c₀ e) (hcb : ConstsBound env cvC.type)
    (hcbI : ∀ e ∈ idxArgs, ConstsBound env e)
    (m₂ : EnvModel V ⟨c₀ :: env.consts⟩)
    (hac : m₂.acval = acvalWith m.acval c₀.name A) :
    BlockCtorDataI m₂ T lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs
      fvsP xFvs xrest := by
  have hbase := h.toCtorDataI.cross hfresh hT hat hcb hcbI m₂ hac
  -- the opened variables' types are bounded
  obtain ⟨crest, hopP, hopX⟩ := h.opens
  have hopAll : openPisAtFvars (nP + nF) cvC.type 0 = some (fvsP ++ xFvs, xrest) :=
    openPisAtFvars_add nP hopP (by rw [Nat.zero_add]; exact hopX)
  obtain ⟨hfvs, -⟩ := openPisAtFvars_constsBound (nP + nF) hcb hopAll
  have hxcb : ∀ (i : Nat) (x : (Expr md)), xFvs[i]? = some x → ConstsBound env x.fvarTypeD := by
    intro i x hx
    have hb := hfvs x (List.mem_append_right _ (List.mem_of_getElem? hx))
    obtain ⟨ty, rfl⟩ := h.xIdx i x hx
    rw [constsBound_fvar] at hb
    exact hb
  exact {
    toCtorDataI := hbase
    opens := h.opens
    xLen := h.xLen
    pLen := h.pLen
    xIdx := h.xIdx
    pIdx := h.pIdx
    idxEq := h.idxEq
    domRead := fun ψ i x hx => by
      rw [hac]
      exact denoteMeta_cons_mono hfresh (hat _) ψ (nP + i) (hxcb i x hx) (h.domRead ψ i x hx)
    resShape := h.resShape }

/-- **The telescope's domains are bounded**, binder by binder: at a
frame satisfying the earlier domains, the next domain's reading is
graded and lies in `univ w` — the sort claim at the context opened by
the earlier binders. -/
theorem teleBound_walk (hμ : μ.verifiedChecks = true) (mp : EnvModelM V μ env) (ψ : LevelParam → Nat)
    {w : Nat} :
    ∀ (n : Nat) {d : Nat} {e : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)} {Δ : List AnnotTerm}
      {tl : List (Nat × Nat × AnnotTerm)},
      Ix.Kernel.openPisAtFvars n e d = some (fvs, o) → tl.length = n →
      CtxOk mp.base2 ψ d Δ e → Expr.WScoped d e → e.looseBVarsBounded 0 = true →
      Expr.LeavesBounded e →
      (∀ k a, fvs[k]? = some a →
        denoteMeta mp.base2.acval env ψ (d + k) a.fvarTypeD = some (tl.getD k default).2.2) →
      (∀ k a, fvs[k]? = some a → ∃ (F : Nat) (t : (Expr md)) (u : Level),
        Ix.Kernel.inferTypeCore μ env F (d + k) a.fvarTypeD = .ok t ∧
        Ix.Kernel.ensureSortCore μ env F (d + k) t = .ok u ∧ Level.eval ψ u ≤ w) →
      ∀ k, k < n → ∀ ρ : Nat → V, Sat V (((tl.take k).map (·.2.2)).reverse ++ Δ) ρ →
        WellDenotedV V ρ (tl.getD k default).2.2 ∧ interp V ρ (tl.getD k default).2.2 ∈ˢ (univ w : V)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, d, e, fvs, o, Δ, tl, hop, hlen, hC, hws, hb, hL, hread, hinf, k, hk, ρ, hρ => by
    match e, hop, hws, hb with
    | .forallE ty body mb, hop, hws, hb =>
      simp only [Ix.Kernel.openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        cases tl with
        | nil => exact absurd hlen (by simp)
        | cons t0 tl' =>
        have hlen' : tl'.length = n := by simpa using hlen
        have hws2 : Expr.WScoped d ty ∧ Expr.WScoped d body := by
          simp only [Expr.WScoped] at hws; exact hws
        -- the first domain's frame conditions
        have hbty : ty.looseBVarsBounded 0 = true := by
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; exact hb.1
        have hbb : body.looseBVarsBounded 1 = true := by
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; exact hb.2
        have hLty : Expr.LeavesBounded ty := fun l hl =>
          hL l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hl)
        have hLbody : Expr.LeavesBounded body := fun l hl =>
          hL l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl)
        -- the first domain's row
        have hread0 : denoteMeta mp.base2.acval env ψ d ty = some t0.2.2 := by
          have := hread 0 _ rfl
          simpa [Expr.fvarTypeD] using this
        obtain ⟨F, t, u, hi, hens, hle⟩ := hinf 0 _ rfl
        simp only [Nat.add_zero, Expr.fvarTypeD] at hi hens
        have hCty := hC.forallE_ty
        have hrow := (claimsAt_of hμ mp ψ F).sortRow hi hens hws2.1 hbty hLty hCty hread0
        cases k with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.reverse_nil, List.nil_append] at hρ
          exact ⟨(hrow ρ hρ).1, univ_mono hle _ (hrow ρ hρ).2⟩
        | succ k =>
          -- open the binder, walk on
          have hC' : CtxOk mp.base2 ψ (d + 1) (t0.2.2 :: Δ) (body.instantiate1 (.fvar d ty)) :=
            CtxOk.open hC.forallE_body hCty hread0 fun ρ hρ => (hrow ρ hρ).1
          obtain ⟨hws', hb', hL'⟩ := frame_open2 hws2.1 hbty hws2.2 hbb hLty hLbody
          have hread' : ∀ k a, fvs'[k]? = some a →
              denoteMeta mp.base2.acval env ψ (d + 1 + k) a.fvarTypeD = some (tl'.getD k default).2.2 := by
            intro k a hk
            have := hread (k + 1) a (by simpa using hk)
            rwa [show d + (k + 1) = d + 1 + k from by omega] at this
          have hinf' : ∀ k a, fvs'[k]? = some a → ∃ (F : Nat) (t : (Expr md)) (u : Level),
              Ix.Kernel.inferTypeCore μ env F (d + 1 + k) a.fvarTypeD = .ok t ∧
              Ix.Kernel.ensureSortCore μ env F (d + 1 + k) t = .ok u ∧ Level.eval ψ u ≤ w := by
            intro k a hk
            obtain ⟨F, t, u, h1, h2, h3⟩ := hinf (k + 1) a (by simpa using hk)
            rw [show d + (k + 1) = d + 1 + k from by omega] at h1 h2
            exact ⟨F, t, u, h1, h2, h3⟩
          have hρ' : Sat V (((tl'.take k).map (·.2.2)).reverse ++ (t0.2.2 :: Δ)) ρ := by
            simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hρ
          have := teleBound_walk hμ mp ψ n hop' hlen' hC' hws' hb' hL' hread' hinf' k (by omega) ρ hρ'
          simpa using this
      · exact nomatch hop
    | .bvar _, hop, _, _ | .fvar _ _, hop, _, _ | .sort _, hop, _, _
    | .const _ _, hop, _, _ | .app _ _, hop, _, _ | .lam _ _ _, hop, _, _
    | .letE _ _ _ _, hop, _, _ | .lit _, hop, _, _ | .proj _ _ _, hop, _, _ =>
      simp [Ix.Kernel.openPisAtFvars] at hop

/-! ## The constructors' loop over an abstract η invariant -/

/-- **The P step at a sum-shaped constructor's cons**, for a given fibre fold, with the
other stored families' η constructors refuted by `hE` (`capsOk_cons_block`'s `hother`). -/
theorem stageCtorGenEtaJ {T : Key md}
    {lps : List LevelParam} {nP nF nIdx j : Nat} {resSort : Level}
    {isProp large : Bool} {cvC cvTa cvCa cvS : ConstantVal md} {env₀ env₁ : Env md} {caps : IndCaps md}
    (hE : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      env.find? T' = some (.indInfo cvT' caps') → T' ≠ T →
      Ix.Kernel.reservedBasisNames.contains T' = false → caps'.eta = true →
      Ix.Kernel.EtaFamilyStored ⟨.ctorInfo cvCa nP nF :: env.consts⟩ T' caps' →
      caps'.etaCtor ≠ some cvCa.name)
    (mp : EnvModelM V μ env) {J : Judgements md} (hfr : JudgeFrames J env₁)
    {sorts : List Level}
    (hCtor : SumCtorRunJ J env₀ env₁ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts)
    -- the constructor is fresh at the cons's environment and its type
    -- resolves there
    (hfresh : env.find? cvCa.name = none)
    (htr : cvCa.type.constsResolve env = true)
    (hfT : env.find? T = some (.indInfo cvS caps))
    (hlpsT : cvTa.levelParams = lps)
    (hlpsC : cvCa.levelParams = lps)
    {idxArgs : List (Expr md)}
    {ppsAll ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)} {Es : (LevelParam → Nat) → List AnnotTerm}
    {srcs : List (Option Nat)}
    {Fss Ess : (LevelParam → Nat) → List (List AnnotTerm)}
    -- the block's own capability laws at the cons, at any carrier agreeing
    -- with this one off the constructor's name and storing the
    -- constructor's leaf there
    (hTlaws : ∀ m₂ : EnvModel V ⟨.ctorInfo cvCa nP nF :: env.consts⟩,
      (∀ n, n ≠ cvCa.name → m₂.acval n = mp.base2.acval n) →
      (∀ ψ, m₂.acval cvCa.name ψ
        = sumMkAV (resSort.eval ψ) j (ds ψ) (((ds ψ).drop nP).map (·.2.2)) (uChains (Fss ψ))) →
      CapsLawsAt m₂ T cvS caps)
    (hFD : FormerData mp.base2 cvTa (nP + nIdx) resSort ppsAll)
    (hCD : CtorDataI mp.base2 T lps cvCa nP nF nIdx resSort isProp large idxArgs ds Es srcs)
    (hfold : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((ds ψ).drop nP).map (·.2.2)) bs →
        interp V (consList bs ρ) (ctorBodyAVI mp.base2 T nP nF ψ (Es ψ))
          = sumSet (resSort.eval ψ) (sumFibre (resSort.eval ψ) (consList (idxValsAt ρ (Es ψ) bs) ρ)
              (rChains nIdx nIdx (Fss ψ) (Ess ψ))))
    (hFsj : ∀ ψ, (Fss ψ)[j]? = some (((ds ψ).drop nP).map (·.2.2)))
    (hEsj : ∀ ψ, (Ess ψ)[j]? = some (Es ψ))
    (hFssParams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ q ∈ lps, ψ₁ q = ψ₂ q) → Fss ψ₁ = Fss ψ₂)
    (hFssBelow : ∀ ψ : LevelParam → Nat, ∀ Fs ∈ Fss ψ, FieldsBelow nP Fs)
    (hiff : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ ↔
        Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ)
    (hFssOkP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
      SumFieldsOkB (resSort.eval ψ) ρ (Fss ψ) ∧ SumFieldsValid ρ (Fss ψ))
    (hIdx : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((ds ψ).drop nP).map (·.2.2)) bs →
        SpineFit ρ (((ppsAll ψ).drop nP).map (·.2.2)) (idxValsAt ρ (Es ψ) bs)) :
    ∃ mp' : EnvModelM V μ ⟨.ctorInfo cvCa nP nF :: env.consts⟩,
      mp'.base2.acval = acvalWith mp.base2.acval cvCa.name
        (fun ψ => sumMkAV (resSort.eval ψ) j (ds ψ) (((ds ψ).drop nP).map (·.2.2))
          (uChains (Fss ψ))) := by
  obtain ⟨_, hccv⟩ := hCtor.check
  obtain ⟨type', ⟨-, hnres, hpshape, -, hlbt, hitf, hann', htp, -, -⟩, hty⟩ :=
    hccv
  obtain ⟨htf', hbt'⟩ := hfr.annot_syntax hann' hitf hlbt
  have hCname : cvCa.name = cvC.name := by rw [hty]
  have hcb : ConstsBound env cvCa.type := constsBound_of_constsResolve _ htr
  have hTC : T ≠ cvCa.name := by
    intro h; rw [h, hfresh] at hfT; exact nomatch hfT
  have hwfC : Ix.Kernel.EnvWF ⟨.ctorInfo cvCa nP nF :: env.consts⟩ := by
    refine Ix.Kernel.EnvWF.cons mp.base2.wf (Ix.Kernel.structConstWF ?_ ?_ (Expr.constsResolve_mono htr) ?_
      (fun _ _ _ heq => nomatch heq) (fun _ _ _ _ heq => nomatch heq))
    · show cvCa.type.hasFvar = false; rw [hty]; exact htf'
    · show cvCa.type.allLevelParamsDefined cvCa.levelParams = true; rw [hty]; exact htp
    · show cvCa.type.looseBVarsBounded 0 = true; rw [hty]; exact hbt'
  let Fs : (LevelParam → Nat) → List AnnotTerm := fun ψ => ((ds ψ).drop nP).map (·.2.2)
  let A : (LevelParam → Nat) → AnnotTerm :=
    fun ψ => sumMkAV (resSort.eval ψ) j (ds ψ) (Fs ψ) (uChains (Fss ψ))
  have hAbelow : ∀ ψ, Term.bvarsBelow 0 (A ψ).erase := fun ψ =>
    sumMkAV_below (hCD.below ψ)
      ((DomsBelow.drop nP (hCD.below ψ)).fields)
      (by rw [Nat.zero_add]; exact uChains_below (hFssBelow ψ))
      (by show nP + (((ds ψ).drop nP).map (·.2.2)).length = (ds ψ).length
          simp [hCD.len ψ])
  have hwalks := ctorWalksGen hFD hCD hfold hFsj hEsj hiff hFssOkP hIdx
  have hz : ∀ ψ, ∀ d ∈ (ds ψ).take nP ++ (ds ψ).drop nP,
      (resSort.eval ψ = 0 ↔ d.2.1 = 0) := by
    intro ψ d hd
    rw [List.take_append_drop] at hd
    exact hCD.bits ψ d hd
  have hreadC : ∀ ψ : LevelParam → Nat,
      denoteMeta (acvalWith mp.base2.acval cvCa.name A)
        ⟨.ctorInfo cvCa nP nF :: env.consts⟩ ψ 0 cvCa.type
        = some (mkPisAV (ds ψ) (ctorBodyAVI mp.base2 T nP nF ψ (Es ψ))) := fun ψ =>
    denoteMeta_cons_mono (c₀ := .ctorInfo cvCa nP nF) hfresh
      (ConsCrossAt.ofNtc fun _ h => nomatch h) ψ 0 hcb (hCD.read ψ)
  have hnresC : Ix.Kernel.reservedBasisNames.contains
      (ConstantInfo.ctorInfo cvCa nP nF).name = false := by
    show Ix.Kernel.reservedBasisNames.contains cvCa.name = false
    rw [hCname]; exact hnres
  have hpshapeC : (ConstantInfo.ctorInfo cvCa nP nF).name.isProjFnShape = false := by
    show cvCa.name.isProjFnShape = false
    rw [hCname]; exact hpshape
  refine declStep_preserves_of_ind_member_cons mp (c₀ := .ctorInfo cvCa nP nF)
    (A := A) hfresh hnresC (Or.inr ⟨_, _, _, rfl⟩)
    (ConsHead.ofFresh hwfC (fun ψ => hAbelow ψ) hnresC
      (fun _ h => nomatch h)
      (fun _ _ _ _ h => nomatch h))
    (fun ψ k => AnnotTerm.liftN_eq_self _
      (Term.bvarsBelow.mono (Nat.zero_le k) (hAbelow ψ)) 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ψ₁ ψ₂ hφ
    have hφT : ∀ q ∈ cvTa.levelParams, ψ₁ q = ψ₂ q := by rw [hlpsT, ← hlpsC]; exact hφ
    obtain ⟨-, hw⟩ := hFD.params ψ₁ ψ₂ hφT
    show sumMkAV _ j (ds ψ₁) (((ds ψ₁).drop nP).map (·.2.2)) (uChains (Fss ψ₁))
      = sumMkAV _ j (ds ψ₂) (((ds ψ₂).drop nP).map (·.2.2)) (uChains (Fss ψ₂))
    rw [hw, (hCD.params ψ₁ ψ₂ hφ).1, hFssParams ψ₁ ψ₂ (by rw [← hlpsC]; exact hφ)]
  · intro ψ ρ
    have := sumMkAV_wellDenotedV (V := V) (hz ψ) (hwalks ψ ρ).1 (hwalks ψ ρ).2
    rw [List.take_append_drop] at this
    exact this.1
  · intro ψ ρ
    have := sumMkAV_wellDenotedV (V := V) (hz ψ) (hwalks ψ ρ).1 (hwalks ψ ρ).2
    rw [List.take_append_drop] at this
    exact this.2
  · exact fun ψ => ⟨_, hreadC ψ⟩
  · intro ψ ta hta ρ
    obtain rfl := Option.some.inj ((hreadC ψ).symm.trans hta)
    exact hCD.okTy ψ ρ
  · intro ψ ta hta ρ
    obtain rfl := Option.some.inj ((hreadC ψ).symm.trans hta)
    have := sumMkAV_mem (V := V) (hz ψ) (hwalks ψ ρ).1
    rw [List.take_append_drop] at this
    exact this
  · -- `caps_ok`: nothing is claimed by the block's family
    intro m₂ hac
    refine capsOk_cons_block mp (c₀ := .ctorInfo cvCa nP nF) (A := A)
      (T := T) hfresh (ConsCrossEnv.ofNtc fun _ h => nomatch h) hpshapeC
      (Or.inr fun _ _ h => nomatch h) ?_ m₂ hac ?_
    · exact hE
    · intro cvT caps' hf _
      have hfT' : (⟨.ctorInfo cvCa nP nF :: env.consts⟩ : Env md).find? T
          = some (.indInfo cvS caps) := by
        rw [Ix.Kernel.Env.find?_cons, if_neg (fun h => hTC h.symm)]
        exact hfT
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfT'.symm.trans hf))
      refine hTlaws m₂ (fun n hn => ?_) (fun ψ => ?_)
      · rw [hac]
        exact acvalWith_ne hn
      · rw [hac]
        exact congrFun acvalWith_self ψ

set_option maxHeartbeats 6400000 in
/-- **The constructors' conses, in order**, over an abstract η invariant `EtaInv`: it
survives a constructor's cons (`hEtaCons`) and refutes the head as another stored
family's η constructor (`hEtaOther`). -/
theorem ctorsLoopEtaJ {J : Judgements md}
    {p : InductiveShape md} {env₀ envI : Env md} {cvTa cvS : ConstantVal md} (hfr : JudgeFrames J envI)
    {ctors ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (hCtors : SumCtorsRunJ J env₀ envI p.cvT.name
      p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large cvTa ctors ctorsA sortss)
    (hnd : (ctorsA.map (·.1.name)).Nodup)
    (hlpsT : cvTa.levelParams = p.cvT.levelParams)
    (hlpsA : ∀ cA ∈ ctorsA, cA.1.levelParams = p.cvT.levelParams)
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {idxF : Nat → List (Expr md)} {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm} {srcsF : Nat → List (Option Nat)}
    (hFssParams : ∀ ψ₁ ψ₂ : LevelParam → Nat, (∀ q ∈ p.cvT.levelParams, ψ₁ q = ψ₂ q) →
      fssOf p.nP (ctorDataList dsF esF ψ₁ ctorsA 0) = fssOf p.nP (ctorDataList dsF esF ψ₂ ctorsA 0))
    (hFssBelow : ∀ ψ : LevelParam → Nat, ∀ Fs ∈ fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0),
      FieldsBelow p.nP Fs)
    (hiff : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ ↔
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ)
    (hFssOkP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ →
      SumFieldsOkB (p.resSort.eval ψ) ρ (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)) ∧
      SumFieldsValid ρ (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)))
    (hIdx : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
        SpineFit ρ (((ppsAll ψ).drop p.nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs))
    (Inv : ∀ {env' : Env md}, EnvModel V env' → Prop)
    (hInv : ∀ {env' : Env md} (m' : EnvModel V env') (cA : ConstantVal md × Nat)
      (A : (LevelParam → Nat) → AnnotTerm)
      (mC : EnvModel V ⟨.ctorInfo cA.1 p.nP cA.2 :: env'.consts⟩),
      cA ∈ ctorsA → env'.find? cA.1.name = none →
      mC.acval = acvalWith m'.acval cA.1.name A → Inv m' → Inv mC)
    -- the block's capability record and its laws at every carrier the
    -- invariant reaches
    (caps : IndCaps md)
    (leafT : (LevelParam → Nat) → AnnotTerm)
    (hTlawsOf : ∀ {env' : Env md} (m' : EnvModel V env') (k : Nat) (cA : ConstantVal md × Nat),
      ctorsA[k]? = some cA → Inv m' →
      FormerData m' cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, m'.acval p.cvT.name ψ = leafT ψ) →
      (∀ ψ, m'.acval cA.1.name ψ
        = sumMkAV (p.resSort.eval ψ) k (dsF k ψ) (((dsF k ψ).drop p.nP).map (·.2.2))
            (uChains (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)))) →
      CapsLawsAt m' p.cvT.name cvS caps)
    (EtaInv : Env md → Prop)
    (hEtaCons : ∀ (env' : Env md) (cA : ConstantVal md × Nat), cA ∈ ctorsA →
      env'.find? cA.1.name = none → EtaInv env' →
      EtaInv ⟨.ctorInfo cA.1 p.nP cA.2 :: env'.consts⟩)
    (hEtaOther : ∀ (env' : Env md) (cA : ConstantVal md × Nat), cA ∈ ctorsA →
      env'.find? cA.1.name = none → EtaInv env' →
      ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        env'.find? T' = some (.indInfo cvT' caps') → T' ≠ p.cvT.name →
        Ix.Kernel.reservedBasisNames.contains T' = false → caps'.eta = true →
        Ix.Kernel.EtaFamilyStored ⟨.ctorInfo cA.1 p.nP cA.2 :: env'.consts⟩ T' caps' →
        caps'.etaCtor ≠ some cA.1.name)
    (hfold : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
        interp V (consList bs ρ)
            (AnnotTerm.mkAppN (leafT ψ) (paramBvars p.nP cA.2 ++ esF j ψ))
          = sumSet (p.resSort.eval ψ) (sumFibre (p.resSort.eval ψ)
              (consList (idxValsAt ρ (esF j ψ) bs) ρ)
              (rChains p.nIdx p.nIdx (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0))
                (essOf (ctorDataList dsF esF ψ ctorsA 0))))) :
    ∀ (rest : List (ConstantVal md × Nat)) (k : Nat) (env : Env md) (mp : EnvModelM V μ env),
      (∀ i, rest[i]? = ctorsA[k + i]?) → k + rest.length = ctorsA.length →
      EtaInv env →
      env.find? p.cvT.name = some (.indInfo cvS caps) →
      FormerData mp.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, mp.base2.acval p.cvT.name ψ = leafT ψ) →
      ConsedAt mp.base2 p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large
        idxF dsF esF srcsF ctorsA k →
      PendingAt mp.base2 p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large
        idxF dsF esF srcsF ctorsA k →
      Inv mp.base2 →
      ∃ mp' : EnvModelM V μ (Ix.Kernel.consSumCtors p.nP rest env),
        EtaInv (Ix.Kernel.consSumCtors p.nP rest env) ∧
        (Ix.Kernel.consSumCtors p.nP rest env).find? p.cvT.name
          = some (.indInfo cvS caps) ∧
        FormerData mp'.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll ∧
        (∀ ψ, mp'.base2.acval p.cvT.name ψ = leafT ψ) ∧
        ConsedAt mp'.base2 p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large
          idxF dsF esF srcsF ctorsA ctorsA.length ∧
        Inv mp'.base2 ∧ ModelExt mp mp'
  | [], k, env, mp, _, hk, hE, hfT, hFD, hleafT, hcons, _, hinv => by
    simp only [List.length_nil, Nat.add_zero] at hk
    subst hk
    exact ⟨mp, hE, hfT, hFD, hleafT, hcons, hinv, ModelExt.refl⟩
  | cA :: rest, k, env, mp, hrest, hk, hE, hfT, hFD, hleafT, hcons, hpend, hinv => by
    have hcAk : ctorsA[k]? = some cA := by
      have := hrest 0; simpa using this.symm
    obtain ⟨hlen, -, hall⟩ := id hCtors
    have hkl : k < ctors.length := by
      have := (List.getElem?_eq_some_iff.mp hcAk).1; omega
    obtain ⟨hnF, _, -, hCtor⟩ := hall k (ctors[k]) cA (List.getElem?_eq_getElem hkl) hcAk
    rw [← hnF] at hCtor
    obtain ⟨hfresh, htr, hidxRes, hCD⟩ := hpend k cA (Nat.le_refl _) hcAk
    have hlpsC : cA.1.levelParams = p.cvT.levelParams := hlpsA cA (List.mem_of_getElem? hcAk)
    have hTC : p.cvT.name ≠ cA.1.name := by
      intro h; rw [h, hfresh] at hfT; exact nomatch hfT
    have hFsj : ∀ ψ, (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0))[k]?
        = some (((dsF k ψ).drop p.nP).map (·.2.2)) := by
      intro ψ
      rw [fssOf_getElem?, ctorDataList_getElem?, hcAk, Nat.zero_add]; rfl
    have hEsj : ∀ ψ, (essOf (ctorDataList dsF esF ψ ctorsA 0))[k]? = some (esF k ψ) := by
      intro ψ
      rw [essOf_getElem?, ctorDataList_getElem?, hcAk, Nat.zero_add]; rfl
    -- the stage
    have hfoldC : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ →
        ∀ bs : List V, SpineFit ρ (((dsF k ψ).drop p.nP).map (·.2.2)) bs →
          interp V (consList bs ρ) (ctorBodyAVI mp.base2 p.cvT.name p.nP cA.2 ψ (esF k ψ))
            = sumSet (p.resSort.eval ψ) (sumFibre (p.resSort.eval ψ)
                (consList (idxValsAt ρ (esF k ψ) bs) ρ)
                (rChains p.nIdx p.nIdx (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0))
                  (essOf (ctorDataList dsF esF ψ ctorsA 0)))) := by
      intro ψ ρ hρ bs hsp
      unfold ctorBodyAVI
      rw [hleafT ψ]
      exact hfold k cA hcAk ψ ρ hρ bs hsp
    have hcbT : ConstsBound env cvTa.type :=
      constsBound_of_constsResolve _ hFD.cr
    have hcross : ∀ e : Expr md, ConsCrossAt (.ctorInfo cA.1 p.nP cA.2) e :=
      fun _ => ConsCrossAt.ofNtc (fun _ h => nomatch h)
    obtain ⟨mpC, hacC⟩ := stageCtorGenEtaJ (j := k)
      (hEtaOther env cA (List.mem_of_getElem? hcAk) hfresh hE) mp hfr hCtor hfresh htr hfT hlpsT hlpsC
      (fun m₂ hag hleafC₂ => by
        have hac : m₂.acval = acvalWith mp.base2.acval cA.1.name
            (fun ψ => m₂.acval cA.1.name ψ) := by
          funext n ψ
          by_cases hn : n = cA.1.name
          · subst hn; exact (congrFun acvalWith_self ψ).symm
          · rw [hag n hn]; exact (congrFun (acvalWith_ne hn) ψ).symm
        exact hTlawsOf m₂ k cA hcAk (hInv mp.base2 cA (fun ψ => m₂.acval cA.1.name ψ) m₂
            (List.mem_of_getElem? hcAk) hfresh hac hinv)
          (hFD.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh (hcross _) hcbT m₂ hac)
          (fun ψ => by rw [hag _ hTC]; exact hleafT ψ) hleafC₂)
      hFD hCD
      hfoldC hFsj hEsj hFssParams hFssBelow (hiff k cA hcAk)
      (fun ψ ρ hρ => hFssOkP ψ ρ ((hiff k cA hcAk ψ ρ).mpr hρ)) (hIdx k cA hcAk)
    -- the invariants at the extension
    have hcbC : ConstsBound env cA.1.type := constsBound_of_constsResolve _ htr
    have hE' : EtaInv ⟨.ctorInfo cA.1 p.nP cA.2 :: env.consts⟩ :=
      hEtaCons env cA (List.mem_of_getElem? hcAk) hfresh hE
    have hfT' : (⟨.ctorInfo cA.1 p.nP cA.2 :: env.consts⟩ : Env md).find? p.cvT.name
        = some (.indInfo cvS caps) := Ix.Kernel.Env.find?_cons_of_fresh hfresh hfT
    have hFD' : FormerData mpC.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll :=
      hFD.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh (hcross _) hcbT mpC.base2 hacC
    have hleafT' : ∀ ψ, mpC.base2.acval p.cvT.name ψ = leafT ψ := by
      intro ψ
      rw [hacC]
      show acvalWith mp.base2.acval cA.1.name _ p.cvT.name ψ = _
      rw [acvalWith_ne hTC]
      exact hleafT ψ
    have hcons' : ConsedAt mpC.base2 p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large idxF dsF esF srcsF ctorsA (k + 1) := by
      intro i cAi hi hcAi
      rcases Nat.lt_or_ge i k with hlt | hge
      · obtain ⟨⟨hfi, hlpsi, hCDi⟩, hresi, hleaf⟩ := hcons i cAi hlt hcAi
        have hne : cAi.1.name ≠ cA.1.name := names_ne_of_nodup hnd hcAi hcAk (by omega)
        have hcbi : ConstsBound env cAi.1.type :=
          constsBound_of_constsResolve _
            (mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfi)).2.2.1
        refine ⟨⟨Ix.Kernel.Env.find?_cons_of_fresh hfresh hfi, hlpsi,
          hCDi.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh hTC hcross hcbi
            (fun e he => constsBound_of_constsResolve _ (hresi e he)) mpC.base2 hacC⟩,
          fun e he => Expr.constsResolve_mono (hresi e he), ?_⟩
        intro ψ
        rw [hacC]
        show acvalWith mp.base2.acval cA.1.name _ cAi.1.name ψ = _
        rw [acvalWith_ne hne]
        exact hleaf ψ
      · have hik : i = k := by omega
        subst hik
        obtain rfl := Option.some.inj (hcAk.symm.trans hcAi)
        refine ⟨⟨Ix.Kernel.Env.find?_cons_self (.ctorInfo cA.1 p.nP cA.2) env, hlpsC,
          hCD.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh hTC hcross hcbC
            (fun e he => constsBound_of_constsResolve _ (hidxRes e he)) mpC.base2 hacC⟩,
          fun e he => Expr.constsResolve_mono (hidxRes e he), ?_⟩
        intro ψ
        rw [hacC]
        show acvalWith mp.base2.acval cA.1.name _ cA.1.name ψ = _
        rw [acvalWith_self]
    have hpend' : PendingAt mpC.base2 p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large idxF dsF esF srcsF ctorsA (k + 1) := by
      intro i cAi hi hcAi
      obtain ⟨hfreshi, htri, hresi, hCDi⟩ := hpend i cAi (by omega) hcAi
      have hne : cA.1.name ≠ cAi.1.name := names_ne_of_nodup hnd hcAk hcAi (by omega)
      refine ⟨?_, Expr.constsResolve_mono htri, fun e he => Expr.constsResolve_mono (hresi e he),
        hCDi.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh hTC hcross
          (constsBound_of_constsResolve _ htri)
          (fun e he => constsBound_of_constsResolve _ (hresi e he)) mpC.base2 hacC⟩
      rw [Ix.Kernel.Env.find?_cons]
      split
      · next h => exact absurd h hne
      · exact hfreshi
    have hrest' : ∀ i, rest[i]? = ctorsA[k + 1 + i]? := by
      intro i
      have := hrest (i + 1)
      rwa [show k + (i + 1) = k + 1 + i from by omega] at this
    have hinv' : Inv mpC.base2 :=
      hInv mp.base2 cA _ mpC.base2 (List.mem_of_getElem? hcAk) hfresh hacC hinv
    obtain ⟨mp', h1, h2, h3, h4, h5, h6, hext'⟩ := ctorsLoopEtaJ hfr hCtors hnd hlpsT hlpsA
      hFssParams hFssBelow hiff hFssOkP hIdx Inv hInv
      caps leafT hTlawsOf EtaInv hEtaCons hEtaOther hfold rest (k + 1) _ mpC hrest'
      (by simp at hk; omega) hE' hfT' hFD'
      hleafT' hcons' hpend' hinv'
    exact ⟨mp', h1, h2, h3, h4, h5, h6,
      (ModelExt.step (c₀ := .ctorInfo cA.1 p.nP cA.2) ModelExt.refl hfresh
        (fun _ _ _ => ConsCrossAt.ofNtc (fun _ h => nomatch h)) (fun _ _ h => nomatch h)
        hacC).trans hext'⟩

/-! ## The entry laws over any leaf -/

theorem fixEntryTypingCoreL {w nP nF i : Nat} {pps ds eds : List (Nat × Nat × AnnotTerm)}
    {L R : AnnotTerm} {sorts : List Level} {ψ : LevelParam → Nat}
    (hlenDs : ds.length = nP + nF) (hlenPps : pps.length = nP) (hlenEds : eds.length = nP + 1)
    (hiff : ∀ ρ : Nat → V, Sat V (pps.map (·.2.2)).reverse ρ ↔
      Sat V ((ds.take nP).map (·.2.2)).reverse ρ)
    (hokB : ∀ ρ : Nat → V, Sat V ((ds.take nP).map (·.2.2)).reverse ρ →
      FieldsOkB w ρ ((ds.drop nP).map (·.2.2)))
    (hsorts : ∀ ρ : Nat → V, Sat V ((ds.take nP).map (·.2.2)).reverse ρ →
      ∀ j, j < nF → ∀ as : List V,
        SpineFit ρ (((ds.drop nP).map (·.2.2)).take j) as →
        interp V (consList as ρ) (((ds.drop nP).map (·.2.2)).getD j default)
          ∈ˢ (univ ((sorts.getD j .zero).eval ψ) : V))
    {used : Nat → Bool}
    (hguard : w = 0 → (sorts.getD i .zero).eval ψ = 0 ∧
      ∀ j, j < i → used j = true → (sorts.getD j .zero).eval ψ = 0)
    (hfree : ∀ j, j < i → used j = false →
      ∃ X : AnnotTerm, ((ds.drop nP).map (·.2.2)).getD i default = X.liftN 1 (i - 1 - j))
    (hi : i < nF)
    -- the family at the parameters is the one-constructor fibre
    (hlam : ∃ B, L = mkLamsAV (pps.map fun d => (w + 1, d.2.2)) B)
    (hfold : ∀ (ρ : Nat → V) (ts : List V), SpineFit ρ (pps.map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ L)
        = sumSet w (sumFibre w (consList ts ρ) [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]))
    (hres : ∀ ρ : Nat → V,
      ρ 0 ∈ˢ sumSet w (sumFibre w (fun j => ρ (j + 1)) [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]) →
      Sat V ((ds.take nP).map (·.2.2)).reverse (fun j => ρ (j + 1)) →
      interp V ρ R
        = interp V (consList (projList i (dropS 1 (ρ 0))) (fun j => ρ (j + 1)))
            (((ds.drop nP).map (·.2.2)).getD i default))
    (hokR : ∀ ρ : Nat → V,
      ρ 0 ∈ˢ sumSet w (sumFibre w (fun j => ρ (j + 1)) [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]) →
      Sat V ((ds.take nP).map (·.2.2)).reverse (fun j => ρ (j + 1)) →
      WellDenotedV V ρ R) :
    ∀ (ρ : Nat → V) (vs : List AnnotTerm) (x rest : AnnotTerm),
      vs.length = nP →
      WellDenotedV V ρ (AnnotTerm.mkAppN L vs) →
      WellDenotedV V ρ x →
      interp V ρ x ∈ˢ interp V ρ
        (AnnotTerm.mkAppN L vs) →
      Ix.Kernel.Model.AnnotTerm.peelPis (mkPisAV eds R) (vs ++ [x]) = some rest →
      WellDenotedV V ρ (projAV (i + 1) x) ∧ WellDenotedV V ρ rest ∧
        interp V ρ (projAV (i + 1) x) ∈ˢ interp V ρ rest := by
  obtain ⟨B, hB⟩ := hlam
  intro ρ vs x rest hlenVs hokApp hokx hmem hpeel
  have hlenFs : (((ds.drop nP).map (·.2.2))).length = nF := by simp [hlenDs]
  -- the parameter fit
  have hsp : SpineFit ρ (pps.map (·.2.2)) (vs.map (interp V ρ)) := by
    have h := spineFit_of_wellDenotedV_mkAppN_lam (lds := pps.map fun d => (w + 1, d.2.2))
      (b := B) (σ := ρ)
      (fun d hd => by obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd; exact Nat.succ_ne_zero w)
      hokApp (by rw [hB]) (by simp [hlenVs, hlenPps])
    simpa [List.map_map, Function.comp_def] using h
  have hlenAs : (vs.map (interp V ρ)).length = nP := by simp [hlenVs]
  -- the member of the fibre
  have hx : interp V ρ x ∈ˢ sumSet w
      (sumFibre w (consList (vs.map (interp V ρ)) ρ) [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]) := by
    rw [interp_mkAppN_foldl, hfold ρ _ hsp] at hmem
    exact hmem
  -- the constructor's parameter frame
  have hspC : SpineFit ρ ((ds.take nP).map (·.2.2)) (vs.map (interp V ρ)) :=
    (spineFit_iff_of_sat_iff (by simp [hlenPps, hlenDs]) hiff ρ _ (by simp [hlenVs, hlenPps])).mp hsp
  have hsatC : Sat V ((ds.take nP).map (·.2.2)).reverse (consList (vs.map (interp V ρ)) ρ) := by
    have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hspC
    rwa [List.append_nil] at this
  -- the frame at the subject's chain
  have hchain : chain V ρ (vs ++ [x]) = cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ) := by
    unfold chain
    rw [consN_eq_consList, List.map_append, consList_append]
    rfl
  have hframeX : (cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ)) 0 ∈ˢ sumSet w
      (sumFibre w (fun j => (cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ)) (j + 1))
        [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]) := hx
  have hframeS : Sat V ((ds.take nP).map (·.2.2)).reverse
      (fun j => (cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ)) (j + 1)) := hsatC
  -- the residual
  have hrest : rest = Ix.Kernel.Model.AnnotTerm.instSeq (vs ++ [x]) nP R := by
    have h := peelPis_of_piTeleAV (nP + 1) (by rw [← hlenEds]; exact piTeleAV_mkPisAV eds R)
      (ws := vs ++ [x]) (by simp [hlenVs])
    rw [hpeel] at h
    have := Option.some.inj h
    rwa [Nat.add_sub_cancel] at this
  have hlen' : Ix.Kernel.Model.AnnotTerm.instSeq (vs ++ [x]) nP R
      = Ix.Kernel.Model.AnnotTerm.instSeq (vs ++ [x]) ((vs ++ [x]).length - 1) R := by
    simp [hlenVs]
  have hinterpRest : interp V ρ rest
      = interp V (consList (projList i (dropS 1 (interp V ρ x))) (consList (vs.map (interp V ρ)) ρ))
          (((ds.drop nP).map (·.2.2)).getD i default) := by
    rw [hrest, hlen', interp_instSeq, hchain, hres _ hframeX hframeS]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the projection's grading
    exact ⟨wellDenoted_projAV_succ_fibre (fun hw => hokB _ hsatC) hokx.1 hx (by rw [hlenFs]; exact hi),
      projAV_validV hokx.2⟩
  · -- the residual's grading
    rw [hrest, hlen']
    refine wellDenotedV_instSeq _ ?_ ?_
    · intro w' hw'
      rcases List.mem_append.mp hw' with h | h
      · exact WellDenotedV_mkAppN_args vs hokApp w' h
      · rw [List.mem_singleton] at h; subst h; exact hokx
    · rw [hchain]; exact hokR _ hframeX hframeS
  · -- the membership
    rw [hinterpRest, projAV_interp]
    by_cases hw : w = 0
    · -- squash: the point in the proof field at the point prefix,
      -- which agrees with a fitting prefix at every used slot
      subst hw
      obtain ⟨hpt, as', hspAs⟩ := fixFibre_zero_elim hx
      obtain ⟨hpre, hnext⟩ := spineFit_prefix_next hspAs (by rw [hlenFs]; exact hi)
      have hz := hsorts _ hsatC i hi _ hpre
      rw [(hguard rfl).1] at hz
      have hval := mem_univ_zero hz hnext
      rw [hval] at hnext
      rw [hpt, projS_pt, dropS_pt, projList_pt]
      have hlenTake : (as'.take i).length = i := spineFit_take_length hspAs (by rw [hlenFs]; omega)
      rw [interp_congr_lifts i
        (free_of_diff hlenDs hi (hsorts _ hsatC) (hguard rfl).2 hfree hspAs)
        (consList_prefix_agree hlenTake _).2]
      exact hnext
    · -- graph: the tower's projection membership below the tag
      obtain ⟨fs, heq, -, hmem'⟩ := fixFibre_elim hw hx
      rw [heq, projS_succ_inj, dropS_one_inj]
      have h := projS_mem_teleOfFields (fun h0 => absurd h0 hw) hmem' (i := i)
        (by rw [List.length_append, List.length_singleton, hlenFs]; omega)
      rw [List.getElem_append_left (by rw [hlenFs]; exact hi)] at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenFs]; exact hi)]
      exact h

theorem fixEntryEtaCoreL {w nP nF : Nat} {pps ds : List (Nat × Nat × AnnotTerm)}
    {L : AnnotTerm} {ρ : Nat → V}
    (hlenDs : ds.length = nP + nF) (hlenPps : pps.length = nP)
    (hiff : ∀ ρ : Nat → V, Sat V (pps.map (·.2.2)).reverse ρ ↔
      Sat V ((ds.take nP).map (·.2.2)).reverse ρ)
    (hokB : ∀ ρ : Nat → V, Sat V ((ds.take nP).map (·.2.2)).reverse ρ →
      FieldsOkB w ρ ((ds.drop nP).map (·.2.2)))
    (hfold : ∀ (ρ : Nat → V) (ts : List V), SpineFit ρ (pps.map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ L)
        = sumSet w (sumFibre w (consList ts ρ) [((ds.drop nP).map (·.2.2)) ++ [idxEqAV []]]))
    (ts : List V) (x : V) (hlen : ts.length = nP)
    (hsp : SpineFit ρ (pps.map (·.2.2)) ts)
    (hx : x ∈ˢ ts.foldl SetTheory.app (interp V ρ L)) :
    x = (ts ++ (List.range nF).map fun j => projS (j + 1) x).foldl SetTheory.app
      (interp V ρ (sumMkAV w 0 ds ((ds.drop nP).map (·.2.2))
        (uChains [(ds.drop nP).map (·.2.2)]))) := by
  rw [hfold ρ ts hsp] at hx
  have hlenFs : (((ds.drop nP).map (·.2.2))).length = nF := by simp [hlenDs]
  by_cases hw : w = 0
  · subst hw
    obtain ⟨hpt, -⟩ := fixFibre_zero_elim hx
    rw [hpt, sumMkAV_zero, foldl_app_pt]
  · obtain ⟨fs, heq, hspF, -⟩ := fixFibre_elim hw hx
    have hlenF : fs.length = nF := by rw [hspF.length_eq, hlenFs]
    have hsp₁ : SpineFit ρ ((ds.take nP).map (·.2.2)) ts :=
      (spineFit_iff_of_sat_iff (by simp [hlenPps, hlenDs]) hiff ρ ts (by simp [hlen, hlenPps])).mp hsp
    have hsat : Sat V ((ds.take nP).map (·.2.2)).reverse (consList ts ρ) := by
      have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hsp₁
      rwa [List.append_nil] at this
    have hokU : SumFieldsOkB w (consList ts ρ) (uChains [(ds.drop nP).map (·.2.2)]) := by
      intro Fs' hFs'
      simp only [uChains, List.map_cons, List.map_nil, List.mem_singleton] at hFs'
      subst hFs'
      exact FieldsOkB_append_idxEq (hokB _ hsat) fun _ _ e he => absurd he List.not_mem_nil
    have hfold' := sumMkAV_fold (pds := ds.take nP) (fds := ds.drop nP) (j := 0) hw hsp₁ hspF
      hokU rfl
    rw [List.take_append_drop] at hfold'
    -- the projections past the tag are the tuple's fields
    have hprojs : ((List.range nF).map fun j => projS (j + 1) x) = fs := by
      rw [heq]
      have h1 : ((List.range nF).map fun j => projS (j + 1) (inj 0 (mkTower (fs ++ [pt]))))
          = (List.range nF).map fun j => projS j (mkTower (fs ++ [pt])) :=
        List.map_congr_left fun j _ => projS_succ_inj j 0 _
      rw [h1, ← projList_eq_map_range, ← hlenF, projList_mkTower_take (Nat.le_refl _),
        List.take_length]
    rw [hprojs, hfold', heq]

set_option maxHeartbeats 3200000 in
/-- **The P step at a block member's projection table**, over any former leaf `L`. -/
theorem stageFixTableL (mp : EnvModelM V μ env)
    {T : Key md} {lps : List LevelParam} {nP : Nat} {resSort : Level} {isProp : Bool}
    {cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    {envOut : Env md} {caps : IndCaps md}
    (hTbl : Ix.Kernel.checkStructProjTable (m := Ix.Kernel.CheckM md) T cvCa.name
      lps nP nF resSort
      (Ix.Kernel.structProjGuards cvCa.type nP nF sorts) 1 cvCa env = .ok envOut)
    (hfT : env.find? T = some (.indInfo cvTa caps))
    (hcaps : caps.eta = true → (Level.isEquiv resSort .zero == some true) = false ∧
      caps.etaCtor = some cvCa.name ∧ caps.etaParams = nP ∧ caps.etaFields = nF)
    (hlpsT : cvTa.levelParams = lps)
    (hfC : env.find? cvCa.name = some (.ctorInfo cvCa nP nF))
    (hlpsC : cvCa.levelParams = lps)
    (hstripC : (cvCa.type.stripPis (nP + nF)).isSome = true)
    (hresultC : ∃ bs, cvCa.type.stripPis (nP + nF) = some (bs,
      Expr.mkAppN (.const T (lps.map .param))
        ((List.range nP).map fun k => .bvar (nF + nP - 1 - k))))
    (hsortT : ∃ bs, cvTa.type.stripPis nP = some (bs, .sort resSort))
    (hProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hTshape : T.isProjFnShape = false)
    (hCshape : cvCa.name.isProjFnShape = false)
    (hresT : Ix.Kernel.reservedBasisNames.contains T = false)
    (hresC : Ix.Kernel.reservedBasisNames.contains cvCa.name = false)
    (hnp : ∀ j, NoProjEnv env T j)
    {pps ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)} {Es : (LevelParam → Nat) → List AnnotTerm}
    (hFD : FormerData mp.base2 cvTa nP resSort pps)
    (hCDread : ∀ ψ, denoteMeta mp.base2.acval env ψ 0 cvCa.type
      = some (mkPisAV (ds ψ) (ctorBodyAVI mp.base2 T nP nF ψ (Es ψ))))
    (hCDlen : ∀ ψ, (ds ψ).length = nP + nF)
    (hCDbelow : ∀ ψ, DomsBelow 0 (ds ψ))
    (hleq : ∀ k, k < nF → isProp = false → ∀ φ : LevelParam → Nat,
        Level.eval φ (sorts.getD k .zero) ≤ Level.eval φ resSort)
    {L : (LevelParam → Nat) → AnnotTerm}
    (hleafT : ∀ ψ, mp.base2.acval T ψ = L ψ)
    (hleafC : ∀ ψ, mp.base2.acval cvCa.name ψ
      = sumMkAV (resSort.eval ψ) 0 (ds ψ) (((ds ψ).drop nP).map (·.2.2))
          (uChains [((ds ψ).drop nP).map (·.2.2)]))
    (hlam : ∀ ψ, ∃ B, L ψ = mkLamsAV ((pps ψ).map fun d => (resSort.eval ψ + 1, d.2.2)) B)
    (hfold : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
      SpineFit ρ ((pps ψ).map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ (L ψ))
        = sumSet (resSort.eval ψ) (sumFibre (resSort.eval ψ) (consList ts ρ)
            [((ds ψ).drop nP).map (·.2.2) ++ [idxEqAV []]]))
    (hiff : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V ((pps ψ).map (·.2.2)).reverse ρ ↔
        Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ)
    (hfields : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        FieldsOkB (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)) ∧
        FieldsValid ρ (((ds ψ).drop nP).map (·.2.2)))
    (hboundP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        isProp = false → FieldsBound (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)))
    (hsortsF : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        ∀ j, j < nF → ∀ as : List V,
          SpineFit ρ ((((ds ψ).drop nP).map (·.2.2)).take j) as →
          interp V (consList as ρ) ((((ds ψ).drop nP).map (·.2.2)).getD j default)
            ∈ˢ (univ ((sorts.getD j .zero).eval ψ) : V)) :
    ∃ (tbl : ProjTable md) (mp' : EnvModelM V μ envOut),
      envOut = ⟨.projInfo tbl :: env.consts⟩ ∧ tbl.structName = T ∧
      env.find? (ConstantInfo.projInfo tbl).name = none ∧
      mp'.base2.acval = acvalWith mp.base2.acval (ConstantInfo.projInfo tbl).name
        (fun _ => .sort 0) ∧
      ((∀ (cv : ConstantVal md) (v : Expr md), ConstantInfo.thmInfo cv v ∈ env.consts →
        ∀ i, Expr.NoProjAt T i v) → ModelExt mp mp') := by
  have hwf' : Ix.Kernel.EnvWF envOut := Ix.Kernel.direct_table_wf mp.base2.wf hTbl
  obtain ⟨bodies, hbodies, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
  let tbl : ProjTable md := ⟨T, lps, nP, cvCa.name, nF, resSort,
    bodies, Ix.Kernel.structProjGuards cvCa.type nP nF sorts, 1⟩
  -- the field-chain facts, in the frames' spelling
  have hbound : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ → resSort.eval ψ ≠ 0 →
      FieldsBound (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)) := by
    intro ψ ρ hρ hw
    cases hp : isProp
    · exact hboundP ψ ρ hρ hp
    · exfalso
      apply hw
      rw [hp] at hProp
      exact Level.isEquiv_sound (beq_iff_eq.mp hProp.symm) ψ
  have hokB : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
      FieldsOkB (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)) :=
    fun ψ ρ h => (hfields ψ ρ h).1
  -- the guards' content: the official join over the used earlier slots
  have hguardSem : ∀ k, k < nF → ∀ ψ : LevelParam → Nat,
      ((Ix.Kernel.structProjGuards cvCa.type nP nF sorts).getD k .zero).eval ψ = 0 →
      (sorts.getD k .zero).eval ψ = 0 ∧
      ∀ j, j < k → Ix.Kernel.structUsedLater cvCa.type nP j = true →
        (sorts.getD j .zero).eval ψ = 0 := by
    intro k hk ψ h0
    rw [Ix.Kernel.structProjGuards_getD _ _ _ _ hk,
      eval_foldl_max_if_zero_iff ψ (Ix.Kernel.structUsedLater cvCa.type nP)
        (fun j => sorts.getD j .zero)] at h0
    exact ⟨h0.1, fun j hj hu => h0.2 j (List.mem_range.mpr hj) hu⟩
  have hguardOf : ∀ k, k < nF → ∀ ψ : LevelParam → Nat,
      (∀ j, j ≤ k → (sorts.getD j .zero).eval ψ = 0) →
      ((Ix.Kernel.structProjGuards cvCa.type nP nF sorts).getD k .zero).eval ψ = 0 := by
    intro k hk ψ hall
    rw [Ix.Kernel.structProjGuards_getD _ _ _ _ hk,
      eval_foldl_max_if_zero_iff ψ (Ix.Kernel.structUsedLater cvCa.type nP)
        (fun j => sorts.getD j .zero)]
    exact ⟨hall k (Nat.le_refl _), fun j hj _ => hall j (Nat.le_of_lt (List.mem_range.mp hj))⟩
  have hO5 : ∀ k, k < nF → (Level.isEquiv resSort .zero == some true) = false →
      ∀ ψ : LevelParam → Nat, resSort.eval ψ = 0 →
      ((Ix.Kernel.structProjGuards cvCa.type nP nF sorts).getD k .zero).eval ψ = 0 := by
    intro k hk hne ψ h0
    refine hguardOf k hk ψ fun j hj => ?_
    have := hleq j (by omega) (by rw [hProp]; exact hne) ψ
    omega
  -- the constructor type's scoping
  obtain ⟨hCf, -, -, hCb, -⟩ := mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC)
  simp only [ConstantInfo.toConstantVal] at hCf hCb
  -- the unused earlier fields are free in the projected field's type
  obtain ⟨fvsA, oA, hopAll⟩ := openPisAtFvars_of_stripPis_isSome (nP + nF) 0 hstripC
  have hlenA : fvsA.length = nP + nF := openPisAtFvars_length _ hopAll
  have hfree : ∀ (ψ : LevelParam → Nat) (k : Nat), k < nF → ∀ (j : Nat), j < k →
      Ix.Kernel.structUsedLater cvCa.type nP j = false →
      ∃ X : AnnotTerm, (((ds ψ).drop nP).map (·.2.2)).getD k default = X.liftN 1 (k - 1 - j) := by
    intro ψ k hk j hj hun
    have hsome : (cvCa.type.stripPis (nP + j + 1)).isSome = true :=
      Ix.Kernel.stripPis_isSome_of_le (by omega) hstripC
    obtain ⟨⟨bs, rest⟩, hst⟩ := Option.isSome_iff_exists.mp hsome
    have hrest : rest.hasLooseBVar 0 = false := by
      unfold Ix.Kernel.structUsedLater at hun
      rw [hst] at hun
      have hun' : rest.hasLooseBVarB 0 = false := hun
      rw [Ix.Kernel.Expr.hasLooseBVarB_eq] at hun'
      exact hun'
    obtain ⟨hleavesK, -⟩ := openPisAtFvars_leaf_free (nP + nF) (nP + j) hopAll (by omega)
      hst hrest (by
        intro l hl
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hCf] at hl
        exact absurd hl List.not_mem_nil)
    obtain ⟨pps', b, hstA, -, -, hbind⟩ := denoteMeta_openPis (nP + nF) hopAll (hCDread ψ)
    have hppsEq : pps' = ds ψ := by
      have h2 := stripPisAV_mkPisAV (ds ψ) (ctorBodyAVI mp.base2 T nP nF ψ (Es ψ))
      rw [hCDlen ψ] at h2
      exact (Prod.mk.inj (Option.some.inj (hstA.symm.trans h2))).1
    obtain ⟨x, hx⟩ : ∃ x, fvsA[nP + k]? = some x :=
      ⟨fvsA[nP + k]'(by rw [hlenA]; omega), List.getElem?_eq_getElem (by rw [hlenA]; omega)⟩
    obtain ⟨q, hq, -, hqread⟩ := hbind (nP + k) x hx
    rw [hppsEq] at hq
    have hW : Expr.WScoped (0 + (nP + k)) (Expr.fvarTypeD x) :=
      openPisAtFvars_typeWScoped (nP + nF) hopAll (Expr.WScoped.of_not_hasFvar hCf) _ x hx
    have hleaf : ∀ l ∈ (Expr.fvarTypeD x).fvarLeaves, l.1 ≠ nP + j := by
      intro l hl
      have hsub : l ∈ x.fvarLeaves := by
        cases x with
        | fvar idx ty =>
          simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
          exact List.mem_cons_of_mem _ hl
        | _ => exact hl
      have := hleavesK (nP + k) (by omega) x hx l hsub
      simpa using this
    obtain ⟨X, hX⟩ := denoteMeta_liftN_of_leaf_free mp.base2 (0 + (nP + k)) (Expr.fvarTypeD x) hW
      (q := nP + j) (by omega) (by intro l hl; exact hleaf l hl) hqread
    refine ⟨X, ?_⟩
    have hFk : (((ds ψ).drop nP).map (·.2.2)).getD k default = q.2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, hq]
      rfl
    rw [hFk, hX, show 0 + (nP + k) - 1 - (nP + j) = k - 1 - j from by omega]
  -- names
  have hneT : T ≠ projTableName T := by
    intro h
    have := projTableName_isProjFnShape T
    rw [← h, hTshape] at this
    exact nomatch this
  have hneC : cvCa.name ≠ projTableName T := by
    intro h
    have := projTableName_isProjFnShape T
    rw [← h, hCshape] at this
    exact nomatch this
  have hnres : Ix.Kernel.reservedBasisNames.contains (projTableName T) = false :=
    Ix.Kernel.reservedBasisNames_contains_auxKey _ .projTable
  -- the crossings
  have hcrossT : ConsCrossAt (.projInfo tbl) cvTa.type := by
    intro t2 he' j
    cases he'
    exact (hnp j).type _ (Ix.Kernel.Semantics.Env.find?_mem hfT)
  have hcrossC : ConsCrossAt (.projInfo tbl) cvCa.type := by
    intro t2 he' j
    cases he'
    exact (hnp j).type _ (Ix.Kernel.Semantics.Env.find?_mem hfC)
  have hcbT : ConstsBound env cvTa.type :=
    constsBound_of_constsResolve _ (mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfT)).2.2.1
  have hcbC : ConstsBound env cvCa.type :=
    constsBound_of_constsResolve _ (mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC)).2.2.1
  -- the lookups at the extension
  have hfT₂ : (⟨.projInfo tbl :: env.consts⟩ : Env md).find? T
      = some (.indInfo cvTa caps) := by
    rw [Ix.Kernel.Env.find?_cons, if_neg (fun h => hneT h.symm)]
    exact hfT
  have hfC₂ : (⟨.projInfo tbl :: env.consts⟩ : Env md).find? cvCa.name
      = some (.ctorInfo cvCa nP nF) := by
    rw [Ix.Kernel.Env.find?_cons, if_neg (fun h => hneC h.symm)]
    exact hfC
  have hfTbl₂ : (⟨.projInfo tbl :: env.consts⟩ : Env md).find? (projTableName T)
      = some (.projInfo tbl) := Ix.Kernel.Env.find?_cons_self _ _
  have hprev₂ : ∀ j, j < nF →
      ∃ entry, (⟨.projInfo tbl :: env.consts⟩ : Env md).findProj? T j
        = some entry :=
    fun j hj => ⟨tbl.entry j, Ix.Kernel.Env.findProj?_of_table hfTbl₂ hj⟩
  -- the head data at every field
  have hhead : ∀ i, i < nF → Ix.Kernel.TowerHead ⟨.projInfo tbl :: env.consts⟩ (tbl.entry i) :=
    fun i hi => ⟨hresT, hresC, hi, ⟨cvTa, caps, hfT₂, hlpsT, hsortT⟩,
      ⟨cvCa, hfC₂, hlpsC, hresultC⟩, Or.inl (Nat.le_refl 1)⟩
  suffices hlaw : ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env.consts⟩,
      m₂.acval = acvalWith mp.base2.acval (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
      ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
        TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i) by
    obtain ⟨mp', hac'⟩ :=
      declStep_preserves_of_tower_cons mp (tbl := tbl) hfresh hnres hwf' hnp hhead hlaw
    refine ⟨tbl, mp', rfl, rfl, hfresh, hac', fun hthm => ModelExt.step (c₀ := .projInfo tbl) ModelExt.refl hfresh ?_
      (fun _ _ h => nomatch h) hac'⟩
    intro cv v hm tbl' heq i
    obtain rfl : tbl = tbl' := ConstantInfo.projInfo.inj heq
    exact hthm cv v hm i
  -- the fields' laws
  intro m₂ hac φ i hi
  replace hi : i < nF := hi
  have hacT : ∀ ψ, m₂.acval T ψ = mp.base2.acval T ψ := by
    intro ψ
    rw [hac]
    show acvalWith mp.base2.acval (projTableName T) _ T ψ = _
    rw [acvalWith_ne hneT]
  have hacC : ∀ ψ, m₂.acval cvCa.name ψ = mp.base2.acval cvCa.name ψ := by
    intro ψ
    rw [hac]
    show acvalWith mp.base2.acval (projTableName T) _ cvCa.name ψ = _
    rw [acvalWith_ne hneC]
  have hFD₂ : FormerData m₂ cvTa nP resSort pps :=
    hFD.cross (c₀ := .projInfo tbl) hfresh hcrossT hcbT m₂ hac
  -- the constructor type's reading at the extension
  have hCDread₂ : ∀ ψ, denoteMeta m₂.acval ⟨.projInfo tbl :: env.consts⟩ ψ 0 cvCa.type
      = some (mkPisAV (ds ψ) (ctorBodyAVI m₂ T nP nF ψ (Es ψ))) := by
    intro ψ
    have hbody : ctorBodyAVI m₂ T nP nF ψ (Es ψ)
        = ctorBodyAVI mp.base2 T nP nF ψ (Es ψ) := by
      unfold ctorBodyAVI; rw [hacT]
    rw [hbody, hac]
    exact denoteMeta_cons_mono hfresh hcrossC ψ 0 hcbC (hCDread ψ)
  -- the body, opened at the variables
  obtain ⟨cds, bodyB, mbB, hcf⟩ :=
    Ix.Kernel.structProjBody_open hbodies hstripC hCb hi
  refine ⟨rfl, rfl, hi, ⟨cvTa, caps, hfT₂, hlpsT, fun he =>
      let ⟨h1, h2, h3, h4⟩ := hcaps he; ⟨h1, h2, h3, h4, Nat.le_refl 1⟩⟩,
    hO5 i hi, cvCa, hfC₂, hlpsC, ?_, ?_⟩
  · -- the per-instantiation laws
    intro us _
    -- the subject's frame: a member of the one-constructor fibre of
    -- the tagged union (offset 1)
    obtain ⟨fdomA, hfdA, hokFd, hresFd⟩ := bodyFrames m₂ (off := 1) (hoff := Nat.le_refl 1) hcf hCf hCb
      (fun j hj => by
        obtain ⟨entry, hfe⟩ := hprev₂ j (by omega)
        refine ⟨entry, hfe, ?_⟩
        obtain ⟨tbl', hf', -, rfl⟩ := Ix.Kernel.Env.findProj?_some hfe
        obtain rfl : tbl = tbl' := ConstantInfo.projInfo.inj (Option.some.inj (hfTbl₂.symm.trans hf'))
        rfl) hi
      (hCDlen (Level.substFn φ lps us))
      (hCDbelow (Level.substFn φ lps us))
      (hCDread₂ (Level.substFn φ lps us))
      (fun ρ h => hfields _ ρ h) (hsortsF _)
      (used := Ix.Kernel.structUsedLater cvCa.type nP) (hfree _ i hi)
      (fun ρ => ρ 0 ∈ˢ sumSet (resSort.eval (Level.substFn φ lps us))
        (sumFibre (resSort.eval (Level.substFn φ lps us)) (fun j => ρ (j + 1))
          [((ds (Level.substFn φ lps us)).drop nP).map (·.2.2) ++ [idxEqAV []]]))
      (fun ρ hx _ hw => by
        rw [hw] at hx
        exact fixFibre_zero_elim hx)
      (fun ρ hx _ hw => by
        obtain ⟨fs, heq, hsp, -⟩ := fixFibre_elim hw hx
        have hlenF : fs.length = nF := by
          rw [hsp.length_eq, List.length_map, List.length_drop, hCDlen, Nat.add_sub_cancel_left]
        rw [heq, dropS_one_inj, ← hlenF, projList_mkTower_take (Nat.le_refl _), List.take_length]
        exact hsp)
      (fun ρ hx hsat j hj => by
        refine wellDenoted_projAV_succ_fibre (fun _ => hokB _ _ hsat) trivial ?_ ?_
        · rw [interp_bvar]; exact hx
        · rw [List.length_map, List.length_drop, hCDlen, Nat.add_sub_cancel_left]; exact hj)
    have hread : denoteMeta m₂.acval ⟨.projInfo tbl :: env.consts⟩ φ 0
        (Ix.Kernel.projTele ((tbl.entry i).numParams + 1)
          ((tbl.entry i).body.instantiateLevelParams (tbl.entry i).levelParams us))
        = some (mkPisAV (List.replicate (nP + 1) (0, 1, .sort 0)) fdomA) := by
      show denoteMeta m₂.acval _ φ 0 (Ix.Kernel.projTele (nP + 1)
        ((bodies.getD i default).instantiateLevelParams lps us)) = _
      rw [← Ix.Kernel.projTele_instantiateLevelParams,
        denotePInstLevels m₂ φ lps us 0]
      exact denoteMeta_projTele_zero hfdA
    refine ⟨⟨_, hread, ?_⟩, ?_⟩
    · -- (A)
      intro hguardAt ρ vs x rest hlenVs hokApp hokx hmem hpeel
      have hguard' : resSort.eval (Level.substFn φ lps us) = 0 →
          (sorts.getD i .zero).eval (Level.substFn φ lps us) = 0 ∧
          ∀ j, j < i → Ix.Kernel.structUsedLater cvCa.type nP j = true →
            (sorts.getD j .zero).eval (Level.substFn φ lps us) = 0 :=
        fun h0 => hguardSem i hi _ (hguardAt h0)
      have hacT' : m₂.acval tbl.structName (Level.substFn φ (tbl.entry i).levelParams us)
          = L (Level.substFn φ lps us) := by
        show m₂.acval T (Level.substFn φ lps us) = _
        rw [hacT, hleafT]
      rw [hacT'] at hokApp hmem
      rw [projNodeAV_of_le_one (Nat.le_refl 1)]
      exact fixEntryTypingCoreL (hCDlen _) (hFD.len _) (by simp) (hiff _) (hokB _)
        (hsortsF _) (used := Ix.Kernel.structUsedLater cvCa.type nP) hguard' (hfree _ i hi) hi
        (hlam _) (hfold _) hresFd (hokFd (fun h0 => (hguard' h0).2)) ρ vs x rest hlenVs hokApp hokx hmem
        hpeel
    · -- (B): the constructor type's reading at the instantiation,
      -- then the two regimes
      refine ⟨mkPisAV (ds (Level.substFn φ lps us))
        (ctorBodyAVI m₂ T nP nF (Level.substFn φ lps us)
          (Es (Level.substFn φ lps us))), ?_, ?_⟩
      · rw [denotePInstLevels m₂ φ cvCa.levelParams us 0 cvCa.type, hlpsC]
        exact hCDread₂ _
      · intro hguardAt ρ ys rest hlen hok hfit
        have hacC' : m₂.acval (tbl.entry i).ctor (Level.substFn φ (tbl.entry i).levelParams us)
            = sumMkAV (resSort.eval (Level.substFn φ lps us)) 0
              (ds (Level.substFn φ lps us))
              (((ds (Level.substFn φ lps us)).drop nP).map (·.2.2))
              (uChains [((ds (Level.substFn φ lps us)).drop nP).map (·.2.2)]) := by
          show m₂.acval cvCa.name (Level.substFn φ lps us) = _
          rw [hacC, hleafC]
        rw [hacC'] at hok ⊢
        rw [projNodeAV_of_le_one (Nat.le_refl 1)]
        show interp V ρ (projAV (i + 1) _) = _
        by_cases hw : resSort.eval (Level.substFn φ lps us) = 0
        · -- squash: the certified fit pins the selected field to a
          -- proposition's domain
          have hsp : SpineFit ρ ((ds (Level.substFn φ lps us)).map (·.2.2))
              (ys.map (interp V ρ)) :=
            spineFit_of_teleFit (by simp only [List.length_map, hlen, hCDlen]; rfl) hfit
          rw [hw]
          exact fixEntryIotaCoreZero (hCDlen _) hi (hsortsF _)
            (hguardSem i hi _ (hguardAt hw)).1 ys hlen hsp
        · -- graph: the grading's slot chain
          exact fixEntryIotaCore hw (hCDlen _) hi (hokB _) ys hlen hok
  · -- (C)
    intro _ cvT capsT hf us _
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfT₂.symm.trans hf))
    refine ⟨mkPisAV (pps (Level.substFn φ lps us))
      (.sort (resSort.eval (Level.substFn φ lps us))), ?_, hFD.okTy _, ?_⟩
    · rw [denotePInstLevels m₂ φ cvTa.levelParams us 0 cvTa.type, hlpsT]
      exact hFD₂.read _
    · intro ρ ts rest x hlents hfit hmem
      have hsp := spineFit_of_teleFit (by rw [hFD.len]; exact hlents) hfit
      have hacT' : m₂.acval tbl.structName (Level.substFn φ (tbl.entry i).levelParams us)
          = L (Level.substFn φ lps us) := by
        show m₂.acval T (Level.substFn φ lps us) = _
        rw [hacT, hleafT]
      have hacC' : m₂.acval (tbl.entry i).ctor (Level.substFn φ (tbl.entry i).levelParams us)
          = sumMkAV (resSort.eval (Level.substFn φ lps us)) 0
            (ds (Level.substFn φ lps us))
            (((ds (Level.substFn φ lps us)).drop nP).map (·.2.2))
            (uChains [((ds (Level.substFn φ lps us)).drop nP).map (·.2.2)]) := by
        show m₂.acval cvCa.name (Level.substFn φ lps us) = _
        rw [hacC, hleafC]
      rw [hacT'] at hmem
      rw [hacC']
      show x = (ts ++ (List.range nF).map fun j => projS (j + 1) x).foldl SetTheory.app _
      exact fixEntryEtaCoreL (hCDlen _) (hFD.len _) (hiff _) (hokB _) (hfold _) ts x hlents hsp hmem

/-- **The P step at a block member's projection table at the member's own
sort**: the table records the sort `s` the member's former is written at,
which agrees with the block's sort `resSort` at every valuation and in its
zero test; the family is read at `resSort`. -/
theorem stageFixTableS (mp : EnvModelM V μ env)
    {T : Key md} {lps : List LevelParam} {nP : Nat} {s resSort : Level} {isProp : Bool}
    {cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    {envOut : Env md} {caps : IndCaps md}
    (hTbl : Ix.Kernel.checkStructProjTable (m := Ix.Kernel.CheckM md) T cvCa.name
      lps nP nF s
      (Ix.Kernel.structProjGuards cvCa.type nP nF sorts) 1 cvCa env = .ok envOut)
    (hsEq : ∀ φ : LevelParam → Nat, s.eval φ = resSort.eval φ)
    (hzero : (Level.isEquiv s .zero == some true) = (Level.isEquiv resSort .zero == some true))
    (hfT : env.find? T = some (.indInfo cvTa caps))
    (hcaps : caps.eta = true → (Level.isEquiv resSort .zero == some true) = false ∧
      caps.etaCtor = some cvCa.name ∧ caps.etaParams = nP ∧ caps.etaFields = nF)
    (hlpsT : cvTa.levelParams = lps)
    (hfC : env.find? cvCa.name = some (.ctorInfo cvCa nP nF))
    (hlpsC : cvCa.levelParams = lps)
    (hstripC : (cvCa.type.stripPis (nP + nF)).isSome = true)
    (hresultC : ∃ bs, cvCa.type.stripPis (nP + nF) = some (bs,
      Expr.mkAppN (.const T (lps.map .param))
        ((List.range nP).map fun k => .bvar (nF + nP - 1 - k))))
    (hsortT : ∃ bs, cvTa.type.stripPis nP = some (bs, .sort s))
    (hProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hTshape : T.isProjFnShape = false)
    (hCshape : cvCa.name.isProjFnShape = false)
    (hresT : Ix.Kernel.reservedBasisNames.contains T = false)
    (hresC : Ix.Kernel.reservedBasisNames.contains cvCa.name = false)
    (hnp : ∀ j, NoProjEnv env T j)
    {pps ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)} {Es : (LevelParam → Nat) → List AnnotTerm}
    (hFD : FormerData mp.base2 cvTa nP resSort pps)
    (hCDread : ∀ ψ, denoteMeta mp.base2.acval env ψ 0 cvCa.type
      = some (mkPisAV (ds ψ) (ctorBodyAVI mp.base2 T nP nF ψ (Es ψ))))
    (hCDlen : ∀ ψ, (ds ψ).length = nP + nF)
    (hCDbelow : ∀ ψ, DomsBelow 0 (ds ψ))
    (hleq : ∀ k, k < nF → isProp = false → ∀ φ : LevelParam → Nat,
        Level.eval φ (sorts.getD k .zero) ≤ Level.eval φ resSort)
    {L : (LevelParam → Nat) → AnnotTerm}
    (hleafT : ∀ ψ, mp.base2.acval T ψ = L ψ)
    (hleafC : ∀ ψ, mp.base2.acval cvCa.name ψ
      = sumMkAV (resSort.eval ψ) 0 (ds ψ) (((ds ψ).drop nP).map (·.2.2))
          (uChains [((ds ψ).drop nP).map (·.2.2)]))
    (hlam : ∀ ψ, ∃ B, L ψ = mkLamsAV ((pps ψ).map fun d => (resSort.eval ψ + 1, d.2.2)) B)
    (hfold : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
      SpineFit ρ ((pps ψ).map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ (L ψ))
        = sumSet (resSort.eval ψ) (sumFibre (resSort.eval ψ) (consList ts ρ)
            [((ds ψ).drop nP).map (·.2.2) ++ [idxEqAV []]]))
    (hiff : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V ((pps ψ).map (·.2.2)).reverse ρ ↔
        Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ)
    (hfields : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        FieldsOkB (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)) ∧
        FieldsValid ρ (((ds ψ).drop nP).map (·.2.2)))
    (hboundP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        isProp = false → FieldsBound (resSort.eval ψ) ρ (((ds ψ).drop nP).map (·.2.2)))
    (hsortsF : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ds ψ).take nP).map (·.2.2)).reverse ρ →
        ∀ j, j < nF → ∀ as : List V,
          SpineFit ρ ((((ds ψ).drop nP).map (·.2.2)).take j) as →
          interp V (consList as ρ) ((((ds ψ).drop nP).map (·.2.2)).getD j default)
            ∈ˢ (univ ((sorts.getD j .zero).eval ψ) : V)) :
    ∃ (tbl : ProjTable md) (mp' : EnvModelM V μ envOut),
      envOut = ⟨.projInfo tbl :: env.consts⟩ ∧ tbl.structName = T ∧
      env.find? (ConstantInfo.projInfo tbl).name = none ∧
      mp'.base2.acval = acvalWith mp.base2.acval (ConstantInfo.projInfo tbl).name
        (fun _ => .sort 0) ∧
      ((∀ (cv : ConstantVal md) (v : Expr md), ConstantInfo.thmInfo cv v ∈ env.consts →
        ∀ i, Expr.NoProjAt T i v) → ModelExt mp mp') := by
  have hFD' : FormerData mp.base2 cvTa nP s pps :=
    { read := fun ψ => by rw [hsEq ψ]; exact hFD.read ψ
      len := hFD.len
      bits := hFD.bits
      okTy := fun ψ ρ => by rw [hsEq ψ]; exact hFD.okTy ψ ρ
      below := hFD.below
      params := fun ψ₁ ψ₂ hφ => ⟨(hFD.params ψ₁ ψ₂ hφ).1, by
        rw [hsEq ψ₁, hsEq ψ₂]; exact (hFD.params ψ₁ ψ₂ hφ).2⟩
      tf := hFD.tf
      tb := hFD.tb
      cr := hFD.cr }
  exact stageFixTableL (isProp := isProp) mp hTbl hfT (fun h => by rw [hzero]; exact hcaps h)
    hlpsT hfC hlpsC
    hstripC hresultC hsortT (by rw [hzero]; exact hProp) hTshape hCshape hresT hresC hnp hFD'
    hCDread hCDlen hCDbelow (fun k hk hp φ => by rw [hsEq φ]; exact hleq k hk hp φ) hleafT
    (fun ψ => by rw [hsEq ψ]; exact hleafC ψ) (fun ψ => by rw [hsEq ψ]; exact hlam ψ)
    (fun ψ ρ ts h => by rw [hsEq ψ]; exact hfold ψ ρ ts h) hiff
    (fun ψ ρ h => by rw [hsEq ψ]; exact hfields ψ ρ h)
    (fun ψ ρ h hp => by rw [hsEq ψ]; exact hboundP ψ ρ h hp) hsortsF

/-! ## The fieldless laws over any leaf -/

/-- Unit-likeness at a fieldless one-constructor leaf `L`, read off its fold. -/
theorem fibreUnitLaw {m : EnvModel V env} {φ' : LevelParam → Nat} {T : Key md}
    {cvT : ConstantVal md} {caps : IndCaps md}
    {w : (LevelParam → Nat) → Nat} {pps : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {L : (LevelParam → Nat) → AnnotTerm}
    (hleaf : ∀ ψ, m.acval T ψ = L ψ)
    (hfold : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
      SpineFit ρ ((pps ψ).map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ (L ψ))
        = sumSet (w ψ) (sumFibre (w ψ) (consList ts ρ) [[] ++ [idxEqAV []]]))
    (hread : ∀ ψ, denoteMeta m.acval env ψ 0 cvT.type
      = some (mkPisAV (pps ψ) (.sort (w ψ))))
    (hokTy : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      WellDenotedV V ρ (mkPisAV (pps ψ) (.sort (w ψ))))
    (hpar : ∀ ψ, caps.unitParams = (pps ψ).length) :
    UnitLaw m φ' T cvT caps := by
  intro us _
  refine ⟨mkPisAV (pps (Level.substFn φ' cvT.levelParams us))
    (.sort (w (Level.substFn φ' cvT.levelParams us))), ?_, hokTy _, ?_⟩
  · rw [denotePInstLevels m φ' cvT.levelParams us 0 cvT.type]
    exact hread _
  · intro ρ ts rest x y hlen hfit hx hy
    have hsp := spineFit_of_teleFit (by rw [hlen, hpar]) hfit
    rw [hleaf, hfold _ ρ ts hsp] at hx hy
    by_cases hw : w (Level.substFn φ' cvT.levelParams us) = 0
    · rw [hw] at hx hy
      obtain ⟨rfl, -⟩ := fixFibre_zero_elim hx
      obtain ⟨rfl, -⟩ := fixFibre_zero_elim hy
      rfl
    · obtain ⟨fs, rfl, hspx, -⟩ := fixFibre_elim (Fs := []) hw hx
      obtain ⟨gs, rfl, hspy, -⟩ := fixFibre_elim (Fs := []) hw hy
      cases fs with
      | cons _ _ => exact hspx.elim
      | nil =>
        cases gs with
        | cons _ _ => exact hspy.elim
        | nil => rfl

/-- The fieldless η law at a leaf `L`, read off its fold. -/
theorem fibreEtaLaw0 {m : EnvModel V env} {φ' : LevelParam → Nat} {T : Key md}
    {cvT : ConstantVal md} {caps : IndCaps md}
    {w : (LevelParam → Nat) → Nat} {pps ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {L : (LevelParam → Nat) → AnnotTerm}
    (hfields : caps.etaFields = 0)
    (hleaf : ∀ ψ, m.acval T ψ = L ψ)
    (hfold : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
      SpineFit ρ ((pps ψ).map (·.2.2)) ts →
      ts.foldl SetTheory.app (interp V ρ (L ψ))
        = sumSet (w ψ) (sumFibre (w ψ) (consList ts ρ) [[] ++ [idxEqAV []]]))
    (hleafC : ∀ C, caps.etaCtor = some C →
      ∀ ψ, m.acval C ψ = sumMkAV (w ψ) 0 (ds ψ) [] (uChains [[]]))
    (hread : ∀ ψ, denoteMeta m.acval env ψ 0 cvT.type
      = some (mkPisAV (pps ψ) (.sort (w ψ))))
    (hokTy : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      WellDenotedV V ρ (mkPisAV (pps ψ) (.sort (w ψ))))
    (hfit : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (as : List V),
      SpineFit ρ ((pps ψ).map (·.2.2)) as → SpineFit ρ ((ds ψ).map (·.2.2)) as)
    (hpar : ∀ ψ, caps.etaParams = (pps ψ).length) :
    EtaLaw m φ' T cvT caps := by
  intro C hC us _
  refine ⟨mkPisAV (pps (Level.substFn φ' cvT.levelParams us))
    (.sort (w (Level.substFn φ' cvT.levelParams us))), ?_, hokTy _, ?_⟩
  · rw [denotePInstLevels m φ' cvT.levelParams us 0 cvT.type]
    exact hread _
  · intro ρ ts rest x hlen hfitT hx
    have hsp := spineFit_of_teleFit (by rw [hlen, hpar]) hfitT
    rw [hleaf, hfold _ ρ ts hsp] at hx
    rw [hfields]
    simp only [etaFabArgsV, projSpines, List.range_zero, List.map_nil, List.append_nil]
    rw [hleafC C hC]
    by_cases hw : w (Level.substFn φ' cvT.levelParams us) = 0
    · rw [hw] at hx
      obtain ⟨rfl, -⟩ := fixFibre_zero_elim hx
      rw [hw, sumMkAV_zero, foldl_app_pt]
    · obtain ⟨fs, rfl, hspx, -⟩ := fixFibre_elim (Fs := []) hw hx
      cases fs with
      | cons _ _ => exact hspx.elim
      | nil =>
        have hfd := sumMkAV_fold hw (j := 0) (pds := ds _) (fds := []) (Fss := uChains [[]])
          (ρ := ρ) (as := ts) (bs := []) (by simpa using hfit _ ρ ts hsp) trivial
          (SumFieldsOkB_uChains fun _ h => by
            simp only [List.mem_singleton] at h
            subst h; trivial) rfl
        simp only [List.append_nil, List.map_nil] at hfd
        rw [hfd]

end Ix.Kernel.Model
