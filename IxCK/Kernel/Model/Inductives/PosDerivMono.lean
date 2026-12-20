module

public import IxCK.Kernel.Model.Inductives.ContSem
import IxCK.Kernel.Verify.Inductives.PosDerivInv
import IxCK.Kernel.Verify.Inductives.NestContInv
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Verify.Cached.Erase
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Semantics.Frame
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Rules.InferSoundKit
import IxCK.Kernel.Verify.Inductives.ClassGenScope
import IxCK.Kernel.Model.IndDomGrade
import IxCK.Kernel.Verify.Inductives.BlockGuards
import IxCK.Kernel.Verify.InferLeaves

public import IxCK.Kernel.Model.Annot.EnvModelM
public import IxCK.Kernel.Model.Inductives.OpsRules

public section

/-!
# The positivity derivation is monotone in the holes

The operator's monotonicity
is proved by INDUCTION ON THE DERIVATION `PosD`
(`Verify/Inductives/PosDeriv.lean`), never on the run.  The run is read
once, by `nestPos_deriv`.

The motive `MonoJ` reads each judgment:

* `field` — the term's reading grows along every hole relation (the
  whnf step by `red_sound`; `const`, `pi`, `hole`, `frameHole` as the
  hole-monotonicity kit's case lemmas; a container instance by its
  frame's conclusion at the key's frames, `monoOn_of_famLe`);
* `tele` — every field grows under the earlier ones, the result read at
  the relation (`PiPosThen`);
* `ctors` — every constructor of the frame's group walked (`CtorWalked`);
* `frame` — the reached group's carriers grow between the key frames of
  each related pair, with the per-constructor hole-fit transfer
  (`frameIter`).

The container rules are the only place the coverage premise
(`ContCover`) is read: a field of a FLAT kind never meets one, so a flat
constructor needs no coverage.  A cache hit (`contHit`) reads its
frame's conclusion under the frames of its first walk, extended by
empty ones and seen at the block's own depth.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Model.Rules
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal IndCaps CheckM NestCtx NestKey NestHole NestState
  NestFieldKind CheckError instPisWith NestCtorNf PosD PosJ ProgScoped grpNews grpHoles
  groupCtors)

universe w

variable {V : Type w} [SetTheory V] {env : (Env md)}

/-! ## Syntactic facts of the derivation -/

/-- The level parameters of every derived frame constructor are distinct. -/
theorem posD_ctors_nodup {J : Judgements md} {Rc : NestCtorNf md → Prop} {ctx : (NestCtx md)} :
    ∀ {j : (PosJ md)} {ts : List (PosTree md)}, PosD J env ctx Rc j ts → match j with
      | .ctors _ _ _ _ _ _ cs => ∀ x ∈ cs, LevelParam.nodup x.1.levelParams = true
      | _ => True := by
  intro j ts h
  induction h with
  | ctorsNil => intro x hx; exact nomatch hx
  | ctorsCons hnd _ _ _ _ _ _ _ _ _ _ ihr =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnd
    · exact ihr x hx
  | _ => trivial

/-! ## The motive -/

section Motive

variable {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) (φ : LevelParam → Nat) (ctx : (NestCtx md)) (O : RulesOps md)

/-- **A frame's conclusion** (`frameIter`'s, and the group's well
formedness), at every recorded block holding the frame's head. -/
@[expose] def FrameMono (prog : List (NestHole md)) (us : List Level) (ds : List (Expr md))
    (grp : List (Key md × (Expr md))) : Prop :=
  ContCover mp ctx →
  ∀ {D : LfpDatum md V}, D ∈ mp.lfpBlocks → ∀ {mm : Nat}, mm < D.k →
    D.member mm = (grp.headD default).1 →
  ∀ {lps : List LevelParam},
    (∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
      cv.levelParams = lps) →
    us.length = lps.length →
    (∀ x ∈ ds, Expr.WScoped (ctx.hiAt prog.length) x ∧ x.looseBVarsBounded 0 = true) →
    ∀ {dsa : List AnnotTerm}, DenoteMetaSpine mp.base2.acval env φ (ctx.hiAt prog.length) ds dsa →
    (D.params (Level.substFn φ lps us)).length = ds.length →
    ((∃ nP' L, Ix.Kernel.nestContainer ctx (D.member mm) = some (nP', L) ∧ L ≠ []) ∨ lps.Nodup) →
    ∀ {Δh : List AnnotTerm} {R₀ : FrameRel V},
    HoleRel mp.base2 φ ctx prog (ctx.hiAt prog.length) Δh R₀ → Δh.length = ctx.hiAt prog.length →
    (∀ x ∈ ds, CtxOkP mp.base2 φ (ctx.hiAt prog.length) Δh x) →
    (∀ x ∈ ds, Expr.LeavesBounded x) →
    lps.Nodup ∧ GrpOk ctx D (ctx.hiAt prog.length) us ds grp ∧
    (∀ ρ ρ', R₀ ρ ρ' → ∀ c, InGrp D grp c →
      FamLe (D.idx (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ) c)
        (D.carrier (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ) c)
        (D.carrier (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ') c)) ∧
    ∀ ρ ρ', R₀ ρ ρ' → ∀ g, InGrp D grp g → ∀ t j fs,
      D.HFits (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ)
        (grpTuple D (Level.substFn φ lps us) grp (keyFrame dsa (ctx.hiAt prog.length) ρ)
          (keyFrame dsa (ctx.hiAt prog.length) ρ')) t g j fs →
      D.HFits (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ')
        (D.carrier (Level.substFn φ lps us) (keyFrame dsa (ctx.hiAt prog.length) ρ')) t g j fs

/-- **What a derivation proves** of its judgment's reading (see the
module docstring). -/
@[expose] def MonoJ : (PosJ md) → Prop
  | .field prog dep _ e k _ =>
    (k.flat = false → ContCover mp ctx) →
    ctx.hiAt prog.length ≤ dep → Frame dep e →
    ∀ {Δa : List AnnotTerm} {ea : AnnotTerm} {R : FrameRel V},
      CtxOkP mp.base2 φ dep Δa e → denoteMeta mp.base2.acval env φ dep e = some ea →
      Graded V Δa ea → HoleRel mp.base2 φ ctx prog dep Δa R → MonoOn R ea
  | .tele prog base nF j cur ks _ res =>
    ((∃ k ∈ ks, k.flat = false) → ContCover mp ctx) →
    ctx.hiAt prog.length ≤ base + j → Frame (base + j) cur →
    ∀ {Δa : List AnnotTerm} {ca : AnnotTerm} {R : FrameRel V},
      CtxOkP mp.base2 φ (base + j) Δa cur → denoteMeta mp.base2.acval env φ (base + j) cur = some ca →
      Graded V Δa ca → HoleRel mp.base2 φ ctx prog (base + j) Δa R →
      PiPosThen (ResultAt mp.base2 φ ctx.nP (ctx.hiAt prog.length) (base + j + nF) res) nF R ca
  | .ctors prog hi us ds names holes cs =>
    ContCover mp ctx → ctx.hiAt prog.length = hi →
    ∀ {Δ : List AnnotTerm} {R : FrameRel V}, HoleRel mp.base2 φ ctx prog hi Δ R →
    ∀ (Q : (ConstantVal md) × Nat → Prop),
    (∀ (x : (ConstantVal md) × Nat) (crest : (Expr md)), Q x →
      Ix.Kernel.nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
        = some crest →
      (∃ ty, O.ops.inferType env hi crest = .ok ty) →
      ∃ ca, Frame hi crest ∧ CtxOkP mp.base2 φ hi Δ crest ∧
        denoteMeta mp.base2.acval env φ hi crest = some ca ∧ Graded V Δ ca) →
    (∀ x ∈ cs, Q x) → ∀ x ∈ cs, CtorWalked mp.base2 φ ctx hi us ds names holes R x
  | .frame prog us ds grp => FrameMono mp φ ctx prog us ds grp
  | .seed _ => True

end Motive

variable {φ : LevelParam → Nat}

/-! ## The container case's pieces -/

/-- An inductive the context finds has a constructor listing. -/
theorem nestContainer_of_find {ctx : (NestCtx md)} {C : Key md} {cv : (ConstantVal md)} {caps : (IndCaps md)}
    (h : ctx.find? C = some (.indInfo cv caps)) :
    ∃ nP L, Ix.Kernel.nestContainer ctx C = some (nP, L) := by
  unfold Ix.Kernel.nestContainer
  rw [h]
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- **A recorded block's level parameters and parameter count**, read at
one of its members: off the member's first constructor's record, or — a
member WITHOUT constructors — off the recorded former
(`ContBlockOk.noCtors`). -/
theorem contBlock_facts {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    (hcov : ContCover mp ctx) {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    {cv : (ConstantVal md)} {caps : (IndCaps md)} (hfc : env.find? (D.member mm) = some (.indInfo cv caps))
    {nPc : Nat} {L : List ((ConstantVal md) × Nat)}
    (hq : Ix.Kernel.nestContainer ctx (D.member mm) = some (nPc, L)) :
    ∃ lps : List LevelParam,
      (∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
        cv.levelParams = lps) ∧
      (∀ ψ, (D.params ψ).length = nPc) ∧ cv.levelParams = lps ∧
      ((∃ L', Ix.Kernel.nestContainer ctx (D.member mm) = some (nPc, L') ∧ L' ≠ []) ∨ lps.Nodup) := by
  have hblk := hcov.block D hD
  obtain ⟨nP', L', hL', hlenL', hfL'⟩ := hblk.ctors mm hmm
  rw [hq] at hL'
  obtain ⟨rfl, rfl⟩ : nPc = nP' ∧ L = L' := by simpa using hL'
  by_cases hLne : L = []
  · subst hLne
    obtain ⟨cv', caps', hf', hnd', hlen', hlps'⟩ := hblk.noCtors mm hmm nPc hq
    rw [hfc] at hf'
    obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
    exact ⟨cv.levelParams, hlps', hlen', rfl, Or.inr hnd'⟩
  · have h0 : 0 < L.length := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons => simp
    obtain ⟨-, -, -, -, hrdC⟩ := mp.lfp_ok D hD
    obtain ⟨cv0, nPc0, nF0, hf0, -, hlpsC, -, _A, -, -, hread0⟩ :=
      hrdC mm hmm 0 (by rw [← hlenL']; exact h0)
    rw [hfL' 0 h0] at hf0
    obtain ⟨rfl, rfl, rfl⟩ : L[0].1 = cv0 ∧ nPc = nPc0 ∧ L[0].2 = nF0 := by
      simp only [Option.some.injEq, Ix.Kernel.ConstantInfo.ctorInfo.injEq] at hf0
      exact ⟨hf0.1, hf0.2.1, hf0.2.2⟩
    have hcvl : cv.levelParams = L[0].1.levelParams := by
      obtain ⟨cvm, capsm, hfm, hlm⟩ := hlpsC mm hmm
      rw [hfc] at hfm
      obtain ⟨rfl, rfl⟩ : cv = cvm ∧ caps = capsm := by simpa using hfm
      exact hlm
    exact ⟨L[0].1.levelParams, hlpsC, fun ψ => (hread0 ψ).1, hcvl, Or.inl ⟨L, hq, hLne⟩⟩

/-- The frame judgment's premises, read back. -/
theorem posD_frame_inv {J : Judgements md} {Rc : NestCtorNf md → Prop} {ctx : (NestCtx md)} :
    ∀ {j : (PosJ md)} {ts : List (PosTree md)}, PosD J env ctx Rc j ts → match j with
      | .frame prog us ds grp => grp ≠ [] ∧
          (ctx.names.contains (grp.headD default).1 = false ∧
            (grp.headD default).1 ≠ Ix.Kernel.quotName) ∧
          (∃ L, Ix.Kernel.nestContainer ctx (grp.headD default).1 = some (ds.length, L)) ∧
          (∀ p ∈ grp, ∃ nI, Ix.Kernel.NestInstTypeOk ctx (ctx.hiAt prog.length)
            ⟨p.1, us, ds⟩ nI p.2) ∧
          ∀ p ∈ grp.tail, (Ix.Kernel.nestBlockOf ctx (grp.headD default).1).contains p.1 = true
      | _ => True := by
  intro j ts h
  cases h with
  | frame hne hhd hhdC _ hinst hblk _ _ _ _ => exact ⟨hne, hhd, hhdC, hinst, hblk⟩
  | _ => trivial

/-- **The whnf step** of every field rule: the reduct reads as the term,
so it is enough to prove the reduct's reading monotone. -/
theorem mono_of_whnf {μ : Ix.Kernel.CheckMode} {mp : EnvModelM V μ env}
    (hin : ∀ ψ, RulesInputs V mp.base2 ψ) {O : RulesOps md} {dep : Nat} {e w : (Expr md)}
    (hw : (Ix.Kernel.opsJ O.ops).whnf env dep e w) (hfr : Frame dep e)
    {Δa : List AnnotTerm} {ea : AnnotTerm} {R : FrameRel V}
    (hC : CtxOkP mp.base2 φ dep Δa e) (hea : denoteMeta mp.base2.acval env φ dep e = some ea)
    (hgr : Graded V Δa ea) (hdom : ∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ')
    (k : Frame dep w → CtxOkP mp.base2 φ dep Δa w → ∀ wa,
      denoteMeta mp.base2.acval env φ dep w = some wa → Graded V Δa wa → MonoOn R wa) :
    MonoOn R ea := by
  have hw' : O.ops.whnf env dep e = .ok w := hw
  obtain ⟨hfrw, hsub, wa, hwa, hgw, heq⟩ :=
    red_sound hin (O.judged.whnf _ _ _ _ hw') hfr hC.toCtxOk hea hgr
  exact MonoOn.of_eqOn (Q := Sat V Δa) hdom (fun ρ hρ => heq ρ hρ)
    (k hfrw (hC.of_subset hsub) wa hwa hgw)

/-- The frame's constructors, listed and their level parameters distinct. -/
theorem posD_frame_ctors {J : Judgements md} {Rc : NestCtorNf md → Prop} {ctx : (NestCtx md)} :
    ∀ {j : (PosJ md)} {ts : List (PosTree md)}, PosD J env ctx Rc j ts → match j with
      | .frame _ _ ds grp => ∃ ctors, groupCtors ctx ds.length (grp.map (·.1)) = some ctors ∧
          ∀ x ∈ ctors, LevelParam.nodup x.1.levelParams = true
      | _ => True := by
  intro j ts h
  cases h with
  | frame _ _ _ _ _ _ _ hctors _ hwalk => exact ⟨_, hctors, posD_ctors_nodup hwalk⟩
  | _ => trivial

/-- **The level parameters of a frame's block are distinct**: the head's
first constructor's check (a derived frame constructor), or — a head
without constructors — the caller's. -/
theorem frame_lps_nodup {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    (hcov : ContCover mp ctx) {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat}
    (hmm : mm < D.k) {lps : List LevelParam}
    (hlps : ∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
      cv.levelParams = lps)
    {nPc : Nat} {grp : List (Key md × (Expr md))} (hhead : D.member mm ∈ grp.map (·.1))
    {ctors : List ((ConstantVal md) × Nat)} (hctors : groupCtors ctx nPc (grp.map (·.1)) = some ctors)
    (hnodup : ∀ x ∈ ctors, LevelParam.nodup x.1.levelParams = true)
    (hnL : (∃ nP' L, Ix.Kernel.nestContainer ctx (D.member mm) = some (nP', L) ∧ L ≠ []) ∨
      lps.Nodup) : lps.Nodup := by
  rcases hnL with ⟨nP', L, hL, hLne⟩ | hnd0
  · have hblkD := hcov.block D hD
    obtain ⟨-, hctorsAll⟩ := Ix.Kernel.groupCtors_spec hctors
    obtain ⟨nP'', L', hL', -, hsub⟩ := hctorsAll (D.member mm) hhead
    rw [hL] at hL'
    obtain ⟨rfl, rfl⟩ : nP' = nP'' ∧ L = L' := by simpa using hL'
    obtain ⟨nP₃, L₃, hL₃, hlen₃, hfL₃⟩ := hblkD.ctors mm hmm
    rw [hL] at hL₃
    obtain ⟨rfl, rfl⟩ : nP' = nP₃ ∧ L = L₃ := by simpa using hL₃
    have h0 : 0 < L.length := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons => simp
    have hndx := nodup_of_levelParamNodup (hnodup _ (hsub _ (List.getElem_mem h0)))
    rw [ctor_lps mp hD hlps hmm (by rw [← hlen₃]; exact h0) (hfL₃ 0 h0)] at hndx
    exact hndx
  · exact hnd0

/-! ## The frame -/

/-- **A frame's key, graded** (the kernel's K.52: the instantiation
`C.{us} ds` is typed at the frame's depth): at every valuation satisfying
the enclosing context, the key's parameters fit the container's parameter
telescope at the key frame, and their readings are graded. -/
theorem frameKey_of_infer {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env)
    (hin : ∀ ψ, RulesInputs V mp.base2 ψ) {O : RulesOps md} {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks)
    {mm : Nat} (hmm : mm < D.k) {cv : (ConstantVal md)} {caps : (IndCaps md)}
    (hf : env.find? (D.member mm) = some (.indInfo cv caps)) {us : List Level}
    (hul : us.length = cv.levelParams.length) {hi : Nat} {ds : List (Expr md)}
    (hds : ∀ x ∈ ds, Expr.WScoped hi x ∧ x.looseBVarsBounded 0 = true)
    (hLds : ∀ x ∈ ds, Expr.LeavesBounded x) {Δh : List AnnotTerm} (hΔ : Δh.length = hi)
    (hCds : ∀ x ∈ ds, CtxOkP mp.base2 φ hi Δh x) {dsa : List AnnotTerm}
    (hdsa : DenoteMetaSpine mp.base2.acval env φ hi ds dsa)
    (hlenP : (D.params (Level.substFn φ cv.levelParams us)).length = ds.length)
    (hkty : ∃ ty, O.ops.inferType env hi
      (Expr.mkAppN (.const (D.member mm) us) ds) = .ok ty) :
    ∀ ρ, Sat V Δh ρ →
      Sat V (D.params (Level.substFn φ cv.levelParams us)).reverse (keyFrame dsa hi ρ) ∧
      ∀ a ∈ dsa, WellDenotedV V ρ a := by
  obtain ⟨ty, hty⟩ := hkty
  have hc := denoteMeta_const (acval := mp.base2.acval) (φ := φ) (d := hi) hf hul
  have hwa := denoteMeta_mkAppN hdsa hc
  have hsc := Ix.Kernel.ScB.mkAppN (d := hi) (f := .const (D.member mm) us) (xs := ds)
    ⟨by simp [Expr.WScoped], rfl⟩ fun x hx => hds x hx
  have hfr : Frame hi (Expr.mkAppN (.const (D.member mm) us) ds) := by
    refine ⟨hsc.1, hsc.2, fun l hl => ?_⟩
    rcases Ix.Kernel.fvarLeaves_mkAppN hl with hl' | ⟨x, hx, hlx⟩
    · simp [Expr.fvarLeaves] at hl'
    · exact hLds x hx l hlx
  have hC : CtxOkP mp.base2 φ hi Δh (Expr.mkAppN (.const (D.member mm) us) ds) := by
    refine ⟨hΔ, fun l hl => ?_⟩
    rcases Ix.Kernel.fvarLeaves_mkAppN hl with hl' | ⟨x, hx, hlx⟩
    · simp [Expr.fvarLeaves] at hl'
    · exact (hCds x hx).2 l hlx
  have hIS : InferSemFull mp.base2 φ hi (Expr.mkAppN (.const (D.member mm) us) ds) ty :=
    infer_sound hin (O.judged.infer _ _ _ _ hty)
  obtain ⟨-, -, -, -, hgr, -⟩ := hIS hfr hC.toCtxOk hwa
  intro ρ hρ
  have hwd := hgr ρ hρ
  refine ⟨?_, WellDenotedV_mkAppN_args _ hwd⟩
  have hwa' := hwa
  rw [show ds = ds ++ [] from (List.append_nil ds).symm] at hwa'
  have := keyParamsFit mp hD hmm hf (Nat.le_refl hi) hwa' hlenP.symm (fun x hx => (hds x hx).1)
    hdsa ρ hwd
  rwa [show dropV (hi - hi) ρ = ρ by funext j; simp [dropV]] at this

/-- **A derived frame's group is well formed**: the head in the block, the
rest its recorded block's other members (`hgrp`, N2-eager) — the whole
recorded block. -/
theorem frame_grpOk {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    (hcov : ContCover mp ctx) {hi : Nat} {us : List Level} {ds : List (Expr md)}
    {grp : List (Key md × (Expr md))} (hne : grp ≠ []) (hnd : (grp.map (·.1)).Nodup)
    (hinst : ∀ p ∈ grp, ∃ nI, Ix.Kernel.NestInstTypeOk ctx hi ⟨p.1, us, ds⟩ nI p.2)
    (hgrp : grp.map (·.1) = (grp.headD default).1 :: Ix.Kernel.nestFrameMates ctx (grp.headD default).1)
    {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    (hhead : D.member mm = (grp.headD default).1) {lps : List LevelParam}
    (hlps : ∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
      cv.levelParams = lps) : GrpOk ctx D hi us ds grp := by
  have hblkD := hcov.block D hD
  have hkN := lfp_namesLen mp hD
  obtain ⟨p₀, ps₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons] at hhead hgrp
  obtain ⟨cv₀, caps₀, hf₀, -⟩ := hlps mm hmm
  have hblkOf : Ix.Kernel.nestBlockOf ctx p₀.1 = D.names := by
    unfold Ix.Kernel.nestBlockOf
    rw [← hhead, hcov.find, hf₀]
    exact hblkD.all mm hmm cv₀ caps₀ hf₀
  have hmemD : ∀ i, i < D.k → D.member i ∈ D.names := fun i hi => by
    unfold LfpDatum.member
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hall : ∀ c, c ∈ (p₀ :: ps₀).map (·.1) ↔ c ∈ D.names := by
    intro c
    rw [hgrp]
    constructor
    · intro hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [← hhead]; exact hmemD mm hmm
      · unfold Ix.Kernel.nestFrameMates at hc
        rw [hblkOf] at hc
        exact List.mem_eraseDups.mp (List.mem_filter.mp hc).1
    · intro hc
      by_cases hc0 : c = p₀.1
      · rw [hc0]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        unfold Ix.Kernel.nestFrameMates
        rw [hblkOf]
        exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hc, by simpa using hc0⟩
  refine ⟨hne, hnd, hall, fun p hp => ⟨?_, hinst p hp⟩⟩
  have hin' := (hall p.1).mp (List.mem_map_of_mem hp)
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hin'
  refine ⟨i, by omega, ?_⟩
  unfold LfpDatum.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hpi]

/-- **A frame's conclusion from its derivation**: the group well formed
(the head in the block, the rest its recorded block's other members), the
level parameters distinct (the head's first constructor's check, or its
recorded former), the key graded (K.52, `frameKey_of_infer`), and
`frameIter` along the walked constructors. -/
theorem frame_mono {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env)
    (hin : ∀ ψ, RulesInputs V mp.base2 ψ) {ctx : (NestCtx md)} {O : RulesOps md} {Rc : NestCtorNf md → Prop} {prog : List (NestHole md)}
    {us : List Level} {ds : List (Expr md)} {grp : List (Key md × (Expr md))}
    {ctors : List ((ConstantVal md) × Nat)} (hne : grp ≠ []) (hnd : (grp.map (·.1)).Nodup)
    (hinst : ∀ p ∈ grp, ∃ nI, Ix.Kernel.NestInstTypeOk ctx (ctx.hiAt prog.length)
      ⟨p.1, us, ds⟩ nI p.2)
    (hgrp : grp.map (·.1) = (grp.headD default).1 :: Ix.Kernel.nestFrameMates ctx (grp.headD default).1)
    (hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
    (hkty : ∃ ty, O.ops.inferType env (ctx.hiAt prog.length)
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) = .ok ty)
    {ts : List (PosTree md)}
    (hwalkD : PosD (Ix.Kernel.opsJ O.ops) env ctx Rc
      (.ctors ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (grpHoles (ctx.hiAt prog.length) grp) ctors) ts)
    (ih : MonoJ mp φ ctx O
      (.ctors ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (grpHoles (ctx.hiAt prog.length) grp) ctors)) :
    FrameMono mp φ ctx prog us ds grp := by
  intro hcov D hD mm hmm hhead lps hlps hul hds dsa hdsa hlenP hnL Δh R₀ hR₀ hΔ hCds hLds
  have hblkD := hcov.block D hD
  have hkN := lfp_namesLen mp hD
  have hg := frame_grpOk mp hcov hne hnd hinst hgrp hD hmm hhead hlps
  obtain ⟨p₀, ps₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons] at hhead hkty
  obtain ⟨cv₀, caps₀, hf₀, hlp₀⟩ := hlps mm hmm
  -- the level parameters are distinct: the head's first constructor's
  -- check, or — a container without constructors — the caller's
  have hndl : lps.Nodup := frame_lps_nodup mp hcov hD hmm hlps (by rw [hhead]; simp) hctors
    (posD_ctors_nodup hwalkD) hnL
  -- the key, graded
  have hkey := frameKey_of_infer mp hin hD hmm hf₀ (by rw [hlp₀]; exact hul) hds hLds hΔ hCds
    hdsa (by rw [hlp₀]; exact hlenP) (by rw [hhead]; exact hkty)
  rw [hlp₀] at hkey
  have hle := frameIter mp hD hblkD.nodup hkN hcov.find hlps hndl hul hds hdsa hlenP hg.2 hin
    hblkD.ctors rfl hR₀ hΔ hCds hLds hkey hctors
    (fun hR Q hprem hQ => ih hcov (by simp [grpNews, Ix.Kernel.NestCtx.hiAt]; omega) hR Q hprem hQ)
  exact ⟨hndl, hg, hle.1, hle.2⟩

/-! ## The container instance -/

/-- **A container instance whose frame is derived HERE** (`contNew`): the
frame's conclusion at the enclosing relation seen at the key's depth makes
the instance grow (its leaf, `monoOn_of_famLe`). -/
theorem contNew_mono {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    (hcov : ContCover mp ctx) {prog : List (NestHole md)} {dep : Nat}
    (hhid : ctx.hiAt prog.length ≤ dep) {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat}
    (hmm : mm < D.k) {lps : List LevelParam}
    (hlps : ∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
      cv.levelParams = lps)
    {us : List Level} (hul : us.length = lps.length) {ds is : List (Expr md)}
    (hdsw : ∀ x ∈ ds, Expr.WScoped (ctx.hiAt prog.length) x ∧ x.looseBVarsBounded 0 = true)
    (hLds : ∀ x ∈ ds, Expr.LeavesBounded x)
    (hlenP : ∀ ψ, (D.params ψ).length = ds.length)
    (hnL : (∃ L', Ix.Kernel.nestContainer ctx (D.member mm) = some (ds.length, L') ∧ L' ≠ []) ∨
      lps.Nodup)
    {wa : AnnotTerm}
    (hwa : denoteMeta mp.base2.acval env φ dep
      (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)) = some wa)
    {Δa : List AnnotTerm} {R : FrameRel V}
    (hC : CtxOkP mp.base2 φ dep Δa (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)))
    (hgr : Graded V Δa wa) (hR : HoleRel mp.base2 φ ctx prog dep Δa R)
    (hisC : ∀ isa, DenoteMetaSpine mp.base2.acval env φ dep is isa → ∀ v ∈ isa, ConstOn R v)
    {nI : Nat} {cty : (Expr md)}
    (hnI : Ix.Kernel.NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨D.member mm, us, ds⟩ nI cty)
    (hisl : is.length = nI) {grp : List (Key md × (Expr md))} (hhead : D.member mm = (grp.headD default).1)
    (ihf : FrameMono mp φ ctx prog us ds grp) : MonoOn R wa := by
  obtain ⟨cv, caps, hf, hcvl⟩ := hlps mm hmm
  -- the key's parameters read at the key's depth
  obtain ⟨fa, vs, -, hsp, -⟩ := denoteMeta_mkAppN_inv hwa
  obtain ⟨vs₁, vs₂, -, hsp₁, -⟩ := DenoteMetaSpine.split _ hsp
  obtain ⟨dsa, hdsa, -⟩ := DenoteMetaSpine.unlift (m := mp.base2) (φ := φ) hhid
    (fun x hx => (hdsw x hx).1) hsp₁
  -- the relation at the key's depth
  have hR₀ := hR.drop (Nat.le_refl _) hhid
  have hΔ : (Δa.drop (dep - ctx.hiAt prog.length)).length = ctx.hiAt prog.length := by
    rw [List.length_drop, hC.1]; omega
  have hCds : ∀ x ∈ ds, CtxOkP mp.base2 φ (ctx.hiAt prog.length)
      (Δa.drop (dep - ctx.hiAt prog.length)) x := fun x hx =>
    hC.drop hhid fun l hl => ⟨leaves_mkAppN_arg (List.mem_append_left _ hx) hl,
      Ix.Kernel.Expr.fvarLeaves_lt_of_wscoped (hdsw x hx).1 l hl⟩
  obtain ⟨hnd, hg', hle, -⟩ := ihf hcov hD hmm hhead hlps hul hdsw hdsa (hlenP _)
    (hnL.imp (fun ⟨L, hL, hLne⟩ => ⟨_, L, hL, hLne⟩) id) hR₀ hΔ hCds hLds
  have hheadmem : (D.member mm, (grp.headD default).2) ∈ grp := by
    obtain ⟨p₀, ps₀, hp₀⟩ := List.exists_cons_of_ne_nil hg'.1
    rw [hp₀] at hhead ⊢
    simp only [List.headD_cons] at hhead ⊢
    rw [hhead]
    exact List.mem_cons_self
  obtain ⟨-, hids, -⟩ := n2_link mp hD hmm hcov.find hnI hf (by rw [hcvl]; exact hnd)
    (by rw [hcvl]; exact hul) (by rw [hcvl, hlenP]) hdsw hdsa
  refine monoOn_of_famLe mp hD hmm hf hhid hwa (by rw [hcvl, hlenP]) (by rw [hids, hisl])
    (fun x hx => (hdsw x hx).1) hdsa hR.dom hgr hisC fun ρ ρ' hr => ?_
  have := hle _ _ ⟨ρ, ρ', hr, rfl, rfl⟩ mm ⟨hmm, by
    rw [List.contains_iff_mem, List.mem_map]; exact ⟨_, hheadmem, rfl⟩⟩
  rw [hcvl]
  exact this

/-! ## A derived key, at the block's own depth -/

/-- **A key's frame, read at the block's own depth** (the cache hit's
content): for a recorded block
holding the key's container, along every frameless hole relation whose
pairs satisfy the container's parameter telescope at the key frames, the
container's carrier grows between them, and every member of the frame's
group transfers its hole fits to the carrier (`frameIter`). -/
@[expose] def KeyPos {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) (φ : LevelParam → Nat)
    (ctx : (NestCtx md)) (key : (NestKey md)) : Prop :=
  ∃ D ∈ mp.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = key.cname ∧
    ∀ cv caps, env.find? key.cname = some (.indInfo cv caps) →
      key.lvls.length = cv.levelParams.length →
      cv.levelParams.Nodup ∧
      (D.params (Level.substFn φ cv.levelParams key.lvls)).length = key.ds.length ∧
      ∀ (Δ0 : List AnnotTerm) (R00 : FrameRel V), HoleRel mp.base2 φ ctx [] (ctx.hiAt 0) Δ0 R00 →
        Δ0.length = ctx.hiAt 0 → (∀ x ∈ key.ds, CtxOkP mp.base2 φ (ctx.hiAt 0) Δ0 x) →
        ∀ dsa, DenoteMetaSpine mp.base2.acval env φ (ctx.hiAt 0) key.ds dsa →
        ∀ ρ ρ', R00 ρ ρ' →
          FamLe (D.idx (Level.substFn φ cv.levelParams key.lvls) (keyFrame dsa (ctx.hiAt 0) ρ) mm)
            (D.carrier (Level.substFn φ cv.levelParams key.lvls) (keyFrame dsa (ctx.hiAt 0) ρ) mm)
            (D.carrier (Level.substFn φ cv.levelParams key.lvls) (keyFrame dsa (ctx.hiAt 0) ρ') mm)
          ∧ ∃ grp : List (Key md × (Expr md)), InGrp D grp mm ∧ ∀ g, InGrp D grp g → ∀ t j fs,
            D.HFits (Level.substFn φ cv.levelParams key.lvls) (keyFrame dsa (ctx.hiAt 0) ρ)
              (grpTuple D (Level.substFn φ cv.levelParams key.lvls) grp
                (keyFrame dsa (ctx.hiAt 0) ρ) (keyFrame dsa (ctx.hiAt 0) ρ')) t g j fs →
            D.HFits (Level.substFn φ cv.levelParams key.lvls) (keyFrame dsa (ctx.hiAt 0) ρ')
              (D.carrier (Level.substFn φ cv.levelParams key.lvls)
                (keyFrame dsa (ctx.hiAt 0) ρ')) t g j fs

/-- **A derived frame's key sits in a recorded block** (the preamble of
`keyPos_of_frame` and `keyAcc_of_frameD`): the frame's head names a
member `mm₀` of a recorded block `D`, the key's container is a member
`mm` of the same block (in the frame's group), and the block's shared
level parameters are duplicate-free. -/
theorem frame_keyBlock {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    {O : RulesOps md} {Rc : NestCtorNf md → Prop} (hcov : ContCover mp ctx) {key : (NestKey md)} {prog' : List (NestHole md)}
    {grp : List (Key md × (Expr md))} (hmem : key.cname ∈ grp.map (·.1))
    {ts : List (PosTree md)}
    (hfrD : PosD (Ix.Kernel.opsJ O.ops) env ctx Rc (.frame prog' key.lvls key.ds grp) ts) :
    ∃ D ∈ mp.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = key.cname ∧ InGrp D grp mm ∧
      ∃ mm₀, mm₀ < D.k ∧ D.member mm₀ = (grp.headD default).1 ∧
      ∃ lps : List LevelParam,
        (∀ mm', mm' < D.k → ∃ cv caps, env.find? (D.member mm') = some (.indInfo cv caps) ∧
          cv.levelParams = lps) ∧
        (∀ ψ, (D.params ψ).length = key.ds.length) ∧ lps.Nodup ∧
        ∀ cv caps, env.find? key.cname = some (.indInfo cv caps) → cv.levelParams = lps := by
  obtain ⟨hne, hhd, ⟨Lh, hqh⟩, hinst, hblk⟩ := posD_frame_inv hfrD
  obtain ⟨ctors, hctors, hnodup⟩ := posD_frame_ctors hfrD
  obtain ⟨p₀, ps₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons] at hhd hblk hqh
  -- the head's recorded block
  obtain ⟨nI₀, hnI₀⟩ := hinst p₀ List.mem_cons_self
  obtain ⟨cv₀, caps₀, hf₀c, -, -, hcty₀, s₀, hs₀, -⟩ := hnI₀
  have hf₀ : env.find? p₀.1 = some (.indInfo cv₀ caps₀) := by rw [← hcov.find]; exact hf₀c
  obtain ⟨D, hD, mm₀, hmm₀, hn₀⟩ := hcov.cover p₀.1 cv₀ caps₀ hf₀
    ⟨key.lvls, key.ds, p₀.2, s₀, hcty₀, hs₀⟩ hhd.1 hhd.2
  have hblkD := hcov.block D hD
  -- the key's container is a member of it
  obtain ⟨mm, hmm, hn⟩ : ∃ mm, mm < D.k ∧ D.member mm = key.cname := by
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with h | hmem
    · exact ⟨mm₀, hmm₀, hn₀.trans h.symm⟩
    · obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hmem
      have hin' := hblk p (by simpa using hp)
      have hblkOf : Ix.Kernel.nestBlockOf ctx p₀.1 = D.names := by
        unfold Ix.Kernel.nestBlockOf
        rw [hf₀c]
        exact hblkD.all mm₀ hmm₀ cv₀ caps₀ (by rw [hn₀]; exact hf₀)
      rw [hblkOf, List.contains_iff_mem] at hin'
      obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hin'
      refine ⟨i, by rw [lfp_namesLen mp hD] at hi; exact hi, ?_⟩
      unfold LfpDatum.member
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hpi, hpk]
  rw [← hn₀] at hqh
  obtain ⟨lps, hlps, hlenP, -, hnLh⟩ :=
    contBlock_facts mp hcov hD hmm₀ (by rw [hn₀]; exact hf₀) hqh
  have hcvl : ∀ cv caps, env.find? key.cname = some (.indInfo cv caps) →
      cv.levelParams = lps := by
    intro cv caps hf
    obtain ⟨cv', caps', hf', h'⟩ := hlps mm hmm
    rw [hn, hf] at hf'
    obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
    exact h'
  have hnd : lps.Nodup := frame_lps_nodup mp hcov hD hmm₀ hlps (by rw [hn₀]; simp) hctors hnodup
    (hnLh.imp (fun ⟨L, hL, hLne⟩ => ⟨_, L, hL, hLne⟩) id)
  exact ⟨D, hD, mm, hmm, hn, ⟨hmm, by rw [List.contains_iff_mem, hn]; exact hmem⟩,
    mm₀, hmm₀, hn₀, lps, hlps, hlenP, hnd, hcvl⟩

/-- **A key whose frame is derived is positive at the block's own depth**:
its frame, derived under a well-scoped frame stack, read along the
frameless relation extended by EMPTY frames for that stack, and back
through the empty frames (`keyFrame_lift`). -/
theorem keyPos_of_frame {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)}
    {O : RulesOps md} {Rc : NestCtorNf md → Prop} (hcov : ContCover mp ctx) {key : (NestKey md)} {prog' : List (NestHole md)}
    {grp : List (Key md × (Expr md))} (hsc : ProgScoped ctx prog') (hmem : key.cname ∈ grp.map (·.1))
    {ts : List (PosTree md)}
    (hfrD : PosD (Ix.Kernel.opsJ O.ops) env ctx Rc (.frame prog' key.lvls key.ds grp) ts)
    (ihf : FrameMono mp φ ctx prog' key.lvls key.ds grp)
    (hds : ∀ x ∈ key.ds, Expr.WScoped (ctx.hiAt 0) x ∧ x.looseBVarsBounded 0 = true)
    (hLds : ∀ x ∈ key.ds, Expr.LeavesBounded x) : KeyPos mp φ ctx key := by
  obtain ⟨D, hD, mm, hmm, hn, hmmG, mm₀, hmm₀, hn₀, lps, hlps, hlenP, hnd, hcvl⟩ :=
    frame_keyBlock mp hcov hmem hfrD
  refine ⟨D, hD, mm, hmm, hn, fun cv caps hf hul => ?_⟩
  rw [hcvl cv caps hf] at hul ⊢
  refine ⟨hnd, hlenP _, fun Δ0 R00 hR00 hΔ0 hC0 dsa0 hdsa0 ρ ρ' hr => ?_⟩
  -- the first walk's frames, empty
  have hle0' : ctx.hiAt 0 ≤ ctx.hiAt prog'.length := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
  have hlenR : (List.replicate prog'.length (empty : V)).length = prog'.length := by simp
  have hhiEq : ctx.hiAt prog'.length = ctx.hiAt 0 + prog'.length := by
    simp only [Ix.Kernel.NestCtx.hiAt]; omega
  have hR₀ := HoleRel.extendEmpty hR00 prog' hsc
  have hdsaL := DenoteMetaSpine.lift (m := mp.base2) (φ := φ) hle0' (fun x hx => (hds x hx).1) hdsa0
  rw [show ctx.hiAt prog'.length - ctx.hiAt 0 = prog'.length by rw [hhiEq]; omega] at hdsaL
  have e := keyFrame_lift dsa0 (ctx.hiAt 0) (List.replicate prog'.length (empty : V))
  rw [hlenR, ← hhiEq] at e
  have hCds : ∀ x ∈ key.ds, CtxOkP mp.base2 φ (ctx.hiAt prog'.length)
      (List.replicate prog'.length (.sort 0) ++ Δ0) x := by
    intro x hx
    have := CtxOkP.extend (h := ctx.hiAt 0) (g := prog'.length)
      (Ts := List.replicate prog'.length (.sort 0)) (by simp) hΔ0
      (fun l hl => Or.inl ((hC0 x hx).2 l hl))
    rwa [← hhiEq] at this
  obtain ⟨-, -, hle, htr⟩ := ihf hcov hD hmm₀ hn₀ hlps hul
    (fun x hx => ⟨Expr.WScoped.mono hle0' (hds x hx).1, (hds x hx).2⟩) hdsaL (hlenP _)
    (Or.inr hnd) hR₀
    (by rw [List.length_append, List.length_replicate, hΔ0, hhiEq]; omega) hCds hLds
  have hle' := hle _ _ ⟨ρ, ρ', hr, rfl, rfl⟩ mm hmmG
  have htr' := htr _ _ ⟨ρ, ρ', hr, rfl, rfl⟩
  rw [e, e] at hle' htr'
  exact ⟨hle', _, hmmG, htr'⟩

/-- **A container instance whose frame was derived under other frames**
(`contHit`, a cache hit): its parameters lie below every frame hole, so
the key is positive at the block's own depth (`keyPos_of_frame`), read at
the enclosing relation seen at that depth; its leaf makes the instance
grow. -/
theorem contHit_mono {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {ctx : (NestCtx md)} {O : RulesOps md} {Rc : NestCtorNf md → Prop}
    (hcov : ContCover mp ctx) {prog prog' : List (NestHole md)} {dep : Nat}
    (hhid : ctx.hiAt prog.length ≤ dep) {n : Key md} {us : List Level} {ds is : List (Expr md)}
    {wa : AnnotTerm}
    (hwa : denoteMeta mp.base2.acval env φ dep (Expr.mkAppN (.const n us) (ds ++ is)) = some wa)
    {Δa : List AnnotTerm} {R : FrameRel V}
    (hC : CtxOkP mp.base2 φ dep Δa (Expr.mkAppN (.const n us) (ds ++ is)))
    (hgr : Graded V Δa wa) (hR : HoleRel mp.base2 φ ctx prog dep Δa R)
    (hisC : ∀ isa, DenoteMetaSpine mp.base2.acval env φ dep is isa → ∀ v ∈ isa, ConstOn R v)
    (hdsw : ∀ x ∈ ds, Expr.WScoped (ctx.hiAt prog.length) x ∧ x.looseBVarsBounded 0 = true)
    (hfree : ∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) (hLds : ∀ x ∈ ds, Expr.LeavesBounded x)
    {nI : Nat} {cty : (Expr md)}
    (hnI : Ix.Kernel.NestInstTypeOk ctx (ctx.hiAt prog.length) ⟨n, us, ds⟩ nI cty)
    (hisl : is.length = nI) {grp : List (Key md × (Expr md))}
    (hsc : ProgScoped ctx prog') (hmem : n ∈ grp.map (·.1))
    {ts : List (PosTree md)}
    (hfrD : PosD (Ix.Kernel.opsJ O.ops) env ctx Rc (.frame prog' us ds grp) ts)
    (ihf : FrameMono mp φ ctx prog' us ds grp) : MonoOn R wa := by
  have hds0 : ∀ x ∈ ds, Expr.WScoped (ctx.hiAt 0) x := fun x hx =>
    Ix.Kernel.WScoped.of_fvarsBelow (hdsw x hx).1 (Ix.Kernel.Expr.fvarB_le (hfree x hx))
  obtain ⟨D, hD, mm, hmm, hn, hk⟩ := keyPos_of_frame mp hcov (key := ⟨n, us, ds⟩) hsc hmem hfrD
    ihf (fun x hx => ⟨hds0 x hx, (hdsw x hx).2⟩) hLds
  change D.member mm = n at hn
  subst hn
  obtain ⟨cv, caps, hf⟩ := (mp.lfp_ok D hD).2.1.1 mm hmm
  have hle0 : ctx.hiAt 0 ≤ ctx.hiAt prog.length := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
  have hle0d : ctx.hiAt 0 ≤ dep := Nat.le_trans hle0 hhid
  -- the parameters' readings at the two depths
  obtain ⟨fa, vs, hfa, hsp, -⟩ := denoteMeta_mkAppN_inv hwa
  obtain ⟨hul, -⟩ := Rules.denoteMeta_const_arityK hf hfa
  change us.length = cv.levelParams.length at hul
  obtain ⟨hnd, hlenP, hpos⟩ := hk cv caps hf hul
  obtain ⟨vs₁, vs₂, -, hsp₁, -⟩ := DenoteMetaSpine.split _ hsp
  obtain ⟨dsa0, hdsa0, -⟩ := DenoteMetaSpine.unlift (m := mp.base2) (φ := φ) hle0d hds0 hsp₁
  obtain ⟨dsa, hdsa, -⟩ := DenoteMetaSpine.unlift (m := mp.base2) (φ := φ) hhid
    (fun x hx => (hdsw x hx).1) hsp₁
  -- the index count
  obtain ⟨-, hids, -⟩ := n2_link mp hD hmm hcov.find hnI hf hnd hul hlenP hdsw hdsa
  -- the key's positivity at the enclosing relation seen at the block's depth
  have hR00 := hR.dropBase hhid
  have hC0 : ∀ x ∈ ds, CtxOkP mp.base2 φ (ctx.hiAt 0) (Δa.drop (dep - ctx.hiAt 0)) x :=
    fun x hx => hC.drop hle0d fun l hl =>
      ⟨leaves_mkAppN_arg (List.mem_append_left _ hx) hl,
        Ix.Kernel.Expr.fvarLeaves_lt_of_wscoped (hds0 x hx) l hl⟩
  refine monoOn_of_famLe mp hD hmm hf hle0d hwa hlenP.symm (by rw [hids, hisl]) hds0 hdsa0
    hR.dom hgr hisC fun ρ ρ' hr => ?_
  exact (hpos _ _ hR00 (by rw [List.length_drop, hC.1]; omega) hC0 dsa0 hdsa0 _ _
    ⟨ρ, ρ', hr, rfl, rfl⟩).1

/-! ## THE INDUCTION -/

/-- **THE DERIVATION IS MONOTONE**: every judgment of
a positivity derivation reads monotonically in the holes, by induction
on the derivation (see the module docstring). -/
theorem posD_mono {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env)
    (hin : ∀ ψ, RulesInputs V mp.base2 ψ) {ctx : (NestCtx md)} {O : RulesOps md} {Rc : NestCtorNf md → Prop} :
    ∀ {j : (PosJ md)} {ts : List (PosTree md)}, PosD (Ix.Kernel.opsJ O.ops) env ctx Rc j ts →
      MonoJ mp φ ctx O j := by
  intro j ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro _ hhi hfr Δa ea R hC hea hgr hR
    exact mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw _ wa hwa _ =>
      (ConstOn.of_noBVar hR.agree (denoteMeta_noBVar_of_nestOcc dep w hfrw.1 hhi hocc hwa)).monoOn
  | @pi prog dep kb e a b bm k nb ts hw hocc ha hb ihb =>
    intro hcov hhi hfr Δa ea R hC hea hgr hR
    refine mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw hCw wa hwa hgw => ?_
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hwa
    obtain ⟨hws, hbb, hLb⟩ := hfrw
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hA : ConstOn R ta := ConstOn.of_noBVar hR.agree
      (denoteMeta_noBVar_of_nestOcc dep a hws.1 hhi ha hta)
    obtain ⟨hgA, hgB⟩ := WellDenotedV.hoist_pi (V := V) hgw
    have hCop := CtxOkP.openS hCw.forallE_ty hCw.forallE_body hta hgA
    exact MonoOn.pi 0 _ hA (ihb hcov (by omega) (frame_open2 hws.1 hbb.1 hws.2 hbb.2 hLa hLbd)
      hCop hba hgB (hR.under hhi hA.monoOn))
  | @hole prog dep kb e w i ty hw hocc hfn hlo hhi' hlen hfree =>
    intro _ hhi hfr Δa ea R hC hea hgr hR
    refine mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw hCw wa hwa hgw => ?_
    have hspine := Expr.mkAppN_getApp w
    rw [hfn] at hspine
    rw [← hspine] at hwa
    obtain ⟨fa, vs, hfa, hsp, rfl⟩ := denoteMeta_mkAppN_inv hwa
    rw [denoteMeta_fvar] at hfa
    cases hfa
    have hwsargs : ∀ a ∈ w.getAppArgs, Expr.WScoped dep a := by
      have h0 := hfrw.1
      rw [← hspine] at h0
      exact (wScoped_mkAppN _ h0).2
    have hlenv := DenoteMetaSpine.length_eq hsp
    have hvs := constOn_spine hR.agree hhi hsp fun a ha => ⟨hwsargs a ha, hfree a ha⟩
    have ht : i - ctx.nP < ctx.names.length := by
      simp only [Ix.Kernel.NestCtx.hiAt] at hhi'; omega
    have hh := hR.member (i - ctx.nP) ht
    rw [show dep - 1 - (ctx.nP + (i - ctx.nP)) = dep - 1 - i by omega, ← hlen, hlenv] at hh
    exact MonoOn.holeApp hh hvs
  | @frameHole prog dep kb e w i ty h hw hocc hfn hlo hhi' hk hfree har =>
    intro _ hhi hfr Δa ea R hC hea hgr hR
    refine mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw hCw wa hwa hgw => ?_
    have hspine := Expr.mkAppN_getApp w
    rw [hfn] at hspine
    rw [← hspine] at hwa
    obtain ⟨fa, vs, hfa, hsp, rfl⟩ := denoteMeta_mkAppN_inv hwa
    rw [denoteMeta_fvar] at hfa
    cases hfa
    have hwsargs : ∀ a ∈ w.getAppArgs, Expr.WScoped dep a := by
      have h0 := hfrw.1
      rw [← hspine] at h0
      exact (wScoped_mkAppN _ h0).2
    have hvs := constOn_spine hR.agree hhi hsp fun a ha => ⟨hwsargs a ha, hfree a ha⟩
    have hh := hR.frame (i - ctx.hiAt 0) h hk vs.length (by
      rw [← DenoteMetaSpine.length_eq hsp]; exact har)
    rw [show dep - 1 - (ctx.hiAt 0 + (i - ctx.hiAt 0)) = dep - 1 - i by omega] at hh
    exact MonoOn.holeApp hh hvs
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds _ hnI
      hhead _ hfrD ihf =>
    intro hcovk hhid hfr Δa ea R hC hea hgr hR
    have hcov := hcovk rfl
    refine mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw hCw wa hwa hgw => ?_
    obtain ⟨cv, caps, hfc⟩ := nestContainer_find hq
    rw [hcov.find] at hfc
    have hsort : cv.HasInstSort := by
      obtain ⟨cv', caps', hf', -, -, hcty', s', hs', -⟩ := hnI
      rw [hcov.find, hfc] at hf'
      obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
      exact ⟨us, w.getAppArgs.take nPc, cty, s', hcty', hs'⟩
    obtain ⟨D, hD, mm, hmm, hn⟩ := hcov.cover n cv caps hfc hsort hnm hquot
    subst hn
    obtain ⟨lps, hlps, hlenP0, hcvl, hnL0⟩ := contBlock_facts mp hcov hD hmm hfc hq
    have hspine := Expr.mkAppN_getApp w
    rw [hfn] at hspine
    generalize hargs : w.getAppArgs = args at hspine hlen hidx hds hnI hfrD ihf
    subst hspine
    rw [← List.take_append_drop nPc args] at hwa hCw
    have hdl : (args.take nPc).length = nPc := by rw [List.length_take]; omega
    have hwsargs := (wScoped_mkAppN _ hfrw.1).2
    have hdsw : ∀ x ∈ args.take nPc, Expr.WScoped (ctx.hiAt prog.length) x ∧
        x.looseBVarsBounded 0 = true := fun x hx =>
      ⟨Ix.Kernel.WScoped.of_fvarsBelow (hwsargs x (List.mem_of_mem_take hx))
        (Ix.Kernel.Expr.fvarB_le (hds x hx).2), Ix.Kernel.Expr.bvarB_le (Nat.le_of_eq (hds x hx).1)⟩
    have hLds : ∀ x ∈ args.take nPc, Expr.LeavesBounded x := fun x hx l hl =>
      hfrw.2.2 l (leaves_mkAppN_arg (List.mem_of_mem_take hx) hl)
    have hisC : ∀ isa, DenoteMetaSpine mp.base2.acval env φ dep (args.drop nPc) isa →
        ∀ v ∈ isa, ConstOn R v := fun isa hisa =>
      constOn_spine hR.agree hhid hisa fun a ha => ⟨hwsargs a (List.mem_of_mem_drop ha), hidx a ha⟩
    have hisl : (args.drop nPc).length = nI := by rw [List.length_drop]; omega
    obtain ⟨fa, vs, hfa, -, -⟩ := denoteMeta_mkAppN_inv hwa
    obtain ⟨hul, -⟩ := Rules.denoteMeta_const_arityK hfc hfa
    change us.length = cv.levelParams.length at hul
    rw [hcvl] at hul
    have hhead' : D.member mm = (grp.headD default).1 := by
      cases grp with
      | nil => simp at hhead
      | cons p ps =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        rw [List.headD_cons, hhead]
    exact contNew_mono mp hcov hhid hD hmm hlps hul hdsw hLds
      (fun ψ => by rw [hdl]; exact hlenP0 ψ) (by rw [hdl]; exact hnL0) hwa hCw hgw hR hisC hnI
      hisl hhead' ihf
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds
      _ hnI hmem hfrD ihf =>
    intro hcovk hhid hfr Δa ea R hC hea hgr hR
    have hcov := hcovk rfl
    refine mono_of_whnf hin hw hfr hC hea hgr hR.dom fun hfrw hCw wa hwa hgw => ?_
    have hspine := Expr.mkAppN_getApp w
    rw [hfn] at hspine
    generalize hargs : w.getAppArgs = args at hspine hlen hidx hds hnI hfrD ihf
    subst hspine
    rw [← List.take_append_drop nPc args] at hwa hCw
    have hdl : (args.take nPc).length = nPc := by rw [List.length_take]; omega
    have hwsargs := (wScoped_mkAppN _ hfrw.1).2
    have hle0 : ctx.hiAt 0 ≤ ctx.hiAt prog.length := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
    have hdsw : ∀ x ∈ args.take nPc, Expr.WScoped (ctx.hiAt prog.length) x ∧
        x.looseBVarsBounded 0 = true := fun x hx =>
      ⟨Ix.Kernel.WScoped.of_fvarsBelow (hwsargs x (List.mem_of_mem_take hx))
        (Ix.Kernel.Expr.fvarB_le (Nat.le_trans (hds x hx).2 hle0)),
        Ix.Kernel.Expr.bvarB_le (Nat.le_of_eq (hds x hx).1)⟩
    have hLds : ∀ x ∈ args.take nPc, Expr.LeavesBounded x := fun x hx l hl =>
      hfrw.2.2 l (leaves_mkAppN_arg (List.mem_of_mem_take hx) hl)
    have hisC : ∀ isa, DenoteMetaSpine mp.base2.acval env φ dep (args.drop nPc) isa →
        ∀ v ∈ isa, ConstOn R v := fun isa hisa =>
      constOn_spine hR.agree hhid hisa fun a ha => ⟨hwsargs a (List.mem_of_mem_drop ha), hidx a ha⟩
    have hisl : (args.drop nPc).length = nI := by rw [List.length_drop]; omega
    exact contHit_mono mp hcov hhid hwa hCw hgw hR hisC hdsw (fun x hx => (hds x hx).2) hLds hnI
      hisl (Ix.Kernel.ProgScoped.nil (ctx := ctx)) hmem hfrD ihf
  | @frame prog us ds grp ctors ts hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih =>
    exact frame_mono mp hin hne hnd hinst hgrp hctors hkty hwalk ih
  | ctorsNil =>
    intro _ _ Δ R _ Q _ _ x hx
    exact nomatch hx
  | @ctorsCons prog hi us ds names holes cv nF cs crest ty sv ks nds cur ts ts' hnd hcrest hty hsort
      htele hu4 hres hidx hrest hrec ihtele ihrest =>
    intro hcov hhi Δ R hR Q hprem hQ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨ca, hfr, hC, hca, hgr⟩ :=
        hprem (cv, nF) crest (hQ _ List.mem_cons_self) hcrest ⟨ty, hty⟩
      refine ⟨nodup_of_levelParamNodup hnd, crest, ca, cur, hcrest, hca, hres, hidx, ?_⟩
      have := ihtele (fun _ => hcov) (by omega) hfr hC hca hgr hR
      rw [hhi] at this
      simpa using this
    · exact ihrest hcov hhi hR Q hprem (fun y hy => hQ y (List.mem_cons_of_mem _ hy)) x hx
  | teleNil =>
    intro _ _ hfr Δa ca R _ hca _ hR
    exact ⟨hR.agree, hca, hfr.1⟩
  | @teleCons prog base nF j a b bm k nd ks nds res ts ts' ha hb iha ihb =>
    intro hcovk hhi hfr Δa ca R hC hca hgr hR
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hca
    obtain ⟨hws, hbb, hLb⟩ := hfr
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    obtain ⟨hgA, hgB⟩ := WellDenotedV.hoist_pi (V := V) hgr
    have hA := iha (fun hk => hcovk ⟨k, List.mem_cons_self, hk⟩) hhi ⟨hws.1, hbb.1, hLa⟩
      hC.forallE_ty hta hgA hR
    have hCop := CtxOkP.openS hC.forallE_ty hC.forallE_body hta hgA
    have hfr' := frame_open2 hws.1 hbb.1 hws.2 hbb.2 hLa hLbd
    rw [show base + j + 1 = base + (j + 1) by omega] at hCop hfr' hba
    have hrest := ihb (fun ⟨k', hk', hkf⟩ => hcovk ⟨k', List.mem_cons_of_mem _ hk', hkf⟩)
      (by omega) hfr' hCop hba hgB
      (by rw [show base + (j + 1) = base + j + 1 by omega]; exact hR.under hhi hA)
    rw [show base + j + (nF + 1) = base + (j + 1) + nF by omega]
    exact ⟨hA, hrest⟩
  | seed => trivial

/-! ## The member constructor -/

/-- **The result's reading, its indices constant** along the relation: a
member-hole head with hole-free indices (the member constructor's result
check), read at a depth above the block's own. -/
theorem resultIdxConst_of_resultAt {m : EnvModel V env} {ctx : (NestCtx md)} {D : Nat} {res : (Expr md)}
    (hD : ctx.hiAt 0 ≤ D) (hhead : Ix.Kernel.nestResHead res = true)
    (hok : res.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    {R : FrameRel V} {r : AnnotTerm} (hres : ResultAt m φ ctx.nP (ctx.hiAt 0) D res R r) :
    ResultIdxConst R r := by
  obtain ⟨hag, hrd, hws⟩ := hres
  have hspine := Expr.mkAppN_getApp res
  rw [← hspine] at hrd hws
  obtain ⟨fa, vs, hfa, hsp, rfl⟩ := denoteMeta_mkAppN_inv hrd
  have hfa' : ∃ i, fa = .bvar i := by
    unfold Ix.Kernel.nestResHead at hhead
    split at hhead
    · rename_i heq
      rw [heq, denoteMeta] at hfa
      exact ⟨_, (Option.some.inj hfa).symm⟩
    · exact nomatch hhead
  obtain ⟨i, rfl⟩ := hfa'
  refine ⟨i, vs, rfl, ?_⟩
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  have hwsargs := (wScoped_mkAppN _ hws).2
  exact constOn_spine hag hD hsp (fun a ha => ⟨hwsargs a ha, hok a ha⟩)

end Ix.Kernel.Model
