import IxVM_A_Refinement.Ordinary.ExtractPositivityAndClasses
import IxVM_A_Refinement.Decl.NativeFront

/-! # Bridging circuit-level positivity and class traces to `PositivityAndClassesRun` at `ScopedCtx`

Connects the circuit-level trace extractors in `ExtractPositivityAndClasses.lean`
(`PosAugTrace`, `PosFieldsTrace`, `UniformOccsTrace`, `NestedAuxTrace`, `AuxClassesTrace`,
`AuxCtorsTrace`) to `PosAugSemantic`, `PosFieldsSemantic`, `nestUniformOk`, `ContKeyOk`,
`ClassMajorOk`, `checkBlockClasses_ok`, `checkBlockPositivity_ok`, `nestSeeds_classSeeds_ok`,
and `checkBlockPositivity_memberFree` at a store-consistent `Core.ScopedCtx`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement
open IxVM.Refinement.Core (KExpr KKey KLevel bmeta ixAddr addrTy kexprEnum kexprListEnum addrListEnum)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000

/-! ## Section 1: Scoped-context oracle bridges and trace heap monotonicity -/

/-- An observed call whose child-call list satisfies `Core.CoreGood cS`. -/
def ObsCoreGood (cS : Core.ScopedCtx) (name : String) (args : List SV)
    (h : Heap F) (r : SV) (h' : Heap F) : Prop :=
  ∃ cs, ObsFn W name args h r h' cs ∧ Core.CoreGood cS cs

theorem ObsCoreGood.of_sub {cS : Core.ScopedCtx} {name : String} {args : List SV}
    {h h' : Heap F} {r : SV} {cs calls : List (Call F)}
    (ev : ObsFn W name args h r h' cs)
    (hgood : Core.Good cS.toCtx calls)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hall : ∀ cl, cS.allowed cl) :
    ObsCoreGood cS name args h r h' :=
  ⟨cs, ev, Core.CoreGood.ofRaw (hgood.sub hsub) (fun cl _ => hall cl)⟩

theorem ObsCoreGood.toObserved {cS : Core.ScopedCtx} {name : String} {args : List SV}
    {h h' : Heap F} {r : SV} (hobs : ObsCoreGood cS name args h r h') :
    Observed name args h r h' := by
  obtain ⟨cs, ev, _⟩ := hobs
  exact ⟨cs, ev⟩

theorem ObsCoreGood.heap_extends {cS : Core.ScopedCtx} {name : String} {args : List SV}
    {h h' : Heap F} {r : SV} (hobs : ObsCoreGood cS name args h r h') :
    Heap.Extends h h' := by
  obtain ⟨_, ev, _⟩ := hobs
  exact ev.heap_extends

theorem Observed.heap_extends {name : String} {args : List SV}
    {h h' : Heap F} {r : SV} (hobs : Observed name args h r h') :
    Heap.Extends h h' := by
  obtain ⟨_, ev⟩ := hobs
  exact ev.heap_extends

theorem PosAugTrace.heap_extends {calls : List (Call F)} {rc blocks : SV} {d : Nat}
    {types dom nonOrd : SV} {h h' : Heap F}
    (tr : PosAugTrace calls rc blocks d types dom nonOrd h h') : Heap.Extends h h' := by
  induction tr with
  | free hzero => exact hzero.heap_extends
  | whnfFree hdom _ hwhnf hw =>
    exact hdom.heap_extends.trans (hwhnf.heap_extends.trans hw.heap_extends)
  | pi hdom _ hwhnf hw _ _ hidom hcons _ ih =>
    have e5 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
    exact hdom.heap_extends.trans (hwhnf.heap_extends.trans
      (hw.heap_extends.trans (hidom.heap_extends.trans (e5.trans ih))))
  | memberApp hdom _ hwhnf hw _ _ _ hspine _ hci _ hmem hlen hvalid =>
    exact hdom.heap_extends.trans (hwhnf.heap_extends.trans (hw.heap_extends.trans
      (hspine.heap_extends.trans (hci.heap_extends.trans
        (hmem.heap_extends.trans (hlen.heap_extends.trans hvalid.heap_extends))))))
  | contApp hdom _ hwhnf hw _ _ _ hspine _ hci _ hnotMem _ halen hge hdrop hidxFree hauxCont =>
    exact hdom.heap_extends.trans (hwhnf.heap_extends.trans (hw.heap_extends.trans
      (hspine.heap_extends.trans (hci.heap_extends.trans (hnotMem.heap_extends.trans
        (halen.heap_extends.trans (hge.heap_extends.trans
          (hdrop.heap_extends.trans (hidxFree.heap_extends.trans hauxCont.heap_extends)))))))))

theorem PosFieldsTrace.heap_extends {calls : List (Call F)} {rc blocks types ty : SV}
    {h h' : Heap F}
    (tr : PosFieldsTrace calls rc blocks types ty h h') : Heap.Extends h h' := by
  induction tr with
  | forallE _ haug hnonOrd hcons _ ih =>
    have e23 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
    rcases hnonOrd with ⟨_, rfl⟩ | ⟨_, hbv⟩
    · exact haug.heap_extends.trans (e23.trans ih)
    · exact haug.heap_extends.trans (hbv.heap_extends.trans (e23.trans ih))
  | letE _ hinst _ ih =>
    exact hinst.heap_extends.trans ih
  | other _ _ _ => exact Heap.Extends.refl _

theorem UniformOccsTrace.heap_extends {members nl np depth args e : SV} {h h' : Heap F}
    (tr : UniformOccsTrace members nl np depth args e h h') : Heap.Extends h h' := by
  induction tr with
  | bvar _ | srt _ | lit _ => exact Heap.Extends.refl _
  | constOther _ hnotMem => exact hnotMem.heap_extends
  | constMember _ hmem _ hge hlvls hbvars =>
    exact hmem.heap_extends.trans (hge.heap_extends.trans
      (hlvls.heap_extends.trans hbvars.heap_extends))
  | app _ hcons _ hnil _ ihf iha =>
    have e1 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
    have e3 : Heap.Extends _ _ := hnil ▸ Heap.Extends.snoc _ _
    exact e1.trans (ihf.trans (e3.trans iha))
  | lam _ hnil₁ _ _ hnil₂ _ iht ihb =>
    have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
    exact e1.trans (iht.trans (e3.trans ihb))
  | forallE _ hnil₁ _ _ hnil₂ _ iht ihb =>
    have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
    exact e1.trans (iht.trans (e3.trans ihb))
  | letE _ hnil₁ _ hnil₂ _ _ hnil₃ _ iht ihv ihb =>
    have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
    have e5 : Heap.Extends _ _ := hnil₃ ▸ Heap.Extends.snoc _ _
    exact e1.trans (iht.trans (e3.trans (ihv.trans (e5.trans ihb))))
  | proj _ hnil _ ihx =>
    have e1 : Heap.Extends _ _ := hnil ▸ Heap.Extends.snoc _ _
    exact e1.trans ihx

theorem NestedAuxTrace.heap_extends {block flat off derived : SV} {h h' : Heap F}
    (tr : NestedAuxTrace block flat off derived h h') : Heap.Extends h h' := by
  obtain ⟨_, _, _, _, hrec, hcnt₁, hcnt₂, hall⟩ := tr
  exact hrec.heap_extends.trans (hcnt₁.heap_extends.trans
    (hcnt₂.heap_extends.trans hall.heap_extends))

theorem AuxCtorsTrace.heap_extends {rc block params args levels level owner slot count j : SV}
    {h h' : Heap F} (tr : AuxCtorsTrace rc block params args levels level owner slot count j h h') :
    Heap.Extends h h' := by
  induction tr with
  | done _ => exact Heap.Extends.refl _
  | step _ _ hcprj _ hinstL hinstP hsort hrec hnil hcons hplen hpos huniv _ _ ih =>
    obtain ⟨_, hpos⟩ := hpos
    have e5 : Heap.Extends _ _ := hnil ▸ Heap.Extends.snoc _ _
    have e6 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
    rcases huniv with ⟨_, hEq⟩ | ⟨_, _, hchk⟩
    · rw [hEq] at ih
      exact hcprj.heap_extends.trans (hinstL.heap_extends.trans (hinstP.heap_extends.trans
        (hsort.heap_extends.trans (hrec.heap_extends.trans (e5.trans (e6.trans
          (hplen.heap_extends.trans (hpos.toPosFieldsTrace.heap_extends.trans ih))))))))
    · exact hcprj.heap_extends.trans (hinstL.heap_extends.trans (hinstP.heap_extends.trans
        (hsort.heap_extends.trans (hrec.heap_extends.trans (e5.trans (e6.trans
          (hplen.heap_extends.trans (hpos.toPosFieldsTrace.heap_extends.trans
            (hchk.heap_extends.trans ih)))))))))

theorem AuxClassesTrace.heap_extends {rc block params blockLevel entries : SV} {h h' : Heap F}
    (tr : AuxClassesTrace rc block params blockLevel entries h h') : Heap.Extends h h' := by
  induction tr with
  | nil _ => exact Heap.Extends.refl _
  | skip _ _ ih => exact ih
  | aux _ _ hci _ hlvlsLen hargsLen _ htele hinstL hinstP hnilBlk hconsBlk hment hsort hlevel hlvlEq hctors _ ih =>
    have e5a : Heap.Extends _ _ := hnilBlk ▸ Heap.Extends.snoc _ _
    have e5b : Heap.Extends _ _ := hconsBlk ▸ Heap.Extends.snoc _ _
    exact hci.heap_extends.trans (hlvlsLen.heap_extends.trans (hargsLen.heap_extends.trans
      (htele.heap_extends.trans (hinstL.heap_extends.trans (hinstP.heap_extends.trans
        (e5a.trans (e5b.trans (hment.heap_extends.trans (hsort.heap_extends.trans
          (hlevel.heap_extends.trans (hlvlEq.heap_extends.trans
            (hctors.heap_extends.trans ih))))))))))))

/-- Bridge `KernelWhnf::whnf` at `cS : Core.ScopedCtx` to `rulesJ.whnf`. -/
theorem scoped_whnf_rulesJ {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hobs : ObsCoreGood cS "KernelWhnf::whnf" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e) :
    ∃ te', Core.Tm cS.κ d Γ h' 0 te' r ∧ rulesJ.whnf cS.env d te te' := by
  obtain ⟨cs, ev, hgood⟩ := hobs
  exact Decl.scoped_core_whnf hrc hty hsc hef hlf hgood ev hte

/-- Bridge `KernelWhnf::whnf` at `cS : Core.ScopedCtx` to `(oracleOps T).whnf` when `T.wh` pins
the observed reduct. -/
theorem scoped_whnf_oracleOps {T : OracleTables} {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hobs : ObsCoreGood cS "KernelWhnf::whnf" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e)
    (hpin : ∀ te', Core.Tm cS.κ d Γ h' 0 te' r → rulesJ.whnf cS.env d te te' →
      T.wh cS.env d te = some te') :
    ∃ te', Core.Tm cS.κ d Γ h' 0 te' r ∧
      rulesJ.whnf cS.env d te te' ∧
      (oracleOps T).whnf cS.env d te = .ok te' := by
  obtain ⟨te', htm', hred⟩ := scoped_whnf_rulesJ hrc hty hsc hef hlf hobs hte
  exact ⟨te', htm', hred, oracleOps_whnf_of_some (hpin te' htm' hred)⟩

/-- Bridge `KernelInfer::k_infer` at `cS : Core.ScopedCtx` to `rulesJ.infer` and `oracleOps T`. -/
theorem scoped_infer_oracleOps {T : OracleTables} {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hobs : ObsCoreGood cS "KernelInfer::k_infer" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e) :
    ∃ tt, Core.Tm cS.κ d Γ h' 0 tt r ∧
      rulesJ.infer cS.env d te tt ∧
      ∃ ty, (oracleOps T).inferType cS.env d te = .ok ty := by
  obtain ⟨cs, ev, hgood⟩ := hobs
  obtain ⟨tt, htm, hinf⟩ := Decl.scoped_core_infer hrc hty hsc hef hlf hgood ev hte
  exact ⟨tt, htm, hinf, oracleOps_inferType_exists (T := T) ⟨tt, hinf⟩⟩

/-- Bridge `KernelInfer::k_ensure_sort` at `cS : Core.ScopedCtx` to `rulesJ.infer` and `rulesJ.sort`. -/
theorem scoped_ensure_sort_rulesJ {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hobs : ObsCoreGood cS "KernelInfer::k_ensure_sort" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e) :
    ∃ stype u ℓ,
      rulesJ.infer cS.env d te stype ∧
      rulesJ.sort cS.env d stype u ∧
      KernelLevels.RepKLevel h' ℓ r ∧
      Core.LvEq u ℓ := by
  obtain ⟨cs, ev, hgood⟩ := hobs
  exact Decl.scoped_core_ensure_sort hrc hty hsc hef hlf hgood ev hte

/-- Bridge `KernelInfer::k_ensure_sort` at `cS : Core.ScopedCtx` to `(oracleOps T).inferType`
and `(oracleOps T).ensureSort` when `T.inf` pins the inferred sort type. -/
theorem scoped_ensure_sort_oracleOps {T : OracleTables} {cS : Core.ScopedCtx} {Γ : Nat → KExpr}
    {d : Nat} {rc types e r : SV} {h h' : Heap F} {te : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hobs : ObsCoreGood cS "KernelInfer::k_ensure_sort" [rc, e, types] h r h')
    (hte : Core.Tm cS.κ d Γ h 0 te e)
    (hpinInf : ∀ stype u, rulesJ.infer cS.env d te stype → rulesJ.sort cS.env d stype u →
      T.inf cS.env d te = some stype) :
    ∃ stype u u' ℓ,
      (oracleOps T).inferType cS.env d te = .ok stype ∧
      (oracleOps T).ensureSort cS.env d stype = .ok u' ∧
      rulesJ.infer cS.env d te stype ∧
      rulesJ.sort cS.env d stype u ∧
      KernelLevels.RepKLevel h' ℓ r ∧
      Core.LvEq u ℓ := by
  obtain ⟨stype, u, ℓ, hinf, hsrt, hℓ, heq⟩ :=
    scoped_ensure_sort_rulesJ hrc hty hsc hef hlf hobs hte
  have hinfOk : (oracleOps T).inferType cS.env d te = .ok stype := by
    unfold oracleOps; dsimp only; rw [hpinInf stype u hinf hsrt]
  obtain ⟨u', hsrtOk⟩ := oracleOps_ensureSort_exists (T := T) ⟨u, hsrt⟩
  exact ⟨stype, u, u', ℓ, hinfOk, hsrtOk, hinf, hsrt, hℓ, heq⟩

/-! ## Section 2: `PosAugTrace` → `PosAugSemantic` and `PosFieldsTrace` → `PosFieldsSemantic` at `ScopedCtx` -/

private theorem tm_not_forallE_of_load {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p v : SV}
    (rep : Core.Tm κ d Γ h k E p)
    (hload : loadValue h p = .ok v)
    (hnotPi : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Forall" vs)
    (hnotLet : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Let" vs) :
    ∀ a b bm, E ≠ .forallE a b bm := by
  intro a b bm hEq
  cases rep with
  | forallE cell _ _ _ =>
    rw [Core.loadValue_enum_cell cell] at hload
    injection hload with hv
    exact hnotPi [_, _, _] rfl hv.symm
  | letE cell _ _ _ =>
    rw [Core.loadValue_enum_cell cell] at hload
    injection hload with hv
    exact hnotLet [_, _, _] rfl hv.symm
  | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _
  | lam _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ =>
    cases hEq

private theorem stripPis_instantiate1_local :
    ∀ {n : Nat} {e v : Expr .anon} {k : Nat}
      {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ bs' body', (e.instantiate1 v k).stripPis n = some (bs', body')
  | 0, _, _, _, _, _, _ => ⟨[], _, rfl⟩
  | n + 1, .forallE dom b bm, v, k, _, _, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', ih⟩ := stripPis_instantiate1_local (v := v) (k := k + 1) hs
      exact ⟨(dom.instantiate1 v k, bm) :: bs', body', by simp [Expr.instantiate1, Expr.stripPis, ih]⟩
  | _ + 1, .bvar _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .fvar _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .sort _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .const _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .app _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lam _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lit _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

/-- Scoped bridge contract connecting the circuit-level `PosAugTrace` steps (running on `e_raw` at
circuit depth `d_circ`) to the `IxCK` positivity walk (`PosAugSemantic` on `e_nest` at `NestCtx`
depth `dep`) over `oracleOps T` at `cS : Core.ScopedCtx`. -/
structure ScopedPosAugBridge (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (cS : Core.ScopedCtx) (ctx : NestCtx .anon)
    (prog : List (NestHole .anon)) (active : List (NestKey .anon))
    (calls : List (Call F)) (rc blocks : SV) (hStart : Heap F)
    (Rel : Nat → Nat → KExpr → KExpr → Prop) : Prop where
  whnfGood : ∀ {dom types w h₁ h₂},
    ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂ →
    ObsCoreGood cS "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂
  freeBridge : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr} {dom : SV} {h h' : Heap F}
    {e_raw e_nest : KExpr},
    Heap.Extends hStart h →
    Core.Tm cS.κ d_circ Γ h 0 e_raw dom →
    ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h (.field 0) h' →
    Rel d_circ dep e_raw e_nest →
    ∃ w, (oracleOps T).whnf cS.env dep e_nest = .ok w ∧
      w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false
  whnfFreeBridge : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr} {wv : SV} {h₂ h' : Heap F}
    {e_raw w_raw e_nest : KExpr},
    Heap.Extends hStart h₂ →
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    Core.Tm cS.κ d_circ Γ h₂ 0 w_raw wv →
    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ (.field 0) h' →
    Rel d_circ dep e_raw e_nest →
    ∃ w, (oracleOps T).whnf cS.env dep e_nest = .ok w ∧
      w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false
  piBridge : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr} {wv v₂ idom ibody bi : SV}
    {h₂ h₃ h₄ : Heap F} {e_raw a_raw b_raw e_nest : KExpr} {ℓ : KLevel},
    Heap.Extends hStart h₂ →
    rulesJ.whnf cS.env d_circ e_raw (.forallE a_raw b_raw (bmeta ℓ)) →
    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
    v₂ ≠ .field 0 →
    loadValue h₃ wv = .ok (.construct "KernelTypes::KExprNode" "Forall" [idom, ibody, bi]) →
    Core.Tm cS.κ d_circ Γ h₃ 0 a_raw idom →
    Core.Tm cS.κ d_circ Γ h₃ 1 b_raw ibody →
    ObservedIn calls "KernelCheck::expr_mentions_block" [idom, blocks] h₃ (.field 0) h₄ →
    Rel d_circ dep e_raw e_nest →
    ∃ a_nest b_nest bm,
      (oracleOps T).whnf cS.env dep e_nest = .ok (.forallE a_nest b_nest bm) ∧
      (Expr.forallE a_nest b_nest bm).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true ∧
      a_nest.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest))
  memberAppBridge : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr}
    {types wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx tlen r : SV}
    {h₂ h₃ h₄ h₅ h₆ h₇ h' : Heap F} {e_raw w_raw e_nest : KExpr},
    Heap.Extends hStart h₂ →
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    Core.Tm cS.κ d_circ Γ h₂ 0 w_raw wv →
    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
    v₂ ≠ .field 0 →
    loadValue h₃ wv = .ok wn →
    (∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs) →
    ObservedIn calls "KernelTypes::collect_spine" [wv] h₃ (.tuple [head, args]) h₄ →
    loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]) →
    ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅ →
    loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
    ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ (.field 1) h₆ →
    ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [types] h₆ tlen h₇ →
    ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, args, blocks, tlen] h₇ r h' →
    Rel d_circ dep e_raw e_nest →
    ∃ (i : Nat) (w ty : Expr .anon) (hole : NestHole .anon),
      (oracleOps T).whnf cS.env dep e_nest = .ok w ∧
      w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true ∧
      (∀ a b bm, w ≠ .forallE a b bm) ∧
      w.getAppFn = .fvar i ty ∧
      nestHoleAt ctx prog i = some hole ∧
      w.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true ∧
      w.getAppArgs.length + hole.key.ds.length = nestArity ctx hole.key.cname
  contAppBridge : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr}
    {wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx vmem alen dropped : SV}
    {h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h' : Heap F} {e_raw w_raw e_nest : KExpr},
    Heap.Extends hStart h₂ →
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    Core.Tm cS.κ d_circ Γ h₂ 0 w_raw wv →
    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
    v₂ ≠ .field 0 →
    loadValue h₃ wv = .ok wn →
    (∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs) →
    ObservedIn calls "KernelTypes::collect_spine" [wv] h₃ (.tuple [head, args]) h₄ →
    loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]) →
    ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅ →
    loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
    ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ vmem h₆ →
    vmem ≠ .field 1 →
    ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₆ alen h₇ →
    ObservedIn calls "UInt32::less_than_fields" [alen, cnp] h₇ (.field 0) h₈ →
    ObservedIn calls Names.«Lists::drop<&KernelTypes::KExprNode>» [args, cnp] h₈ dropped h₉ →
    ObservedIn calls "KernelCheck::list_any_mentions_block" [dropped, blocks] h₉ (.field 0) h' →
    Rel d_circ dep e_raw e_nest →
    ∃ (nPc nIdx : Nat) (w ctyE : Expr .anon) (n : Key .anon) (usE : List Level)
      (ctors : List (ConstantVal .anon × Nat)),
      (oracleOps T).whnf cS.env dep e_nest = .ok w ∧
      w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true ∧
      (∀ a b bm, w ≠ .forallE a b bm) ∧
      w.getAppFn = .const n usE ∧
      ctx.names.contains n = false ∧
      nestContainer ctx n = some (nPc, ctors) ∧
      nestCtorsResolved ctx.find? n = true ∧
      nPc ≤ w.getAppArgs.length ∧
      (w.getAppArgs.drop nPc).all
        (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true ∧
      n ≠ quotName ∧
      (w.getAppArgs.take nPc).all
        (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) = true ∧
      nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt prog.length)
        ⟨n, usE, w.getAppArgs.take nPc⟩ = .ok (nIdx, ctyE) ∧
      w.getAppArgs.length = nPc + nIdx ∧
      ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ prog active n usE
        (w.getAppArgs.take nPc) nPc ctyE

/-- Turns a circuit-level `PosAugTrace` into `PosAugSemantic` at a store-consistent `Core.ScopedCtx`,
running `Decl.scoped_core_whnf`, `Core.Tm.forallE_of_load`, `Decl.push_binder_types`, and
`Core.Tm.open_body` along every Pi-nesting step. -/
theorem posAugSemantic_of_trace_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {calls : List (Call F)} {rc blocks : SV} {hStart : Heap F}
    {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hb : ScopedPosAugBridge eqLvl T cS ctx prog active calls rc blocks hStart Rel)
    {d : Nat} {types dom nonOrd : SV} {h h' : Heap F}
    (tr : PosAugTrace calls rc blocks d types dom nonOrd h h') :
    ∀ {d_circ dep kb : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr},
      Heap.Extends hStart h →
      Core.RCRep cS.t cS.lim h rc →
      Core.TypesRep cS.κ Γ h d_circ types →
      Core.GhostScoped Γ d_circ →
      Core.Tm cS.κ d_circ Γ h 0 e_raw dom →
      Rel d_circ dep e_raw e_nest →
      PosAugSemantic eqLvl T cS.env ctx prog active calls rc blocks tr dep kb e_nest := by
  induction tr with
  | @free types _ _ _ hzero =>
    intro d_circ dep kb Γ e_raw e_nest hext _ _ _ htm hrel
    obtain ⟨w, hwhnf, hfree⟩ := hb.freeBridge hext htm hzero hrel
    exact PosAugSemantic.free (types := types) (hzero := hzero) hwhnf hfree
  | whnfFree hdom hne hwhnf hw =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e1 := hdom.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ :=
      scoped_whnf_rulesJ (hrc.mono e1) (hty.mono e1) hsc hef hlf (hb.whnfGood hwhnf) (htm.mono e1)
    have hext2 := hext.trans (e1.trans hwhnf.heap_extends)
    obtain ⟨w, hwhnf', hfree⟩ := hb.whnfFreeBridge hext2 hred hw_tm hw hrel
    exact PosAugSemantic.whnfFree (hdom := hdom) (hne := hne) (hwh := hwhnf) (hw := hw)
      hwhnf' hfree
  | pi hdom hne₁ hwhnf hw hne₂ hload hidom hcons hrec ih =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e1 := hdom.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ :=
      scoped_whnf_rulesJ (hrc.mono e1) (hty.mono e1) hsc hef hlf (hb.whnfGood hwhnf) (htm.mono e1)
    have e2 := hwhnf.heap_extends
    have e3 := hw.heap_extends
    obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := (hw_tm.mono e3).forallE_of_load hload
    obtain ⟨a_nest, b_nest, bm, hwhnf', hocc, ha_free, hrel'⟩ :=
      hb.piBridge (hext.trans (e1.trans e2)) hred hw hne₂ hload ha_tm hb_tm hidom hrel
    have e4 := hidom.heap_extends
    have e14 : Heap.Extends _ _ := e1.trans (e2.trans (e3.trans e4))
    obtain ⟨e5, hty', hsc'⟩ :=
      Decl.push_binder_types (ha_tm.mono e4) (hty.mono e14) hsc
    have hb_open : Core.Tm cS.κ (d_circ + 1) (Core.Ghost.extend Γ d_circ a_raw) _ 0
        (b_raw.instantiate1 (.fvar d_circ a_raw)) _ :=
      ((hb_tm.mono (e4.trans e5)).open_body (Core.Ghost.extend_at Γ d_circ a_raw)
        (Core.Ghost.extend_below Γ d_circ a_raw))
    rw [← hcons] at e5 hty' hb_open
    have hsemRec := ih (kb := kb + 1) (hext.trans (e14.trans e5)) (hrc.mono (e14.trans e5)) hty' hsc' hb_open hrel'
    exact PosAugSemantic.pi (hdom := hdom) (hne₁ := hne₁) (hwh := hwhnf) (hw := hw)
      (hne₂ := hne₂) (hload := hload) (hidom := hidom) (hcons := hcons) (hrec := hrec)
      hwhnf' hocc ha_free hsemRec
  | memberApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hmem hlen hvalid =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e1 := hdom.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ :=
      scoped_whnf_rulesJ (hrc.mono e1) (hty.mono e1) hsc hef hlf (hb.whnfGood hwhnf) (htm.mono e1)
    obtain ⟨i, w, ty, hole, hwhnf', hocc, hnotPi, hfn, hhole, hargsFree, harity⟩ :=
      hb.memberAppBridge (hext.trans (e1.trans hwhnf.heap_extends)) hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi
        hmem hlen hvalid hrel
    exact PosAugSemantic.memberApp (hdom := hdom) (hne₁ := hne₁) (hwh := hwhnf) (hw := hw)
      (hne₂ := hne₂) (hloadW := hloadW) (hnotPiV := hnotPiV) (hspine := hspine)
      (hloadH := hloadH) (hci := hci) (hloadCi := hloadCi) (hmem := hmem)
      (hlen := hlen) (hvalid := hvalid) hwhnf' hocc hnotPi hfn hhole hargsFree harity
  | contApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hnotMemV hvmem
      halen hge hdrop hidxFreeV hauxCont =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e1 := hdom.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ :=
      scoped_whnf_rulesJ (hrc.mono e1) (hty.mono e1) hsc hef hlf (hb.whnfGood hwhnf) (htm.mono e1)
    obtain ⟨nPc, nIdx, w, ctyE, n, usE, ctors, hwhnf', hocc, hnotPi, hfn, hnotMem, hcont, hres,
      hlen, hidxFree, hquot, hparamScope, hinst, hfull, hkey⟩ :=
      hb.contAppBridge (hext.trans (e1.trans hwhnf.heap_extends)) hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hnotMemV hvmem
        halen hge hdrop hidxFreeV hrel
    exact PosAugSemantic.contApp (hdom := hdom) (hne₁ := hne₁) (hwh := hwhnf) (hw := hw)
      (hne₂ := hne₂) (hloadW := hloadW) (hnotPiV := hnotPiV) (hspine := hspine)
      (hloadH := hloadH) (hci := hci) (hloadCi := hloadCi) (hnotMemV := hnotMemV)
      (hvmem := hvmem) (halen := halen) (hge := hge) (hdrop := hdrop) (hidxFreeV := hidxFreeV)
      (hauxCont := hauxCont)
      hwhnf' hocc hnotPi hfn hnotMem hcont hres hlen hidxFree hquot
      hparamScope hinst hfull hkey

/-- Direct corollary turning `PosAugTrace` into `PosFieldOk` over `oracleOps T` at `cS`. -/
theorem posFieldOk_of_trace_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {calls : List (Call F)} {rc blocks : SV} {hStart : Heap F}
    {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hb : ScopedPosAugBridge eqLvl T cS ctx prog active calls rc blocks hStart Rel)
    {d d_circ dep kb : Nat} {types dom nonOrd : SV} {h h' : Heap F}
    {Γ : Nat → KExpr} {e_raw e_nest : KExpr}
    (tr : PosAugTrace calls rc blocks d types dom nonOrd h h')
    (hext : Heap.Extends hStart h)
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d_circ types)
    (hsc : Core.GhostScoped Γ d_circ)
    (htm : Core.Tm cS.κ d_circ Γ h 0 e_raw dom)
    (hrel : Rel d_circ dep e_raw e_nest) :
    ∃ fuel₀ : Nat, ∀ {fuel : Nat}, fuel₀ ≤ fuel →
      ∃ k nf, PosFieldOk eqLvl (oracleOps T) cS.env ctx fuel prog active dep kb e_nest k nf :=
  posFieldOk_of_posAugTrace
    (posAugSemantic_of_trace_scoped hef hlf hb tr hext hrc hty hsc htm hrel)

/-- Turns a circuit-level `PosFieldsTrace` into `PosFieldsSemantic` at a store-consistent
`Core.ScopedCtx`, threading `Core.Tm`, `Core.TypesRep`, and `Core.GhostScoped` across both
`Forall` binders and `Let` ζ-steps. -/
theorem posFieldsSemantic_of_trace_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {calls : List (Call F)} {rc blocks : SV}
    {hStart : Heap F} {base : Nat}
    {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hb : ScopedPosAugBridge eqLvl T cS ctx prog active calls rc blocks hStart Rel)
    (hrelPi : ∀ {d_circ dep : Nat} {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta},
      Rel d_circ dep ty_raw (.forallE a_nest b_nest bm) →
      ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw)
    (hrelForall : ∀ {d_circ dep : Nat} {a_raw b_raw a_nest b_nest : KExpr}
      {ℓ : KLevel} {bm : BinderMeta},
      Rel d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm) →
      Rel d_circ dep a_raw a_nest ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest)))
    (hletTm : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {h h₁ : Heap F}
      {v_raw b_raw : KExpr},
      Core.Tm cS.κ d_circ Γ h 0 v_raw v →
      Core.Tm cS.κ d_circ Γ h 1 b_raw b →
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b')
    {types ty : SV} {h h' : Heap F}
    (tr : PosFieldsTrace calls rc blocks types ty h h') :
    ∀ {d_circ nF j : Nat} {Γ : Nat → KExpr} {ty_raw cur : KExpr}
      {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      Heap.Extends hStart h →
      Core.RCRep cS.t cS.lim h rc →
      Core.TypesRep cS.κ Γ h d_circ types →
      Core.GhostScoped Γ d_circ →
      Core.Tm cS.κ d_circ Γ h 0 ty_raw ty →
      Rel d_circ (base + j) ty_raw cur →
      cur.stripPis nF = some (bs, body) →
      PosFieldsSemantic eqLvl T cS.env ctx prog active calls rc blocks base tr nF j cur := by
  induction tr with
  | forallE hload haug hnonOrd hcons hrest ih =>
    intro d_circ nF j Γ ty_raw cur bs body hext hrc hty hsc htm hrel hstrip
    cases nF with
    | zero => exact .zero
    | succ nF' =>
      cases cur with
      | forallE a_nest b_nest bm =>
        simp only [Expr.stripPis] at hstrip
        cases hsb : b_nest.stripPis nF' with
        | none => rw [hsb] at hstrip; cases hstrip
        | some p =>
          obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := htm.forallE_of_load hload
          obtain ⟨hrelA, hrelB⟩ := hrelForall hrel
          have hdomSem := posAugSemantic_of_trace_scoped (kb := 0) hef hlf hb haug hext hrc hty hsc ha_tm hrelA
          have e1 := haug.heap_extends
          have e12 : Heap.Extends _ _ :=
            match hnonOrd with
            | Or.inl ⟨_, hEq⟩ => hEq ▸ Heap.Extends.refl _
            | Or.inr ⟨_, hbv⟩ => hbv.heap_extends
          have e1' := e1.trans e12
          obtain ⟨e2, hty', hsc'⟩ :=
            Decl.push_binder_types (ha_tm.mono e1') (hty.mono e1') hsc
          have hb_open : Core.Tm cS.κ (d_circ + 1) (Core.Ghost.extend Γ d_circ a_raw) _ 0
              (b_raw.instantiate1 (.fvar d_circ a_raw)) _ :=
            ((hb_tm.mono (e1'.trans e2)).open_body (Core.Ghost.extend_at Γ d_circ a_raw)
              (Core.Ghost.extend_below Γ d_circ a_raw))
          rw [← hcons] at e2 hty' hb_open
          have hrelB' : Rel (d_circ + 1) (base + (j + 1))
              (b_raw.instantiate1 (.fvar d_circ a_raw))
              (b_nest.instantiate1 (.fvar (base + j) a_nest)) := by
            simpa only [Nat.add_assoc] using hrelB
          obtain ⟨bs', body', hstrip'⟩ :=
            stripPis_instantiate1_local (v := .fvar (base + j) a_nest) (k := 0) hsb
          have htail := ih (hext.trans (e1'.trans e2)) (hrc.mono (e1'.trans e2)) hty' hsc' hb_open hrelB' hstrip'
          exact PosFieldsSemantic.succ (hload := hload) (hnonOrd := hnonOrd) (hcons := hcons) hdomSem htail
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        simp [Expr.stripPis] at hstrip
  | letE hload hinst hrest ih =>
    intro d_circ nF j Γ ty_raw cur bs body hext hrc hty hsc htm hrel hstrip
    obtain ⟨_, v_raw, b_raw, rfl, _, hv_tm, hb_tm⟩ := htm.letE_of_load hload
    have e1 := hinst.heap_extends
    have htm' := hletTm hv_tm hb_tm hinst
    exact PosFieldsSemantic.skipLet (hload := hload) (hinst := hinst)
      (ih (hext.trans e1) (hrc.mono e1) (hty.mono e1) hsc htm' hrel hstrip)
  | other hload hnotPi hnotLet =>
    intro d_circ nF j Γ ty_raw cur bs body _ _ _ _ htm hrel hstrip
    cases nF with
    | zero => exact .zero
    | succ nF' =>
      cases cur with
      | forallE a_nest b_nest bm =>
        obtain ⟨a_raw, b_raw, bm_raw, hEq⟩ := hrelPi hrel
        exact absurd hEq (tm_not_forallE_of_load htm hload hnotPi hnotLet a_raw b_raw bm_raw)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        simp [Expr.stripPis] at hstrip

/-- Direct corollary turning `PosFieldsTrace` into `FieldsPosOk` over `oracleOps T` at `cS`. -/
theorem fieldsPosOk_of_trace_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {calls : List (Call F)} {rc blocks : SV}
    {hStart : Heap F} {base d_circ nF j : Nat}
    {Rel : Nat → Nat → KExpr → KExpr → Prop}
    {types ty : SV} {h h' : Heap F} {Γ : Nat → KExpr} {ty_raw cur : KExpr}
    {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hb : ScopedPosAugBridge eqLvl T cS ctx prog active calls rc blocks hStart Rel)
    (hrelPi : ∀ {d_circ dep : Nat} {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta},
      Rel d_circ dep ty_raw (.forallE a_nest b_nest bm) →
      ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw)
    (hrelForall : ∀ {d_circ dep : Nat} {a_raw b_raw a_nest b_nest : KExpr}
      {ℓ : KLevel} {bm : BinderMeta},
      Rel d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm) →
      Rel d_circ dep a_raw a_nest ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest)))
    (hletTm : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {h h₁ : Heap F}
      {v_raw b_raw : KExpr},
      Core.Tm cS.κ d_circ Γ h 0 v_raw v →
      Core.Tm cS.κ d_circ Γ h 1 b_raw b →
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b')
    (tr : PosFieldsTrace calls rc blocks types ty h h')
    (hext : Heap.Extends hStart h)
    (hrc : Core.RCRep cS.t cS.lim h rc)
    (hty : Core.TypesRep cS.κ Γ h d_circ types)
    (hsc : Core.GhostScoped Γ d_circ)
    (htm : Core.Tm cS.κ d_circ Γ h 0 ty_raw ty)
    (hrel : Rel d_circ (base + j) ty_raw cur)
    (hstrip : cur.stripPis nF = some (bs, body)) :
    ∃ fuel₀ : Nat, ∀ {fuel : Nat}, fuel₀ ≤ fuel →
      ∃ ks nds res, FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel prog active base nF j cur ks nds res :=
  fieldsPosOk_of_posFieldsTrace
    (posFieldsSemantic_of_trace_scoped hef hlf hb hrelPi hrelForall hletTm
      tr hext hrc hty hsc htm hrel hstrip)

/-! ## Section 3: `UniformOccsTrace` → `nestUniformOk` at `ScopedCtx` -/

private theorem addr_list_contains_zero_local {as : List Bytes.Address} {b : Bytes.Address}
    {xs tgt : SV} {h h' : Heap F} {cs : List (Call F)}
    (hxs : RepList addrListEnum (Bytes.RepAddressRef addrTy) h as xs)
    (htgt : Bytes.RepAddressRef addrTy h b tgt)
    (ev : ObsFn W "KernelCheck::addr_list_contains" [xs, tgt] h (.field 0) h' cs) :
    h' = h ∧ ∀ a ∈ as, ixAddr a ≠ ixAddr b := by
  match Obs.«KernelCheck::addr_list_contains».obs ev with
  | .Nil (ld12 := ld) (he21 := hh) .. =>
    have hnil := Lib.rep_nil_of_load hxs ld
    subst hnil
    exact ⟨hh, fun _ ha => nomatch ha⟩
  | .Cons_n1 (he75 := hr) .. =>
    exact absurd (Aiur.Value.field.inj hr) zero_ne_one
  | .Cons_other (ld12 := ld) (ev54 := ev_eq) (hne78 := hne) (ev87 := ev_rest)
      (hc104 := hc) .. =>
    obtain ⟨z, zs, rfl, hz, hzs⟩ := Lib.rep_cons_of_load hxs ld
    obtain ⟨heq_v, rfl⟩ := Lib.address_eq_spec ev_eq hz htgt
    have hne_addr : ixAddr z ≠ ixAddr b := by
      intro hsame
      have hzb : z = b := Decl.ixAddr_inj hsame
      rw [ite_eq_left hzb] at heq_v
      exact hne heq_v
    obtain ⟨hh, hrest⟩ := addr_list_contains_zero_local hzs htgt ev_rest
    refine ⟨hh, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hne_addr
    · exact hrest a ha'
termination_by cs.length
decreasing_by
  simp only [hc, List.length_cons, List.length_append]
  omega

/-- A `constOther` leaf of `UniformOccsTrace` certifies that the constant key is outside
`ctx.names` whenever `memberAddrs` covers every address keyed into `ctx.names`. -/
theorem uniformOccs_constOther_not_mem {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {Γ : Nat → KExpr} {depth : Nat} {memberAddrs : List Bytes.Address}
    {members e addr us : SV} {h h' : Heap F} {E : KExpr}
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : RepList addrListEnum (Bytes.RepAddressRef addrTy) h memberAddrs members)
    (hE : Decl.TmExact cS.κ 0 Γ h depth E e)
    (hload : loadValue h e = .ok (.construct kexprEnum "Const" [addr, us]))
    (hnotMem : Observed "KernelCheck::addr_list_contains" [members, addr] h (.field 0) h') :
    ∃ (a : Bytes.Address) (ls : List KLevel),
      E = .const (cS.κ (ixAddr a)) ls ∧ cS.κ (ixAddr a) ∉ ctx.names := by
  obtain ⟨a, ls, rfl, ha, _⟩ := hE.const_of_load hload
  obtain ⟨_, ev⟩ := hnotMem
  obtain ⟨_, hun⟩ := addr_list_contains_zero_local hmembers ha ev
  refine ⟨a, ls, rfl, ?_⟩
  intro hmem
  obtain ⟨b, hb, hba⟩ := hcover a hmem
  exact hun b hb hba

/-- A `constMember` leaf of `UniformOccsTrace` certifies `nP ≤ depth` (from
`UInt32::less_than_fields`) and `us = (List.range nl).map .param` (from
`KernelCheck::assert_lvls_are_params`). -/
theorem uniformOccs_constMember_spec {nl nP depth : Nat}
    {us : List KLevel} {pus r₁ : SV} {h₁ h₂ h₃ : Heap F} {cs : List (Call F)}
    (hnl_lt : nl < 4294967296)
    (hnP_lt : nP < 4294967296)
    (hdepth_lt : depth < 4294967296)
    (hge : Observed "UInt32::less_than_fields" [.field (depth : F), .field (nP : F)] h₁ (.field 0) h₂)
    (hbnd : IxVM.Consistency.Bounded cs)
    (hus : KernelLevels.RepKLevelList h₂ us pus)
    (hlvls : ObsFn W "KernelCheck::assert_lvls_are_params"
      [pus, .field (nl : F), .field 0] h₂ r₁ h₃ cs) :
    nP ≤ depth ∧ us = (List.range nl).map .param := by
  obtain ⟨_, ev_lt⟩ := hge
  obtain ⟨_, _, hiff, _, _⟩ := Lib.less_than_fields_field ev_lt
  have hvalD : ZMod.val (depth : F) = depth :=
    ZMod.val_natCast_of_lt (Nat.lt_trans hdepth_lt (by decide))
  have hvalP : ZMod.val (nP : F) = nP :=
    ZMod.val_natCast_of_lt (Nat.lt_trans hnP_lt (by decide))
  have hnotLt : ¬ depth < nP := by
    intro hlt
    have h1 : (Aiur.Value.field (0 : F) : SV) = .field 1 :=
      hiff.mpr (by rw [hvalD, hvalP]; exact hlt)
    exact zero_ne_one (Aiur.Value.field.inj h1)
  obtain ⟨hus_eq, _⟩ := Decl.assert_lvls_are_params_spec nl 0 (by omega) hbnd hus hlvls
  refine ⟨by omega, ?_⟩
  simpa using hus_eq

/-- Connects an observed `UniformOccsTrace` for a constructor `cv` at `cS : Core.ScopedCtx` to
`nestUniformOk ctx cv = true`. -/
theorem nestUniformOk_of_uniformOccsTrace_scoped {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {cv : ConstantVal .anon} {members nl np args e : SV} {h h' : Heap F}
    {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon}
    (_hctx : cS.env.find? = ctx.find?)
    (_htr : UniformOccsTrace members nl np (.field 0) args e h h')
    (hdoms : cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false)
    (hstrip : cv.type.stripPis ctx.nP = some (bs, body))
    (hcrest : ∀ crest, nestRootCanon ctx cv = some crest → crest.nestOcc ctx.names 0 0 = false) :
    nestUniformOk ctx cv = true :=
  nestUniformOk_of_uniform hdoms hstrip hcrest

/-- Connects per-constructor `UniformOccsTrace` witnesses at `cS : Core.ScopedCtx` to
`nestUniform (m := CheckM .anon) ctx ctorss = .ok ()`. -/
theorem nestUniform_of_uniformOccsTraces_scoped {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {ctorss : List (List (ConstantVal .anon × Nat))} {members nl np : SV}
    (hctx : cS.env.find? = ctx.find?)
    (htraces : ∀ cs ∈ ctorss, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) :
    nestUniform (m := CheckM .anon) ctx ctorss = .ok () := by
  apply nestUniform_ok
  intro cs hcs c hc
  obtain ⟨e, args, h, h', tr, hdoms, ⟨bs, body, hstrip⟩, hcrest⟩ := htraces cs hcs c hc
  exact nestUniformOk_of_uniformOccsTrace_scoped hctx tr hdoms hstrip hcrest

/-! ## Section 4: `AuxClassesTrace` / `AuxCtorsTrace` → `ClassMajorOk` / `ContKeyOk` at `ScopedCtx` -/

/-- Extracts `rulesJ.infer` and `rulesJ.sort` from an auxiliary class's `KernelInfer::k_ensure_sort`
step in `AuxClassesTrace` at `cS : Core.ScopedCtx`. -/
theorem auxClass_ensure_sort_scoped {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc former params rsort : SV} {h₅ h₆ : Heap F} {formerE : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h₅ rc)
    (hty : Core.TypesRep cS.κ Γ h₅ d params)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hsort : ObsCoreGood cS "KernelInfer::k_ensure_sort" [rc, former, params] h₅ rsort h₆)
    (hformer : Core.Tm cS.κ d Γ h₅ 0 formerE former) :
    ∃ stype u ℓ,
      rulesJ.infer cS.env d formerE stype ∧
      rulesJ.sort cS.env d stype u ∧
      KernelLevels.RepKLevel h₆ ℓ rsort ∧
      Core.LvEq u ℓ :=
  scoped_ensure_sort_rulesJ hrc hty hsc hef hlf hsort hformer

/-- Extracts `rulesJ.infer` and `rulesJ.sort` from an auxiliary constructor's
`KernelInfer::k_ensure_sort` step in `AuxCtorsTrace` at `cS : Core.ScopedCtx`. -/
theorem auxCtor_ensure_sort_scoped {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc body params rsort : SV} {h₃ h₄ : Heap F} {bodyE : KExpr}
    (hrc : Core.RCRep cS.t cS.lim h₃ rc)
    (hty : Core.TypesRep cS.κ Γ h₃ d params)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hsort : ObsCoreGood cS "KernelInfer::k_ensure_sort" [rc, body, params] h₃ rsort h₄)
    (hbody : Core.Tm cS.κ d Γ h₃ 0 bodyE body) :
    ∃ stype u ℓ,
      rulesJ.infer cS.env d bodyE stype ∧
      rulesJ.sort cS.env d stype u ∧
      KernelLevels.RepKLevel h₄ ℓ rsort ∧
      Core.LvEq u ℓ :=
  scoped_ensure_sort_rulesJ hrc hty hsc hef hlf hsort hbody

/-- Turns an `AuxClassesTrace` witness at `cS : Core.ScopedCtx` into an outside `ClassMajorOk`
obligation over `oracleOps T`. -/
theorem classMajorOk_outside_of_auxClasses_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockShape .anon} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params : List (Expr .anon)} {key : ClassKey .anon}
    {nPc : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
    {rc block paramsV blockLevelV entries : SV} {h h' : Heap F}
    (htr : AuxClassesTrace rc block paramsV blockLevelV entries h h')
    (hnotMem : key.ind ∉ p.memberNames)
    (hquot : key.ind ≠ quotName)
    (hctors : targetCtorsOf (mkFEnv cS.env) key.ind = some (nPc, ctors))
    (hres : nestCtorsResolved cS.env.find? key.ind = true)
    (hlen : (key.ds.take nPc).length = nPc)
    (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p.memberNames 0 0) = true)
    (hfind : cS.env.find? key.ind = some (.indInfo cvI capsI))
    (hinst : instPisWith (key.ds.take nPc)
      (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sI)
    (hequiv : eqLvl sI p.resSort = .ok true)
    (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer cS.env p.nP x t)
    (happInf : ∃ t, rulesJ.infer cS.env p.nP
      (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
    ClassMajorOk eqLvl T cS.env p ctorsAs params key :=
  classMajorOk_outside_of_auxClass htr hnotMem hquot hctors hres hlen hscope hnest
    hfind hinst hsort hequiv hpinInf happInf

/-- Turns an `AuxCtorsTrace` witness plus per-constructor `PosFieldsTrace` / `ScopedPosAugBridge`
data at `cS : Core.ScopedCtx` into `∃ fuel, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel prog active n us ds nPc cty`. -/
theorem contKeyOk_of_auxCtors_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {n : Key .anon} {us : List Level}
    {ds : List (Expr .anon)} {nPc : Nat} {cty tyInf : Expr .anon}
    {grp : List (Key .anon × Expr .anon)} {ctors : List (ConstantVal .anon × Nat)}
    {calls : List (Call F)}
    {rc block paramsV argsV levelsV levelV ownerV slotV countV jV blocks : SV}
    {hStart h h' : Heap F} {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hauxCtors : AuxCtorsTrace rc block paramsV argsV levelsV levelV ownerV slotV countV jV h h')
    (hnotAct : active.contains ⟨n, us, ds⟩ = false)
    (hgrow : nestGrowGroupAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt (nestWalkStack ctx prog ds).length)
      us ds (nestFrameMates ctx n) [(n, cty)] = .ok grp)
    (hinf : (oracleOps T).inferType cS.env (ctx.hiAt (nestWalkStack ctx prog ds).length)
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) = .ok tyInf)
    (hctors : nestGroupCtors (m := CheckM .anon) ctx nPc (grp.map (·.1)) = .ok ctors)
    (hb : ScopedPosAugBridge eqLvl T cS ctx
      ((grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx prog ds)
      (grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active)
      calls rc blocks hStart Rel)
    (hrelPi : ∀ {d_circ dep : Nat} {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta},
      Rel d_circ dep ty_raw (.forallE a_nest b_nest bm) →
      ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw)
    (hrelForall : ∀ {d_circ dep : Nat} {a_raw b_raw a_nest b_nest : KExpr}
      {ℓ : KLevel} {bm : BinderMeta},
      Rel d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm) →
      Rel d_circ dep a_raw a_nest ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest)))
    (hletTm : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {hc h₁ : Heap F}
      {v_raw b_raw : KExpr},
      Core.Tm cS.κ d_circ Γ hc 0 v_raw v →
      Core.Tm cS.κ d_circ Γ hc 1 b_raw b →
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] hc b' h₁ →
      Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b')
    (hctorTraces : ∀ c ∈ ctors,
      let prog' := (grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx prog ds
      let active' := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active
      let hi' := ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length
      let holes' := grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx prog ds).length + i) ty
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ crest ty u types tyV hc hc' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV hc hc',
          Heap.Extends hStart hc ∧
          nestCrest (grp.map (·.1)) us ds holes'
            (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest ∧
          (oracleOps T).inferType cS.env hi' crest = .ok ty ∧
          (oracleOps T).ensureSort cS.env hi' ty = .ok u ∧
          Core.RCRep cS.t cS.lim hc rc ∧
          Core.TypesRep cS.κ Γ hc d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ hc 0 ty_raw tyV ∧
          Rel d_circ hi' ty_raw crest ∧
          crest.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel prog' active' hi' c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds hi' cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi') = true) :
    ∃ fuel : Nat, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel prog active n us ds nPc cty := by
  apply contKeyOk_of_auxCtorsTrace hauxCtors hnotAct hgrow hinf hctors
  intro c hc
  obtain ⟨hnodup, crest, ty, u, types, tyV, hc₀, hc₁, d_circ, Γ, ty_raw, bs, body, tr,
    hextC, hcrest, hinfC, hsortC, hrcC, htyC, hscC, htmC, hrelC, hstripC, hpost⟩ := hctorTraces c hc
  have hsem := posFieldsSemantic_of_trace_scoped hef hlf hb hrelPi hrelForall hletTm
    tr hextC hrcC htyC hscC htmC
    (show Rel d_circ ((ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length) + 0) ty_raw crest from
      by rw [Nat.add_zero]; exact hrelC)
    hstripC
  exact ⟨hnodup, crest, ty, u, types, tyV, hc₀, hc₁, tr, hcrest, hinfC, hsortC, hsem, hpost⟩

/-! ## Section 5: Stage assembly (`checkBlockClassesAt`, `checkBlockPositivityAt`, `nestSeedsAt`, `memberFree`) at `ScopedCtx` -/

/-- Assembles `checkBlockClassesAt eqLvl (oracleOps T) ... = .ok (rd, Ms)` at `cS : Core.ScopedCtx`
from member-prefix alignment and outside `AuxClassesTrace` witnesses. -/
theorem checkBlockClasses_of_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockShape .anon} {params : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {rd : ClassRead .anon}
    (hnd : p.memberNames.Nodup)
    (hread : classRead p.nP (classNPcOf p (mkFEnv cS.env)) p.recs = some rd)
    (hkeyScope : ∀ k ∈ rd.classes,
      ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hkeyAnnot : ∀ k ∈ rd.classes, ∀ x ∈ (classKeyCanon params k).ds,
      ∃ x', rulesJ.annot cS.env p.nP x x')
    (hlen : p.k ≤ rd.classes.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p.k → rd.classes[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ rd.classes.drop p.k, k.ind ∉ p.memberNames)
    (hmajor : ∀ k ∈ rd.classes, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate cS.env p.nP) = .ok ds' →
      ClassMajorOk eqLvl T cS.env p ctorsAs params { classKeyCanon params k with ds := ds' }) :
    ∃ Ms : List (TargetMajor .anon),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv cS.env) cS.env p params ctorsAs = .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      ∀ (i : Nat) (k : ClassKey .anon), rd.classes[i]? = some k →
        ∃ M, Ms[i]? = some M ∧ M.ind = k.ind ∧ M.lvls = k.lvls ∧
          M.member = p.memberNames.findIdx? (· == k.ind) :=
  extract_checkBlockClasses_ok hnd hread hkeyScope hkeyAnnot hlen hpref hsuff hmajor

/-- Assembles `checkBlockPositivityAt eqLvl rootFuel (oracleOps T) ... = .ok (kinds, nfs, pos)` at
`cS : Core.ScopedCtx` from `UniformOccsTrace` and `PosFieldsTrace` witnesses. -/
theorem checkBlockPositivity_of_traces_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {calls : List (Call F)} {rc members nl np : SV} {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas cS.env.find? = .ok (ctx, holes))
    (hrelPi : ∀ {d_circ dep : Nat} {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta},
      Rel d_circ dep ty_raw (.forallE a_nest b_nest bm) →
      ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw)
    (hrelForall : ∀ {d_circ dep : Nat} {a_raw b_raw a_nest b_nest : KExpr}
      {ℓ : KLevel} {bm : BinderMeta},
      Rel d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm) →
      Rel d_circ dep a_raw a_nest ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest)))
    (hletTm : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {h h₁ : Heap F}
      {v_raw b_raw : KExpr},
      Core.Tm cS.κ d_circ Γ h 0 v_raw v →
      Core.Tm cS.κ d_circ Γ h 1 b_raw b →
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b')
    (hunifTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false))
    (hposTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
          ScopedPosAugBridge eqLvl T cS ctx [] [] calls rc blocks h Rel ∧
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
          (oracleOps T).inferType cS.env (ctx.hiAt 0) crest = .ok ty ∧
          (oracleOps T).ensureSort cS.env (ctx.hiAt 0) ty = .ok u ∧
          Core.RCRep cS.t cS.lim h rc ∧
          Core.TypesRep cS.κ Γ h d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ h 0 ty_raw tyV ∧
          Rel d_circ (ctx.hiAt 0) ty_raw crest ∧
          crest.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel [] [] (ctx.hiAt 0)
              c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hsorts : ∀ (rootFuel : Expr .anon → Nat)
        (outss : List (List (List NestFieldKind × Expr .anon))),
      ctorsAs.length = outss.length →
      (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        ctorsAs[m]? = some cs → outss[m]? = some os →
        CtorsPosOk eqLvl (oracleOps T) cS.env ctx rootFuel [] [] (ctx.hiAt 0)
          (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
      ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
        ctorsAs[m]? = some cs →
        ∀ (os : List (List NestFieldKind × Expr .anon)),
          outss[m]? = some os →
          ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
          ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
            o.2.allLevelParamsDefined ctx.lps = true ∧
            ∃ xq : List (Expr .anon) × Expr .anon,
              openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
              ∀ j < c.2, ∃ fv ty u,
                xq.1[j]? = some fv ∧
                (oracleOps T).inferType cS.env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                (oracleOps T).ensureSort cS.env (ctx.hiAt 0 + j) ty = .ok u ∧
                ((Level.isEquiv ctx.sort .zero == some true) = false →
                  ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∃ (rootFuel : Expr .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon))) (pos : NestState .anon),
      checkBlockPositivityAt eqLvl rootFuel (oracleOps T) cS.env cS.env.find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      pos.active = [] := by
  apply extract_checkBlockPositivity_ok (eqLvl := eqLvl) (T := T) (env₁ := cS.env) (find? := cS.env.find?)
    (p := p) (cvTas := cvTas) (ctorsAs := ctorsAs) (ctx := ctx) (holes := holes)
    (calls := calls) (rc := rc) (members := members) (nl := nl) (np := np)
    hctx hunifTraces _ hsorts
  intro cs hcs c hc
  obtain ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body, tr,
    hb, hcrest, hinfC, hsortC, hrcC, htyC, hscC, htmC, hrelC, hstripC, hpost⟩ :=
    hposTraces cs hcs c hc
  have hsem := posFieldsSemantic_of_trace_scoped hef hlf hb hrelPi hrelForall hletTm
    tr (Heap.Extends.refl h) hrcC htyC hscC htmC
    (show Rel d_circ (ctx.hiAt 0 + 0) ty_raw crest from by rw [Nat.add_zero]; exact hrelC)
    hstripC
  exact ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', tr, hcrest, hinfC, hsortC, hsem, hpost⟩

/-- Unified assembly of `checkBlockClassesAt`, `checkBlockPositivityAt`, `nestSeedsAt`, and
`Inductives.Gate.memberFree` over `oracleOps T` at a store-consistent `cS : Core.ScopedCtx`,
supplying the middle-stage obligations of `declBlockRunJ_of_stages`. -/
theorem positivity_and_classes_of_scoped {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} {rd : ClassRead .anon}
    {calls : List (Call F)} {rc block paramsV blockLevelV entries members nl np : SV}
    {hAux hAux' : Heap F}
    {Rel : Nat → Nat → KExpr → KExpr → Prop}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hnd : p.memberNames.Nodup)
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas cS.env.find? = .ok (ctx, holes))
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hread : classRead p.nP (classNPcOf p.toBlockShape (mkFEnv cS.env)) p.recs = some rd)
    (hkeyScope : ∀ k ∈ rd.classes,
      ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hkeyAnnot : ∀ k ∈ rd.classes, ∀ x ∈ (classKeyCanon ctx.params k).ds,
      ∃ x', rulesJ.annot cS.env p.nP x x')
    (hlen : p.toBlockShape.k ≤ rd.classes.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p.toBlockShape.k → rd.classes[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ rd.classes.drop p.toBlockShape.k, k.ind ∉ p.memberNames)
    (hmajor : ∀ k ∈ rd.classes, ∀ ds' : List (Expr .anon),
      (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate cS.env p.nP) = .ok ds' →
      ClassMajorOk eqLvl T cS.env p.toBlockShape ctorsAs ctx.params
        { classKeyCanon ctx.params k with ds := ds' })
    (hrelPi : ∀ {d_circ dep : Nat} {ty_raw a_nest b_nest : KExpr} {bm : BinderMeta},
      Rel d_circ dep ty_raw (.forallE a_nest b_nest bm) →
      ∃ a_raw b_raw bm_raw, ty_raw = .forallE a_raw b_raw bm_raw)
    (hrelForall : ∀ {d_circ dep : Nat} {a_raw b_raw a_nest b_nest : KExpr}
      {ℓ : KLevel} {bm : BinderMeta},
      Rel d_circ dep (.forallE a_raw b_raw (bmeta ℓ)) (.forallE a_nest b_nest bm) →
      Rel d_circ dep a_raw a_nest ∧
      Rel (d_circ + 1) (dep + 1)
        (b_raw.instantiate1 (.fvar d_circ a_raw))
        (b_nest.instantiate1 (.fvar dep a_nest)))
    (hletTm : ∀ {d_circ : Nat} {Γ : Nat → KExpr} {v b b' : SV} {h h₁ : Heap F}
      {v_raw b_raw : KExpr},
      Core.Tm cS.κ d_circ Γ h 0 v_raw v →
      Core.Tm cS.κ d_circ Γ h 1 b_raw b →
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      Core.Tm cS.κ d_circ Γ h₁ 0 (Core.instShift v_raw 0 b_raw) b')
    (hunifTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false))
    (hposTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
          ScopedPosAugBridge eqLvl T cS ctx [] [] calls rc blocks h Rel ∧
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
          (oracleOps T).inferType cS.env (ctx.hiAt 0) crest = .ok ty ∧
          (oracleOps T).ensureSort cS.env (ctx.hiAt 0) ty = .ok u ∧
          Core.RCRep cS.t cS.lim h rc ∧
          Core.TypesRep cS.κ Γ h d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ h 0 ty_raw tyV ∧
          Rel d_circ (ctx.hiAt 0) ty_raw crest ∧
          crest.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel [] [] (ctx.hiAt 0)
              c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hsorts : ∀ (rootFuel : Expr .anon → Nat)
        (outss : List (List (List NestFieldKind × Expr .anon))),
      ctorsAs.length = outss.length →
      (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        ctorsAs[m]? = some cs → outss[m]? = some os →
        CtorsPosOk eqLvl (oracleOps T) cS.env ctx rootFuel [] [] (ctx.hiAt 0)
          (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
      ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
        ctorsAs[m]? = some cs →
        ∀ (os : List (List NestFieldKind × Expr .anon)),
          outss[m]? = some os →
          ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
          ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
            o.2.allLevelParamsDefined ctx.lps = true ∧
            ∃ xq : List (Expr .anon) × Expr .anon,
              openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
              ∀ j < c.2, ∃ fv ty u,
                xq.1[j]? = some fv ∧
                (oracleOps T).inferType cS.env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                (oracleOps T).ensureSort cS.env (ctx.hiAt 0 + j) ty = .ok u ∧
                ((Level.isEquiv ctx.sort .zero == some true) = false →
                  ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort))
    (houtside : ∀ (Ms : List (TargetMajor .anon)),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) →
      ∀ M ∈ Ms, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ cvC capsC ty sL F,
          ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
          s.1.lvls.length = cvC.levelParams.length ∧
          (cvC.type.stripPis s.1.ds.length).isSome = true ∧
          instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
          ty.piBinders.2 = .sort sL ∧
          ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
          eqLvl sL ctx.sort = .ok true ∧
          ContKeyOk eqLvl (oracleOps T) cS.env ctx F
            [] [] s.1.cname s.1.lvls s.1.ds s.2 ty)
    (hwhnfFree : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
      e.occDeep p.memberNames = false → w.occDeep p.memberNames = false)
    (hlenP : ctx.params.length = ctx.nP)
    (hparamsFree : ∀ x ∈ ctx.params, x.occDeep p.memberNames = false)
    (hholesFree : ∀ x ∈ holes, x.occDeep p.memberNames = false)
    (hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false) :
    ∃ (Ms : List (TargetMajor .anon))
      (rootFuel : Expr .anon → Nat)
      (seedFuel : NestKey .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon)))
      (pos st : NestState .anon),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      checkBlockPositivityAt eqLvl rootFuel (oracleOps T) cS.env cS.env.find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      nestSeedsAt eqLvl seedFuel (oracleOps T) cS.env ctx (classSeeds ctx holes Ms) pos = .ok st ∧
      Inductives.Gate.memberFree p.memberNames (outss.map (·.map (·.2))).flatten = .ok ∧
      pos.active = [] ∧
      st.active = [] := by
  obtain ⟨Ms, hcls, hMsLen, _⟩ :=
    checkBlockClasses_of_scoped (eqLvl := eqLvl) (T := T) (cS := cS) (p := p.toBlockShape)
      (params := ctx.params) (ctorsAs := ctorsAs) (rd := rd)
      hnd hread hkeyScope hkeyAnnot hlen hpref hsuff hmajor
  obtain ⟨rootFuel, outss, pos, hpos, hposAct⟩ :=
    checkBlockPositivity_of_traces_scoped hef hlf hctx hrelPi hrelForall hletTm
      hunifTraces hposTraces hsorts
  obtain ⟨seedFuel, st, hseeds, hstAct⟩ :=
    extract_nestSeeds_classSeeds_ok haux hposAct (houtside Ms hcls)
  have hmemFree :=
    extract_checkBlockPositivity_memberFree hctx hpos hwhnfFree hlenP hparamsFree hholesFree
      hctorsNoFv
  exact ⟨Ms, rootFuel, seedFuel, outss, pos, st, hcls, hMsLen, hpos, hseeds, hmemFree, hposAct, hstAct⟩

/-! ## Axiom audit -/

#guard_kernel_axioms IxVM_A.Ordinary.ObsCoreGood.of_sub [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ObsCoreGood.toObserved [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ObsCoreGood.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.Observed.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosAugTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosFieldsTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformOccsTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.NestedAuxTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.AuxCtorsTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.AuxClassesTrace.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scoped_whnf_rulesJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scoped_whnf_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scoped_infer_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scoped_ensure_sort_rulesJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scoped_ensure_sort_oracleOps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posAugSemantic_of_trace_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posFieldOk_of_trace_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posFieldsSemantic_of_trace_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldsPosOk_of_trace_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformOccs_constOther_not_mem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformOccs_constMember_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestUniformOk_of_uniformOccsTrace_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestUniform_of_uniformOccsTraces_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxClass_ensure_sort_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxCtor_ensure_sort_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_outside_of_auxClasses_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.contKeyOk_of_auxCtors_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockClasses_of_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockPositivity_of_traces_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.positivity_and_classes_of_scoped [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
