import IxVM_A_Refinement.Assembly.ModeledRecsHelpers
import IxVM_A_Refinement.Assembly.PlainTypingUse
import IxVM_A_Refinement.Binding.ClosureUnitDispatch

/-! # Checked-route step for modeled recursor blocks (binding and typing)

Assembles `ModeledRecsPrepared` into IxCK's `UniformRecsChecked rulesJW`, steps the unified
ZFC model (`EnvModelNU.modeledRecs`) alongside the store/load/companion clause
(`FoldClauseWith.modeledRecsStep`), and exports both endpoints' modeled recursor block steps:

1. `Typing.ModeledRecsPrepared.uniformRecsChecked`: packages `ModeledRecsPrepared` into
   `UniformRecsChecked rulesJW env P.spec ⟨P.new ++ env.consts⟩`.
2. `Typing.modeledRecs_step_core`: preserves `FoldClauseWith` at the same registry `Reg` for
   any target store `E` holding `R_use`'s records and `E₀`'s blobs.
3. `Binding.modeledRecsOverStep_of_run`: discharges `ModeledRecsOverStep` for every binding
   group (`R_use := unionBasis R₁`).
4. `Typing.plainTypingUseStore_storeLevelsOk_at_E` and `Typing.walkedUnitStep_modeledRecs`:
   discharges `WalkedUnitStepLP` for every top-walked modeled recursor block
   (`R_use := plainTypingUseStore R E₀ E Top`), preserving `FoldExtraUse`.
-/

universe u

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Assembly
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (Held)
open IxVM.Refinement.Binding.FamilyRecon (StoreLevelsOk StoreIndParamsOk)
open Ix.Kernel (ConstantInfo ConstantVal IndCaps Key Level LevelParam Env EnvExt)
open Ix.Kernel.Semantics (NativeFam)
open Ix.Kernel.Model.Uniform (EnvModelNU UniformRecsChecked rulesJW)

/-! ## Section 1: `UniformRecsChecked` assembly and core fold step -/

/-- Package `ModeledRecsPrepared` directly into `UniformRecsChecked rulesJW`. -/
theorem ModeledRecsPrepared.uniformRecsChecked
    {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env} {env : Env .anon}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (P : ModeledRecsPrepared t E₀ R_use env rb crb rs) :
    UniformRecsChecked (rulesJW (md := .anon)) env P.spec ⟨P.new ++ env.consts⟩ :=
  ⟨P.w, P.env_eq ▸ P.hproof⟩

private theorem constAddrOf_recBlock_cases_step {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} (hmuts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc)
    {x : _root_.Address} (hx : ConstAddrOf rb crb x) :
    ∃ k rc, rs[k]? = some (.recr rc) ∧ x = Core.rprjAddr rb k := by
  rcases hx with ⟨-, hst⟩ | ⟨rs', k, m, hmuts', hget, hxm⟩
  · exact (standalone_not_block hst ⟨rs, hmuts⟩).elim
  · have he : rs' = rs := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hmuts)
    subst he
    obtain ⟨rc, rfl⟩ := hrecrs m (by simpa using Array.mem_of_getElem? hget)
    rcases hxm with rfl | ⟨ind, j, hind, -, -⟩
    · exact ⟨k, rc, hget, rfl⟩
    · cases hind

/-- **Core fold-clause step for a prepared modeled recursor block**: preserves `FoldClauseWith`
at the same registry `Reg` against any target store `E` holding `R_use`'s records and `E₀`'s
blobs. -/
theorem modeledRecs_step_core {L : Env .anon → NativeFam .anon → Prop}
    (hL : LinkLaws L) {t : Ix.Kernel.RoleTable} {E₀ R_use E : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (P : ModeledRecsPrepared t E₀ R_use env rb crb rs)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hdec : Ingress.EnvDecoded E)
    (hR_E : ∀ y c, recordOf R_use y = some c → recordOf E y = some c)
    (hE₀_E_blob : ∀ y b, E₀.blobs.get? y = some b → E.blobs.get? y = some b)
    (hrec : recordOf E rb = some crb) (hmuts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc)
    (hrmems : ∀ i m, rs[i]? = some m →
      recordOf E (IxVM.V05.memberAddr rb i m) = some (memberProjection rb i m))
    (hused₀ : Decl.UsedRefsStored t env crb)
    (hC : FoldClauseWith.{u} L t E lim env Reg) :
    FoldClauseWith.{u} L t E lim ⟨P.new ++ env.consts⟩ Reg := by
  have hsz : ∀ x, ConstAddrOf rb crb x → x.hash.size = 32 := by
    intro x hx
    obtain ⟨k, _, _, rfl⟩ := constAddrOf_recBlock_cases_step hmuts hrecrs hx
    exact Core.projAddr_size _
  have hloads : NewLoads (appCtx ⟨E, env, t, lim⟩ P.new).stored P.new :=
    (P.loadCtx ht htwf hdec hE₀_E_blob hrec hmuts hrecrs hrmems hused₀).newLoads
  exact FoldClauseWith.modeledRecsStep hL hC P.hext
    (fun V _ => EnvModelNU.modeledRecs V (hC.model V) P.uniformRecsChecked)
    P.hstore P.hrecShape P.hlv P.hnewRec hsz (P.hcompanions hdec hR_E) hloads

end IxVM.Refinement.Typing

/-! ## Section 2: Binding-side modeled recursor block step -/

namespace IxVM.Refinement.Binding

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Assembly
open IxVM.Refinement.Typing
open IxVM.Refinement.Binding.FamilyFlat (Held)
open Ix.Kernel (ConstantInfo)
open Ix.Kernel.Semantics (NativeFam)

/-- **Binding-side step for every checked modeled recursor block**: uses `unionBasis R₁` as
the use-closed store and steps `FoldClauseWith` uniformly across all `RecordsFor R₁ E`. -/
theorem modeledRecsOverStep_of_run :
    ∀ calls, AtGroups (BindingRun calls) (ModeledRecsOverStep.{u} FormerOpenTraceAt calls) := by
  intro calls t ρ Rs hrun hall ht g hg6 hg R R' R₁ Ec env envT bAddr A c rs hC ht' hS hH hRc hst
    hcanon hext hndT hprov₁ hnA hc₁ hloaded hblobs hfr hrs_pos hmem hcn hln hkeys hinert hcover
    Reg hnd hcl href hfresh
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  have hC_Ec := hcl Ec hRc (some (valLimit g)) hcn hln
  have hE₀_Ec : ∀ y c', recordOf ρ.E₀ y = some c' → recordOf Ec y = some c' :=
    fun y c' hy => hst.held hy
  have hE₀_Ec_at : ∀ y c', recordOf ρ.E₀ y = some c' → Ix.Cert.recordAt Ec y = some c' :=
    fun y c' hy => recordAt_of_recordOf hRc.1 (hE₀_Ec y c' hy)
  obtain ⟨hR_bas_agree, hR_agree⟩ := unionBasis_agree hRc hE₀_Ec_at
  obtain ⟨hR_le_Ec, -⟩ := unionBasis_le_of_recordsFor hRc
  have hR_cl : UsedClosed (unionBasis R₁) := unionBasis_usedClosed hR_bas_agree hC.closed
  have hR_blob : ∀ y b, ρ.E₀.blobs.get? y = some b → (unionBasis R₁).blobs.get? y = some b :=
    fun y b hb => by rw [unionBasis_blobs]; exact hblobs y b hb
  have hR_lv : FamilyRecon.StoreLevelsOk t ρ.E₀ (Held (unionBasis R₁)) :=
    unionBasis_storeLevelsOk hRc hE₀_Ec hst.runBlob hC.levelsParams
  have hR_lv_Ec : FamilyRecon.StoreLevelsOk t Ec (Held (unionBasis R₁)) :=
    unionBasis_storeLevelsOk_at_Ec hRc hC.levelsParams
  have hR_par : FamilyRecon.StoreIndParamsOk ρ.E₀ (Held (unionBasis R₁)) :=
    unionBasis_storeIndParamsOk hRc hE₀_Ec hC.levelsParams
  have hR_env : ∀ x : _root_.Address, (envT.find? (keyOf t x)).isSome = true →
      Held (unionBasis R₁) x :=
    unionBasis_held_of_prov ht htwf hC.bnd.shape.prelude hR_bas_agree hprov₁
  have hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' →
      recordOf (unionBasis R₁) a = some c' :=
    fun a c' h => recordOf_unionBasis_of_basis R₁ h
  have hprovU : ∀ ci ∈ (claimedEnv envT).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf (unionBasis R₁)) (fun y => (unionBasis R₁).blobs.get? y) a ci := by
    intro ci hci
    rcases hprov₁ ci hci with h1 | h2 | ⟨a, hax, ci₀, hr, hst'⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · have hR₁_U : ∀ y c', recordOf R₁ y = some c' → recordOf (unionBasis R₁) y = some c' :=
        fun y c' hy => recordOf_unionBasis_of_R hR_bas_agree hy
      have hR₁_bU : ∀ y b, R₁.blobs.get? y = some b → (unionBasis R₁).blobs.get? y = some b :=
        fun y b hb => by rw [unionBasis_blobs]; exact hb
      refine Or.inr (Or.inr ⟨a, ?_, ci₀, IxVM.Consistency.ReadsIn.mono hR₁_U hR₁_bU hr, hst'⟩)
      obtain ⟨c₀, hc₀, -⟩ := hr
      intro c' ax hc' hinfo
      have hc'_eq : c' = c₀ := Option.some.inj (hc'.symm.trans (hR₁_U a c₀ hc₀))
      exact hax c₀ ax hc₀ (hc'_eq ▸ hinfo)
  have hused₀ : Decl.UsedRefsStored t envT c :=
    usedRefsStored_of_cover (hcover envT ⟨fun _ h => h, href, hfresh⟩) hinert
  have hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ envT.consts :=
    fun kind ci hci => hext ci (hC.bnd.shape.pins kind ci hci)
  have hRcU : RecordsFor (unionBasis R₁) Ec :=
    ⟨hRc.1, fun a c' ha => recordAt_of_recordOf hRc.1 (hR_le_Ec a c' ha),
     fun x b hb => hRc.2.2.1 x b (by rwa [unionBasis_blobs] at hb), hRc.2.2.2⟩
  obtain ⟨P⟩ := modeledRecs_prepare ht htwf hC_Ec hC.bnd.shape.prelude hRcU hpins hnd hS hH hst
    hfr hrs_pos hmem hused₀ hfresh hkeys hR_agree hR_le_Ec hR_cl hR_blob hR_lv hR_lv_Ec
    hR_par hR_env hR_bas hprovU
  refine ⟨P.new, Reg, P.hnd, P.hfr, ?_, P.hnotOp, P.hreads, P.hnames, P.hext⟩
  intro E hE lim hcl' hll'
  obtain ⟨hU_E, -⟩ := unionBasis_le_of_recordsFor hE
  have hR₁_E : ∀ y c', recordOf R₁ y = some c' → recordOf E y = some c' :=
    fun y c' hy => (recordOf_eq_recordAt_of_decoded hE.1 y).trans (hE.2.1 y c' hy)
  have hE₀_E_blob : ∀ y b, ρ.E₀.blobs.get? y = some b → E.blobs.get? y = some b :=
    fun y b hb => hE.2.2.1 y b (hblobs y b hb)
  have hrecE : recordOf E A = some c := hR₁_E A c hc₁
  have hrmemsE : ∀ i m, rs[i]? = some m →
      recordOf E (IxVM.V05.memberAddr A i m) = some (memberProjection A i m) :=
    fun i m hm => hR₁_E _ _ (hC.closed.2 A c rs hc₁ hfr.muts i m hm).1
  exact modeledRecs_step_core linkLaws_formerOpenTrace P ht htwf hE.1 hU_E hE₀_E_blob
    hrecE hfr.muts hfr.recrs hrmemsE hused₀ (hcl E hE lim hcl' hll')

end IxVM.Refinement.Binding

/-! ## Section 3: Typing-side modeled recursor block step -/

namespace IxVM.Refinement.Typing

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Assembly
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (Held)
open IxVM.Refinement.Binding.FamilyRecon (StoreLevelsOk UnitLevelsAndParamsOk)
open Ix.Kernel (ConstantInfo)
open Ix.Kernel.Semantics (NativeFam)

/-- `StoreLevelsOk t E (Held (plainTypingUseStore R E₀ E Top))` directly over the target store `E`. -/
theorem plainTypingUseStore_storeLevelsOk_at_E
    {calls : List (Call F)} {bAddrW : _root_.Address}
    {t : Ix.Kernel.RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {E : Ixon.Env}
    (hWc : Claim.TopWalkCore calls bAddrW t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hctx : StepCtx.{u} calls t R envT E₀ E)
    (hLP : StoreLevelsParams t R) :
    StoreLevelsOk t E (Held (plainTypingUseStore R E₀ E Top)) := by
  let R_use := plainTypingUseStore R E₀ E Top
  have hb : Bounded calls := (hctx.good envT lim).2
  have hR_E : ∀ a c, recordOf R a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.recordsFor.2.1 a c h)
  have hE₀_E : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.runRecord a c h)
  have hBas_E : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans
      (recordAt_E_of_basisStore hctx.recordsFor h)
  have hlv_R : StoreLevelsOk t E (Held R) := (hLP E hR_E).1
  have htop_unit : ∀ a c, Top a → Claim.SourceSafe E₀ a → recordOf E a = some c →
      UnitLevelsAndParamsOk t E a c := by
    intro a c hTa hSafe hcE
    obtain ⟨c', hc', hchk⟩ := hWc.checked a hTa
    have heq : c' = c := Option.some.inj ((hE₀_E a c' hc').symm.trans hcE)
    subst heq
    have hU : Binding.UnitCheckedAt calls bAddrW t E₀ a lim := by
      rcases hchk with ⟨ms, hms, hmem⟩ | h1
      · exact Or.inr ⟨c', ms, hc', hms, hmem⟩
      · exact Or.inl h1
    exact Binding.FamilyRecon.unitCheckedAt_unitLevelsAndParamsOk_blob
      hWc.runStore hb hc' (hSafe c' hc').1 hU
  have hbas_owner : ∀ a c p cb, recordOf StoreInhabit.basisStore a = some c →
      Ix.Cert.ownerOf a c = p → recordOf E p = some cb →
      recordOf StoreInhabit.basisStore p = some cb := by
    intro a c p cb hba hown hcbE
    have ho : Held StoreInhabit.basisStore p := hown ▸ (StoreInhabit.store_usedClosed.1 a c hba).1
    obtain ⟨cb', hcb'⟩ := Option.isSome_iff_exists.mp ho
    have heq : cb' = cb := Option.some.inj ((hBas_E p cb' hcb').symm.trans hcbE)
    exact heq ▸ hcb'
  have htop_owner : ∀ a c p cb, Top a → Claim.SourceSafe E₀ a → recordOf E a = some c →
      IsProj c → Ix.Cert.ownerOf a c = p → recordOf E p = some cb →
      Top p ∧ Claim.SourceSafe E₀ p := by
    intro a c p cb hTa hSafe hcE hp hown hcbE
    obtain ⟨c₀, hc₀⟩ := hG.record a hTa
    have heq : c₀ = c := Option.some.inj ((hE₀_E a c₀ hc₀).symm.trans hcE)
    subst heq
    have hTp : Top p := hown ▸ (hG.owner a c₀ hTa hc₀ hp).1
    obtain ⟨cb₀, hcb₀, hca⟩ := hG.projMember a c₀ hTa hc₀ hp
    have hlog_cb : InLogic cb₀ := (hSafe c₀ hc₀).2 cb₀ hcb₀
    have hcb_muts : ∃ ms, cb₀.info = .muts ms := by
      rcases hca with ⟨heqa, hst⟩ | ⟨ms, -, -, hms, -⟩
      · rw [← heqa] at hcb₀
        have e' := Option.some.inj (hcb₀.symm.trans hc₀)
        rw [e'] at hst
        exact (standalone_not_proj hst hp).elim
      · exact ⟨ms, hms⟩
    obtain ⟨ms, hms⟩ := hcb_muts
    refine ⟨hTp, fun cb' hcb' => ?_⟩
    have hcb₀' : recordOf E₀ p = some cb₀ := hown ▸ hcb₀
    have e' := Option.some.inj (hcb'.symm.trans hcb₀'); subst cb'
    refine ⟨hlog_cb, fun cb₂ hcb₂ => ?_⟩
    have ho : Ix.Cert.ownerOf p cb₀ = p := by simp [Ix.Cert.ownerOf, hms]
    rw [ho] at hcb₂
    rw [Option.some.inj (hcb₂.symm.trans hcb₀')]; exact hlog_cb
  have hcases : ∀ a c, Held R_use a → recordOf E a = some c →
      Held R a ∨
      recordOf StoreInhabit.basisStore a = some c ∨
      (Top a ∧ Claim.SourceSafe E₀ a) ∨
      (∃ D cD ms, Top D ∧ Claim.SourceSafe E₀ D ∧ recordOf E₀ D = some cD ∧ cD.info = .muts ms ∧
        ∃ i m, ms[i]? = some m ∧
          ((a = IxVM.V05.memberAddr D i m ∧ c = memberProjection D i m) ∨
           ∃ ind j, m = .indc ind ∧ j < ind.ctors.size ∧
             a = IxVM.V05.ctorAddr D i j ∧ c = constructorProjection D i j)) := by
    intro a c ha hcE
    obtain ⟨cU, hcU⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨hSa, hcU_E⟩ := (Binding.recordOf_restrict (fun _ => Binding.recordsAt_consts) cU).mp hcU
    have heq : cU = c := Option.some.inj (hcU_E.symm.trans hcE)
    subst heq
    rcases hSa with hRa | hBa | hTop | ⟨D, cD, ms, hTD, hSafeD, hcD, hms, i, m, hm, hproj⟩
    · exact Or.inl hRa
    · obtain ⟨cB, hcB⟩ := Option.isSome_iff_exists.mp hBa
      have e' : cB = cU := Option.some.inj ((hBas_E a cB hcB).symm.trans hcE)
      exact Or.inr (Or.inl (e' ▸ hcB))
    · exact Or.inr (Or.inr (Or.inl hTop))
    · have hmem := hG.members D cD ms hTD hcD hms i m hm
      rcases hproj with rfl | ⟨ind, j, hmind, hj, rfl⟩
      · have e' : cU = memberProjection D i m :=
          Option.some.inj (hcE.symm.trans (hE₀_E _ _ hmem.1))
        exact Or.inr (Or.inr (Or.inr ⟨D, cD, ms, hTD, hSafeD, hcD, hms, i, m, hm, Or.inl ⟨rfl, e'⟩⟩))
      · have e' : cU = constructorProjection D i j :=
          Option.some.inj (hcE.symm.trans (hE₀_E _ _ (hmem.2 ind j hmind hj)))
        exact Or.inr (Or.inr (Or.inr ⟨D, cD, ms, hTD, hSafeD, hcD, hms, i, m, hm,
          Or.inr ⟨ind, j, hmind, hj, rfl, e'⟩⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `defnVal`
    intro a c d ha hcE hci hdk
    rcases hcases a c ha hcE with hRa | hBa | ⟨hTa, hSafe⟩ | ⟨D, cD, ms, _, _, _, _, i, m, _, hproj⟩
    · exact hlv_R.defnVal a c d hRa hcE hci hdk
    · exact (Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hBa).defnVal d hci hdk
    · exact (htop_unit a c hTa hSafe hcE).defnVal d hci hdk
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hci; cases m <;> cases hci
      · rw [hc_eq] at hci; cases hci
  · -- `dPrjVal`
    intro a c p cb ms d ha hcE hci hcbE hms hi hdk
    rcases hcases a c ha hcE with hRa | hBa | ⟨hTa, hSafe⟩ | ⟨D, cD, msD, hTD, hSafeD, hcD, hmsD, i, m, _, hproj⟩
    · exact hlv_R.dPrjVal a c p cb ms d hRa hcE hci hcbE hms hi hdk
    · have hcbB := hbas_owner a c p.block cb hBa (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact (Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutDefn ms p.idx.toNat d hms hi hdk
    · obtain ⟨hTp, hSafeP⟩ := htop_owner a c p.block cb hTa hSafe hcE (Or.inl ⟨p, hci⟩) (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact (htop_unit p.block cb hTp hSafeP hcbE).mutDefn ms p.idx.toNat d hms hi hdk
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hci
        cases m with
        | defn d' =>
          have hp_blk : p.block = D := (congrArg Ixon.DefinitionProj.block (Ixon.ConstantInfo.dPrj.inj hci)).symm
          rw [← hp_blk] at hTD hSafeD
          exact (htop_unit p.block cb hTD hSafeD hcbE).mutDefn ms p.idx.toNat d hms hi hdk
        | indc _ => cases hci
        | recr _ => cases hci
      · rw [hc_eq] at hci; cases hci
  · -- `indTy`
    intro a c p cb ms ind ha hcE hci hcbE hms hi
    rcases hcases a c ha hcE with hRa | hBa | ⟨hTa, hSafe⟩ | ⟨D, cD, msD, hTD, hSafeD, hcD, hmsD, i, m, _, hproj⟩
    · exact hlv_R.indTy a c p cb ms ind hRa hcE hci hcbE hms hi
    · have hcbB := hbas_owner a c p.block cb hBa (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact ((Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutInd ms p.idx.toNat ind hms hi).1
    · obtain ⟨hTp, hSafeP⟩ := htop_owner a c p.block cb hTa hSafe hcE (Or.inr (Or.inl ⟨p, hci⟩))
        (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact ((htop_unit p.block cb hTp hSafeP hcbE).mutInd ms p.idx.toNat ind hms hi).1
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hci
        cases m with
        | indc _ =>
          have hp_blk : p.block = D := (congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj hci)).symm
          rw [← hp_blk] at hTD hSafeD
          exact ((htop_unit p.block cb hTD hSafeD hcbE).mutInd ms p.idx.toNat ind hms hi).1
        | defn _ => cases hci
        | recr _ => cases hci
      · rw [hc_eq] at hci; cases hci
  · -- `ctorTy`
    intro b cb ms i ind j ct hb hcbE hms hi hj
    rcases hcases b cb hb hcbE with hRb | hBb | ⟨hTb, hSafe⟩ | ⟨D, cD, msD, _, _, _, _, i', m, _, hproj⟩
    · exact hlv_R.ctorTy b cb ms i ind j ct hRb hcbE hms hi hj
    · have hct := ((Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis (t := t) (E₀ := E) hBb).mutInd
        ms i ind hms hi).2.1 j ct hj
      exact ⟨hct.1, hct.2.1⟩
    · have hct := ((htop_unit b cb hTb hSafe hcbE).mutInd ms i ind hms hi).2.1 j ct hj
      exact ⟨hct.1, hct.2.1⟩
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hms; cases m <;> cases hms
      · rw [hc_eq] at hms; cases hms
  · -- `recr`
    intro rb crb rs k r hrb hcrbE hrs hk
    rcases hcases rb crb hrb hcrbE with hRr | hBr | ⟨hTr, hSafe⟩ | ⟨D, cD, msD, _, _, _, _, i', m, _, hproj⟩
    · exact hlv_R.recr rb crb rs k r hRr hcrbE hrs hk
    · exact (Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hBr).mutRecr rs k r hrs hk
    · exact (htop_unit rb crb hTr hSafe hcrbE).mutRecr rs k r hrs hk
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hrs; cases m <;> cases hrs
      · rw [hc_eq] at hrs; cases hrs
  · -- `defnValLoaded`
    intro a c d w ha hcE hci hdk hw
    rcases hcases a c ha hcE with hRa | hBa | ⟨hTa, hSafe⟩ | ⟨D, cD, ms, _, _, _, _, i, m, _, hproj⟩
    · exact hlv_R.defnValLoaded a c d w hRa hcE hci hdk hw
    · exact (Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hBa).defnValLoaded d hci hdk w hw
    · exact (htop_unit a c hTa hSafe hcE).defnValLoaded d hci hdk w hw
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hci; cases m <;> cases hci
      · rw [hc_eq] at hci; cases hci
  · -- `dPrjValLoaded`
    intro a c p cb ms d w ha hcE hci hcbE hms hi hdk hw
    rcases hcases a c ha hcE with hRa | hBa | ⟨hTa, hSafe⟩ | ⟨D, cD, msD, hTD, hSafeD, hcD, hmsD, i, m, _, hproj⟩
    · exact hlv_R.dPrjValLoaded a c p cb ms d w hRa hcE hci hcbE hms hi hdk hw
    · have hcbB := hbas_owner a c p.block cb hBa (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact (Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hw
    · obtain ⟨hTp, hSafeP⟩ := htop_owner a c p.block cb hTa hSafe hcE (Or.inl ⟨p, hci⟩) (by simp [Ix.Cert.ownerOf, hci]) hcbE
      exact (htop_unit p.block cb hTp hSafeP hcbE).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hw
    · rcases hproj with ⟨_, hc_eq⟩ | ⟨_, _, _, _, _, hc_eq⟩
      · rw [hc_eq] at hci
        cases m with
        | defn d' =>
          have hp_blk : p.block = D := (congrArg Ixon.DefinitionProj.block (Ixon.ConstantInfo.dPrj.inj hci)).symm
          rw [← hp_blk] at hTD hSafeD
          exact (htop_unit p.block cb hTD hSafeD hcbE).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hw
        | indc _ => cases hci
        | recr _ => cases hci
      · rw [hc_eq] at hci; cases hci

/-- **Typing-side step for every top-walked checked modeled recursor block**: uses
`plainTypingUseStore R E₀ E Top` as the use-closed store and preserves `FoldExtraUse`. -/
theorem walkedUnitStep_modeledRecs :
    WalkedUnitStepLP.{u} FormerOpenTraceAt (fun _ _ E₀ rb crb =>
      ∃ rs : Array Ixon.MutConst, FamRecRecord E₀ rb crb rs ∧ 0 < rs.size) := by
  intro calls bAddr t seeds E₀ lim Top rank hW hG R envT E hctx hLP rb crb
    hT hc hlog hunit hkind ht hS hH hst hcanon hinert hcover hchk hns hkf
    env hext hnd hinv hXe href hfresh
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨rs, hfr, hrs_pos⟩ := hkind
  obtain ⟨Reg, hC⟩ := foldClause_iff.mpr ⟨hinv, hXe.1⟩
  have hmem : ∀ k < rs.size, Claim.MemberCheckedLimAt calls bAddr t rb rs k lim := by
    rcases hchk with ⟨rs', hrs', h⟩ | h
    · have e : rs = rs' := Ixon.ConstantInfo.muts.inj (hfr.muts.symm.trans hrs')
      rw [e]; exact h
    · exact (Claim.checked_not_block hS hc hfr.muts h).elim
  have hused₀ : Decl.UsedRefsStored t env crb :=
    usedRefsStored_of_cover (hcover env ⟨hext, href, hfresh⟩) hinert
  have hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts :=
    fun kind ci hci => hext ci (hctx.shape.pins kind ci hci)
  have hU_agree := plainTypingUseStore_agree (Top := Top) hctx
  have hU_le_E : ∀ y c', recordOf (plainTypingUseStore R E₀ E Top) y = some c' →
      recordOf E y = some c' := plainTypingUseStore_le_E
  have hU_cl : UsedClosed (plainTypingUseStore R E₀ E Top) := plainTypingUseStore_usedClosed hW hG hctx
  have hU_blob : ∀ y b, E₀.blobs.get? y = some b →
      (plainTypingUseStore R E₀ E Top).blobs.get? y = some b := hctx.runBlob
  obtain ⟨hU_lv, hU_par⟩ := plainTypingUseStore_levels_and_params hW hG hctx hLP
  have hU_lv_E : StoreLevelsOk t E (Held (plainTypingUseStore R E₀ E Top)) :=
    plainTypingUseStore_storeLevelsOk_at_E hW hG hctx hLP
  have hU_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' →
      recordOf (plainTypingUseStore R E₀ E Top) a = some c' :=
    plainTypingUseStore_of_basis hctx
  have hRcU : RecordsFor (plainTypingUseStore R E₀ E Top) E :=
    ⟨hctx.recordsFor.1, fun a c' ha => recordAt_of_recordOf hctx.recordsFor.1 (hU_le_E a c' ha),
     fun _ _ hb => hb, hctx.recordsFor.2.2.2⟩
  obtain ⟨P⟩ := modeledRecs_prepare ht htwf hC hctx.shape.prelude hRcU hpins hnd hS hH
    hst hfr hrs_pos hmem hused₀ hfresh hkf hU_agree hU_le_E hU_cl hU_blob hU_lv hU_lv_E
    hU_par hXe.2.1 hU_bas hXe.2.2
  have hE₀_E : ∀ y c', recordOf E₀ y = some c' → recordOf E y = some c' :=
    fun y c' hy => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 y).trans (hctx.runRecord y c' hy)
  have hC₂ := modeledRecs_step_core linkLaws_formerOpenTrace P ht htwf hctx.recordsFor.1
    hU_le_E hctx.runBlob (hE₀_E rb crb hc) hfr.muts hfr.recrs
    (fun i m hm => hE₀_E _ _ (hfr.members i m hm))
    hused₀ hC
  refine ⟨P.new, P.hnd, P.hfr, hC₂.prefixInv, ⟨hC₂.extra, fun x hx => ?_, fun ci hci => ?_⟩,
    P.hreads, P.hnames⟩
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hx
    rcases find?_append_cases P.new hci with hmem_ci | hold
    · rcases P.hnames ci hmem_ci with ⟨x', hx', hnm⟩ | ⟨k, s, haux⟩
      · have hxx : x = x' := Core.keyOf_inj htwf
          ((Ix.Kernel.Semantics.Env.find?_name hci).symm.trans hnm)
        rw [hxx]
        exact plainTypingUseStore_held_of_constAddr hG hctx hT hc hlog hx'
      · exact absurd ((Ix.Kernel.Semantics.Env.find?_name hci).symm.trans haux)
          (keyOf_nonAux t x k s)
    · exact hXe.2.1 x (by rw [hold]; rfl)
  · obtain ⟨hmem_ci, hkeep⟩ := List.mem_filter.mp hci
    rcases List.mem_append.mp hmem_ci with hnew | hold
    · rcases P.hnames ci hnew with ⟨x, hx, hname⟩ | haux
      · obtain ⟨ci', hci', ci₀, hname', hr₀, hst'⟩ := P.hreads x hx
        have hcc : ci' = ci := eq_of_name_eq P.hnd hci' hnew (hname'.trans hname.symm)
        subst hcc
        have hx_U : Held (plainTypingUseStore R E₀ E Top) x :=
          plainTypingUseStore_held_of_constAddr hG hctx hT hc hlog hx
        have hrE : Reads t E x ci₀ := IxVM.Consistency.ReadsIn.mono hE₀_E hctx.runBlob hr₀
        have hrU : Reads t (plainTypingUseStore R E₀ E Top) x ci₀ :=
          reads_of_closed_sub ht htwf plainTypingUseStore_le_E hU_cl (fun _ _ h => h) hx_U hrE
        refine Or.inr (Or.inr ⟨x, ?_, ci₀, hrU, hst'⟩)
        intro c' ax hc' hinfo
        exfalso
        rcases hG.constAddr_cases hT hc hx with ⟨h1, -⟩ | ⟨-, P₀, hP₀, hPp, -⟩
        · have hceq : c' = crb := Option.some.inj
            ((plainTypingUseStore_le_E _ _ hc').symm.trans (hE₀_E _ _ (h1 ▸ hc)))
          rw [hceq] at hinfo
          rcases hunit with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> (rw [hd] at hinfo; cases hinfo)
        · have hPeq : c' = P₀ := Option.some.inj
            ((plainTypingUseStore_le_E _ _ hc').symm.trans (hE₀_E _ _ hP₀))
          rw [hPeq] at hinfo
          rcases hPp with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> (rw [hp] at hinfo; cases hinfo)
      · exact Or.inl (projInfo_of_aux haux (by simpa using hkeep))
    · exact hXe.2.2 ci (List.mem_filter.mpr ⟨hold, hkeep⟩)

end IxVM.Refinement.Typing
