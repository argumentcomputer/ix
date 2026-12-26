import IxVM_A_Refinement.Assembly.ModeledBlockHelpers
import IxVM_A_Refinement.Assembly.PlainTypingUse
import IxVM_A_Refinement.Binding.ClosureUnitDispatch

/-! # Checked-route step for modeled inductive blocks (binding and typing)

Assembles `ModeledBlockPrepared` into IxCK's `UniformBlockChecked rulesJW`, steps the unified
ZFC model (`EnvModelNU.modeledBlock`) alongside the store/load/companion clause
(`FoldClauseWith.modeledBlockStep`), and exports both endpoints' modeled inductive block steps:

1. `Typing.ModeledBlockPrepared.uniformBlockChecked`: packages `ModeledBlockPrepared` into
   `UniformBlockChecked rulesJW env P.spec ⟨P.new ++ env.consts⟩`.
2. `Typing.modeledBlock_step_core`: preserves `FoldClauseWith` at the same registry `Reg` for
   any target store `E` holding `R_use`'s records/blobs and `E₀`'s blobs.
3. `Binding.modeledBlockOverStep_of_run`: discharges `ModeledBlockOverStep` for every binding
   group (`R_use := unionBasis R₁`).
4. `Typing.walkedUnitStep_modeledBlock`: discharges `WalkedUnitStepLP` for every top-walked
   modeled inductive block (`R_use := plainTypingUseStore R E₀ E Top`), preserving `FoldExtraUse`.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (Held)
open Ix.Kernel (ConstantInfo ConstantVal IndCaps Key Level LevelParam Env EnvExt)
open Ix.Kernel.Semantics (NativeFam)
open Ix.Kernel.Model (rulesJ)
open Ix.Kernel.Model.Uniform (EnvModelNU UniformBlockProof UniformBlockChecked rulesJW)

/-! ## Section 1: `UniformBlockChecked` assembly and core fold step -/

/-- Package `ModeledBlockPrepared` directly into `UniformBlockChecked rulesJW`. -/
theorem ModeledBlockPrepared.uniformBlockChecked
    {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env} {env : Env .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (P : ModeledBlockPrepared t E₀ R_use env B cb ms) :
    UniformBlockChecked (rulesJW (md := .anon)) env P.spec ⟨P.new ++ env.consts⟩ := by
  refine ⟨P.w, {
    k_pos := P.k_pos
    names_nodup := P.names_nodup
    names_fresh := P.names_fresh
    names_notReserved := P.names_notReserved
    names_noOldTables := P.names_noOldTables
    no_bool_true := P.no_bool_true
    no_bool_false := P.no_bool_false
    no_str_lit_members := P.no_str_lit_members
    member_lps := P.member_lps
    ctor_lps := P.ctor_lps
    isProp_ok := P.isProp_ok
    members_capsWF := P.members_capsWF
    members_caps_ok := P.members_caps_ok
    memberSynTys_len := P.memberSynTys_len
    memberIdxSorts_len := P.memberIdxSorts_len
    params_len := P.params_len
    params_open := P.params_open
    holes_len := P.holes_len
    holes_ok := P.holes_ok
    formers_ok := fun m hm => by
      obtain ⟨mem, synTy, isorts, bs, s, tq, h1, h2, h3, hrun, hsyn, hst, hs, hop, hfs, his⟩ :=
        P.formers_ok m hm
      exact ⟨mem, synTy, isorts, bs, s, tq, h1, h2, h3, hrun, Or.inl hsyn, hst, hs, hop, hfs, his⟩
    formers_agree := fun m hm0 hm => by
      obtain ⟨syn0, synM, tq0, tqM, h1, h2, h3, h4, h5, hsh⟩ := P.formers_agree_shared m hm0 hm
      exact ⟨syn0, synM, tq0, tqM, h1, h2, h3, h4, h5, Or.inr hsh⟩
    ctorFieldSorts_len := P.ctorFieldSorts_len
    ctors_ok := fun m hm => by
      obtain ⟨mem, synM, ss, h1, h2, h3, h4, hctors⟩ := P.ctors_ok_shared m hm
      refine ⟨mem, synM, ss, h1, h2, h3, h4, fun j hj => ?_⟩
      obtain ⟨c, sorts, cbs, cbody, cq, tq, xq, tyC, sC,
        d1, d2, hrun, d4, d5, d6, d7, hsh, d8, d9, d10, d11, d12, d13, hfs,
        hcrest, hcanon, hinf, hso, hpt, hmf, hle⟩ := hctors j hj
      exact ⟨c, sorts, cbs, cbody, cq, tq, xq, tyC, sC,
        d1, d2, hrun, d4, d5, d6, d7, Or.inr hsh, d8, d9, d10, d11, d12,
        fun e he => ⟨Or.inr (d13 e he).1, (d13 e he).2⟩,
        hfs, hcrest, hcanon, hinf, hso, hpt, hmf, Or.inr hle⟩
    recs_ok := Or.inl P.recs_nil
    tables_ok := P.tables_ok
    env_eq := P.env_eq.symm }⟩

private theorem constAddrOf_indBlock_cases {B : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} (hmuts : cb.info = .muts ms)
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    {x : _root_.Address} (hx : ConstAddrOf B cb x) :
    (∃ i ind, ms[i]? = some (.indc ind) ∧ x = Core.iprjAddr B i) ∨
    (∃ i ind j, ms[i]? = some (.indc ind) ∧ j < ind.ctors.size ∧ x = Core.cprjAddr B i j) := by
  rcases hx with ⟨-, hst⟩ | ⟨ms', i, m, hmuts', hget, hxm⟩
  · exact (standalone_not_block hst ⟨ms, hmuts⟩).elim
  · have he : ms' = ms := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hmuts)
    subst he
    obtain ⟨ind, rfl⟩ := hinds m (by simpa using Array.mem_of_getElem? hget)
    rcases hxm with rfl | ⟨ind', j, hind, hj, rfl⟩
    · exact Or.inl ⟨i, ind, hget, LoadedReads.memberAddr_indc B i ind⟩
    · cases hind
      exact Or.inr ⟨i, ind, j, hget, hj, LoadedReads.ctorAddr_eq_cprjAddr B i j⟩

/-- **Core fold-clause step for a prepared modeled inductive block**: preserves `FoldClauseWith`
at the same registry `Reg` against any target store `E` holding `R_use`'s records/blobs and `E₀`'s
blobs. -/
theorem modeledBlock_step_core {L : Env .anon → NativeFam .anon → Prop}
    (hL : LinkLaws L) {t : Ix.Kernel.RoleTable} {E₀ R_use E : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (P : ModeledBlockPrepared t E₀ R_use env B cb ms)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hdec : Ingress.EnvDecoded E)
    (hR_E : ∀ y c, recordOf R_use y = some c → recordOf E y = some c)
    (hR_E_blob : ∀ y b, R_use.blobs.get? y = some b → E.blobs.get? y = some b)
    (hE₀_E_blob : ∀ y b, E₀.blobs.get? y = some b → E.blobs.get? y = some b)
    (hrec : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hmems : ∀ i m, ms[i]? = some m →
      recordOf E (IxVM.V05.memberAddr B i m) = some (memberProjection B i m))
    (hctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
      recordOf E (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j))
    (hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none)
    (hused₀ : Decl.UsedRefsStored t env cb)
    (hC : FoldClauseWith.{u} L t E lim env Reg) :
    FoldClauseWith.{u} L t E lim ⟨P.new ++ env.consts⟩ Reg := by
  have hnotNat : ¬ NativeAt E B :=
    modeledAt_of_blockRoute_true (FamilyRecon.blockRoute_grow hR_E true P.hroute_R)
  have hsz : ∀ x, ConstAddrOf B cb x → x.hash.size = 32 := by
    intro x hx
    rcases constAddrOf_indBlock_cases hmuts hinds hx with ⟨i, _, _, rfl⟩ | ⟨i, _, j, _, _, rfl⟩
    · exact Core.projAddr_size _
    · exact Core.projAddr_size _
  have hmod : ∀ x, ConstAddrOf B cb x → ∀ (cm : Ixon.Constant) (ip : Ixon.InductiveProj),
      Ix.Cert.recordAt E x = some cm → cm.info = .iPrj ip → ¬ NativeAt E ip.block := by
    intro x hx cm ip hcm hinfo
    rcases constAddrOf_indBlock_cases hmuts hinds hx with ⟨i, ind, hget, rfl⟩ | ⟨i, ind, j, hget, hj, rfl⟩
    · have hmE := recordAt_of_recordOf hdec (hmems i (.indc ind) hget)
      rw [LoadedReads.memberAddr_indc] at hmE
      have hce : cm = memberProjection B i (.indc ind) := Option.some.inj (hcm.symm.trans hmE)
      rw [hce] at hinfo
      cases hinfo
      exact hnotNat
    · have hcE := recordAt_of_recordOf hdec (hctors i ind j hget hj)
      rw [LoadedReads.ctorAddr_eq_cprjAddr] at hcE
      have hce : cm = constructorProjection B i j := Option.some.inj (hcm.symm.trans hcE)
      rw [hce] at hinfo
      cases hinfo
  have hmodCtor : ∀ x, ConstAddrOf B cb x → ∀ (cm : Ixon.Constant) (cp : Ixon.ConstructorProj),
      Ix.Cert.recordAt E x = some cm → cm.info = .cPrj cp → ¬ NativeAt E cp.block := by
    intro x hx cm cp hcm hinfo
    rcases constAddrOf_indBlock_cases hmuts hinds hx with ⟨i, ind, hget, rfl⟩ | ⟨i, ind, j, hget, hj, rfl⟩
    · have hmE := recordAt_of_recordOf hdec (hmems i (.indc ind) hget)
      rw [LoadedReads.memberAddr_indc] at hmE
      have hce : cm = memberProjection B i (.indc ind) := Option.some.inj (hcm.symm.trans hmE)
      rw [hce] at hinfo
      cases hinfo
    · have hcE := recordAt_of_recordOf hdec (hctors i ind j hget hj)
      rw [LoadedReads.ctorAddr_eq_cprjAddr] at hcE
      have hce : cm = constructorProjection B i j := Option.some.inj (hcm.symm.trans hcE)
      rw [hce] at hinfo
      cases hinfo
      exact hnotNat
  have hind₂ : IndBlockFacts t E ⟨P.new ++ env.consts⟩ :=
    P.indBlockFacts htwf hdec hR_E hR_E_blob hC.indBlocks hrec hmuts
      (fun m hm => hinds m (by simpa using hm))
      (fun i _ ind hind => by simpa [LoadedReads.memberAddr_indc] using hmems i (.indc ind) hind)
  have hloads : NewLoads (appCtx ⟨E, env, t, lim⟩ P.new).stored P.new :=
    (P.loadCtx ht htwf hdec hR_E hE₀_E_blob hrec hmuts hinds hmems hctors
      hC.prefixInv.scopedCoreFacts hC.loads hC.unresolved hfresh_mems hused₀).newLoads
  exact FoldClauseWith.modeledBlockStep hL hC P.hext
    (fun V _ => EnvModelNU.modeledBlock V (hC.model V) P.uniformBlockChecked)
    P.hstore P.hstrong P.hlv P.hnewKind hsz hmod hmodCtor hind₂ hloads

end IxVM.Refinement.Typing

/-! ## Section 2: Binding-side modeled inductive block step -/

namespace IxVM.Refinement.Binding

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Typing
open IxVM.Refinement.Binding.FamilyFlat (Held)
open Ix.Kernel (ConstantInfo)
open Ix.Kernel.Semantics (NativeFam)

/-- **Binding-side step for every checked modeled inductive block**: uses `unionBasis R₁` as
the use-closed store and steps `FoldClauseWith` uniformly across all `RecordsFor R₁ E`. -/
theorem modeledBlockOverStep_of_run :
    ∀ calls, AtGroups (BindingRun calls) (ModeledBlockOverStep.{u} FormerOpenTraceAt calls) := by
  intro calls t ρ Rs hrun hall ht g hg6 hg R R' R₁ Ec env envT bAddr A c ms hC ht' hS hH hRc hst
    hcanon hext hndT hprov₁ hnA hc₁ hloaded hblobs hfbr hms_pos hmod hmem hcn hln hkeys hinert hcover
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
  have hR_B : Held (unionBasis R₁) A :=
    (held_unionBasis_iff hR_bas_agree A).mpr (Or.inl (Option.isSome_iff_exists.mpr ⟨c, hc₁⟩))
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
  obtain ⟨P⟩ := modeledBlock_prepare ht htwf hC_Ec hC.bnd.shape.prelude hRc hpins hnd hS hH hst
    hcanon hfbr hms_pos hmod hmem hused₀ hfresh hR_agree hR_le_Ec hR_cl hR_blob hR_lv hR_B
    hR_env hR_bas hprovU
  have hfresh_mems : ∀ i < ms.size, envT.find? (Core.keyOf t (Core.iprjAddr A i)) = none := by
    intro i hi
    obtain ⟨ind, hind⟩ := hfbr.indcs (ms[i]'hi) (by simp)
    have hget : ms[i]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem hi, hind]
    exact hfresh (Core.iprjAddr A i) (Or.inr ⟨ms, i, .indc ind, hfbr.muts, hget, Or.inl rfl⟩)
  refine ⟨P.new, Reg, P.hnd, P.hfr, ?_, P.hnotOp, P.hreads, P.hnames, P.hext⟩
  intro E hE lim hcl' hll'
  obtain ⟨hU_E, hU_E_blob⟩ := unionBasis_le_of_recordsFor hE
  have hR₁_E : ∀ y c', recordOf R₁ y = some c' → recordOf E y = some c' :=
    fun y c' hy => (recordOf_eq_recordAt_of_decoded hE.1 y).trans (hE.2.1 y c' hy)
  have hE₀_E_blob : ∀ y b, ρ.E₀.blobs.get? y = some b → E.blobs.get? y = some b :=
    fun y b hb => hE.2.2.1 y b (hblobs y b hb)
  have hrecE : recordOf E A = some c := hR₁_E A c hc₁
  have hmemsE : ∀ i m, ms[i]? = some m →
      recordOf E (IxVM.V05.memberAddr A i m) = some (memberProjection A i m) :=
    fun i m hm => hR₁_E _ _ (hC.closed.2 A c ms hc₁ hfbr.muts i m hm).1
  have hctorsE : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
      recordOf E (IxVM.V05.ctorAddr A i j) = some (constructorProjection A i j) :=
    fun i ind j hm hj => hR₁_E _ _ ((hC.closed.2 A c ms hc₁ hfbr.muts i (.indc ind) hm).2 ind rfl j hj)
  exact modeledBlock_step_core linkLaws_formerOpenTrace P ht htwf hE.1 hU_E hU_E_blob hE₀_E_blob
    hrecE hfbr.muts hfbr.indcs hmemsE hctorsE hfresh_mems hused₀ (hcl E hE lim hcl' hll')

end IxVM.Refinement.Binding

/-! ## Section 3: Typing-side modeled inductive block step -/

namespace IxVM.Refinement.Typing

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (Held)
open Ix.Kernel (ConstantInfo)
open Ix.Kernel.Semantics (NativeFam)

/-- **Typing-side step for every top-walked checked modeled inductive block**: uses
`plainTypingUseStore R E₀ E Top` as the use-closed store and preserves `FoldExtraUse`. -/
theorem walkedUnitStep_modeledBlock :
    WalkedUnitStepLP.{u} FormerOpenTraceAt (fun calls _ E₀ B cb =>
      ∃ ms : Array Ixon.MutConst, FamBlockRecord E₀ B cb ms ∧ 0 < ms.size ∧ ModeledRouteAt calls B) := by
  intro calls bAddr t seeds E₀ lim Top rank hW hG R envT E hctx hLP B cb
    hT hc hlog hunit hkind ht hS hH hst hcanon hinert hcover hchk hns hkf
    env hext hnd hinv hXe href hfresh
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨ms, hfbr, hms_pos, hmod⟩ := hkind
  obtain ⟨Reg, hC⟩ := foldClause_iff.mpr ⟨hinv, hXe.1⟩
  have hmem : ∀ k < ms.size, Claim.MemberCheckedLimAt calls bAddr t B ms k lim := by
    rcases hchk with ⟨ms', hms', h⟩ | h
    · have e : ms = ms' := Ixon.ConstantInfo.muts.inj (hfbr.muts.symm.trans hms')
      rw [e]; exact h
    · exact (Claim.checked_not_block hS hc hfbr.muts h).elim
  have hused₀ : Decl.UsedRefsStored t env cb :=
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
  have hU_lv : FamilyRecon.StoreLevelsOk t E₀ (Held (plainTypingUseStore R E₀ E Top)) :=
    (plainTypingUseStore_levels_and_params hW hG hctx hLP).1
  have hU_B : Held (plainTypingUseStore R E₀ E Top) B :=
    plainTypingUseStore_held_of_block_top hctx hT hc hfbr.muts hlog
  have hU_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' →
      recordOf (plainTypingUseStore R E₀ E Top) a = some c' :=
    plainTypingUseStore_of_basis hctx
  obtain ⟨P⟩ := modeledBlock_prepare ht htwf hC hctx.shape.prelude hctx.recordsFor hpins hnd hS hH
    hst hcanon hfbr hms_pos hmod hmem hused₀ hfresh hU_agree hU_le_E hU_cl hU_blob hU_lv hU_B
    hXe.2.1 hU_bas hXe.2.2
  have hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none := by
    intro i hi
    obtain ⟨ind, hind⟩ := hfbr.indcs (ms[i]'hi) (by simp)
    have hget : ms[i]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem hi, hind]
    exact hfresh (Core.iprjAddr B i) (Or.inr ⟨ms, i, .indc ind, hfbr.muts, hget, Or.inl rfl⟩)
  have hE₀_E : ∀ y c', recordOf E₀ y = some c' → recordOf E y = some c' :=
    fun y c' hy => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 y).trans (hctx.runRecord y c' hy)
  have hC₂ := modeledBlock_step_core linkLaws_formerOpenTrace P ht htwf hctx.recordsFor.1
    hU_le_E (fun _ _ h => h) hctx.runBlob (hE₀_E B cb hc) hfbr.muts hfbr.indcs
    (fun i m hm => hE₀_E _ _ (hfbr.members i m hm))
    (fun i ind j hm hj => hE₀_E _ _ (hfbr.ctors i ind j hm hj))
    hfresh_mems hused₀ hC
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
        · have hceq : c' = cb := Option.some.inj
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
