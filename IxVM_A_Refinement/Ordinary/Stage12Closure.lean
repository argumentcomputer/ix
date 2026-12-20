import IxVM_A_Refinement.Ordinary.ScopedLiftInstances
import IxVM_A_Refinement.Ordinary.ConstructorTraversal
import IxVM_A_Refinement.Ordinary.WireBlock
import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxVM_A_Refinement.Assembly.TypingBasisProj
import IxVM_A_Refinement.Assembly.BlockRoute
import IxVM_A_Refinement.Assembly.BlockRouteFunctional
import IxVM_A_Refinement.FamilyAlias.StructRecScan
import IxVM_A_Refinement.FamilyGraph.ProducersCallTree

/-! # Stage 1 & Stage 2 `NewLoads` residual closure (`Stage12Closure`)

Discharges the Stage 1 and Stage 2 `NewLoads` residual obligations for `OrdinaryStageHooks`:
1. **`hheld` & `hheldC`**: directly from `Typing.hashedBlockProjectionsHeld_of_decoded` applied to
   `LoadedReads.RunStore.decoded`.
2. **`hmodeled`**: directly from `Typing.ModeledAt` / `Route.blockRoute = some true` /
   `Typing.modeledAt_of_obs` on any observed non-zero `KernelModeled::block_is_modeled` call
   (including via `FamilyGraph.FamCallsModeled`).
3. **`noBlockProjScopedCtx`** (`hnoProjAllowed` / `hnoProjCtor`): scoped context narrowing
   `cS.allowed` to forbid `KernelModeled::proj_allowed_at` and `KernelModeled::proj_ctor` on the
   block `b₀` being checked, preserving `CoreGood`, `ScopedLoadFacts`, and `ScopedCoreFacts`,
   together with a `TableKeyed` `ScopedLoadFacts` lift that preserves `cS.allowed`.
4. **Vacuity of narrowed `hnonRec`, `hunitLike`, and `hetaIota`** on modeled blocks: on a single-
   inductive, 0-index, 1-constructor block checked by `KernelModeled::check_family`, both a 0-field
   constructor (`hnonRec` narrowed, `hunitLike`) and a non-recursive `struct_is_rec ≠ 1` scan
   (`hetaIota`) contradict `Route.blockRoute E₀ A = some true` via `FamilyAlias.UnitFree` and
   `FamilyAlias.StructRecScan`. -/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  CoreGood Good FewInductives ZeroFieldCtorLoad NonrecursiveLoad CIPtrRep ProjPermitted
  EtaUseFacts ProjTableFires HashedBlockAt unresolvedKey kciEnum iprjAddr cprjAddr piSortAt posOf)
open IxVM.Refinement.Typing
open IxVM.Refinement.Typing.FamilyAlias
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 120000

/-! ## Section 1: `hheld` and `hheldC` from `LoadedReads.RunStore` -/

/-- Projection-record integrity for `.iPrj` records of any hashed block, from `RunStore`. -/
theorem hheld_of_runStore {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) :
    ∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩ :=
  fun b hbh => (Typing.hashedBlockProjectionsHeld_of_decoded hS.decoded b hbh).1

/-- Projection-record integrity for `.cPrj` records of any hashed block, from `RunStore`. -/
theorem hheldC_of_runStore {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) :
    ∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i j : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.cprjAddr b i j) = some cm →
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, b⟩ :=
  fun b hbh => (Typing.hashedBlockProjectionsHeld_of_decoded hS.decoded b hbh).2

/-! ## Section 2: `hmodeled` and `Route.blockRoute E₀ A = some true` -/

/-- `LoadedReads.HashedRecordsStored` yields `Ingress.CanonicalHashCoverage`. -/
theorem canonicalHashCoverage_of_hashedRecordsStored {calls : List (Call F)} {E₀ : Ixon.Env}
    (hcov : LoadedReads.HashedRecordsStored calls E₀) :
    Ingress.CanonicalHashCoverage E₀ calls := by
  intro bytes value hh hsz hex
  obtain ⟨lc, hget, hraw, hcached⟩ :=
    hcov bytes value hh hsz (Ingress.deConstant_of_deConstantExact hex) hex
  exact ⟨⟨lc, value, hget, hcached, by rw [hraw]; exact hex⟩, rfl⟩

/-- An observed non-zero `KernelModeled::block_is_modeled` call in a collision-free, bounded,
covered run pins `Route.blockRoute E₀ A = some true`. -/
theorem blockRoute_true_of_modeledObs {calls : List (Call F)} {E₀ : Ixon.Env} {A : _root_.Address}
    {bp r : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (ev : ObsFn W "KernelModeled::block_is_modeled" [bp] h r h' cs)
    (hr : r ≠ .field 0)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb : Bytes.RepAddressRef addrTy h b bp)
    (hbA : ixAddr b = A) :
    Route.blockRoute E₀ A = some true := by
  have hnc : ¬ View.HashedCollision { env := E₀ } [] cs :=
    fun hc => hnoCol (Core.collision_mono hsub hc)
  have hbd : Bounded cs := Core.bounded_sub hsub hbound
  have hag := Route.block_is_modeled_agrees (E := E₀) hnc hbd hb ev
  have hcanon := Typing.canonicalHashCoverage_sub hsub
    (canonicalHashCoverage_of_hashedRecordsStored hcov)
  obtain ⟨v, hv⟩ := hag.known hcanon
  have hrv := hag.value v hv
  cases v with
  | true => rwa [hbA] at hv
  | false => exact (hr (hrv.trans Route.bit_false)).elim

/-- `hmodeled` directly from `Typing.ModeledAt E₀ (ixAddr b₀)`. -/
theorem hmodeled_of_modeledAt {E₀ : Ixon.Env} {b₀ : Bytes.Address}
    (hmod : Typing.ModeledAt E₀ (ixAddr b₀)) :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False :=
  fun bp h h' cs b ev hnc hbd hb hbEq =>
    hmod ⟨bp, h, h', cs, b, ev, hnc, hbd, hb, hbEq⟩

/-- `hmodeled` directly from `Route.blockRoute E₀ (ixAddr b₀) = some true`. -/
theorem hmodeled_of_blockRoute_true {E₀ : Ixon.Env} {b₀ : Bytes.Address}
    (hroute : Route.blockRoute E₀ (ixAddr b₀) = some true) :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False := by
  intro bp h h' cs b ev hnc hbd hb hbEq
  have hag := Route.block_is_modeled_agrees (E := E₀) hnc hbd hb ev
  have hval := hag.value true (by rw [hbEq]; exact hroute)
  rw [Route.bit_true] at hval
  exact absurd (Aiur.Value.field.inj hval) (by decide)

/-- `Typing.ModeledAt E₀ A` from any observed non-zero `KernelModeled::block_is_modeled` call in
`calls`. -/
theorem modeledAt_of_modeledObs {calls : List (Call F)} {E₀ : Ixon.Env} {t : RoleTable}
    {A : _root_.Address} {bp r : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (ev : ObsFn W "KernelModeled::block_is_modeled" [bp] h r h' cs)
    (hr : r ≠ .field 0)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb : Bytes.RepAddressRef addrTy h b bp)
    (hbA : ixAddr b = A) :
    Typing.ModeledAt E₀ A := by
  rw [← hbA]
  exact Typing.modeledAt_of_obs (c := ⟨E₀, Env.empty, t, none⟩)
    (Typing.blockRouteFunctional E₀) ⟨hnoCol, hbound⟩
    (canonicalHashCoverage_of_hashedRecordsStored hcov) ev hsub hb hr

/-- `hmodeled` from any observed non-zero `KernelModeled::block_is_modeled` call in `calls`. -/
theorem hmodeled_of_modeledObs {calls : List (Call F)} {E₀ : Ixon.Env} {t : RoleTable}
    {b₀ : Bytes.Address} {bp r : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (ev : ObsFn W "KernelModeled::block_is_modeled" [bp] h r h' cs)
    (hr : r ≠ .field 0)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb : Bytes.RepAddressRef addrTy h b bp)
    (hbEq : ixAddr b = ixAddr b₀) :
    ∀ (bp' : SV) (h₁ h₁' : Heap F) (cs' : List (Call F)) (b' : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp'] h₁ (.field 0) h₁' cs' →
      ¬ View.HashedCollision { env := E₀ } [] cs' → Bounded cs' →
      Bytes.RepAddressRef addrTy h₁ b' bp' → ixAddr b' = ixAddr b₀ → False :=
  hmodeled_of_modeledAt
    (modeledAt_of_modeledObs (t := t) hnoCol hbound hcov ev hr hsub hb hbEq)

/-- Extract a non-zero `KernelModeled::block_is_modeled` observation at `A` from a recorded
`KernelModeled::check_modeled_block` call, call observability `hobs`, and
`FamCallsModeled calls` (discharged at top level by `FamCallsModeled.of_verifyClaim`). -/
theorem modeledObs_of_famCallsModeled_gate
    {calls : List (Call F)} {A : _root_.Address}
    {rcBlk ptrBlk : SV} {hBlkStart : Heap F} {b₀ : ByteAddr}
    (hcallMem : (⟨"KernelModeled::check_modeled_block", [rcBlk, ptrBlk], hBlkStart⟩ : Call F) ∈ calls)
    (hownerRef : Bytes.RepAddressRef addrTy hBlkStart b₀ ptrBlk)
    (hownerEq : ixAddr b₀ = A)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls) :
    ∃ (bp r_mod : SV) (m_mod m_mod' : Heap F) (cs_mod : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] m_mod r_mod m_mod' cs_mod ∧
      r_mod ≠ .field 0 ∧
      Bytes.RepAddressRef addrTy m_mod b bp ∧
      ixAddr b = A ∧
      ∀ cl ∈ cs_mod, cl ∈ calls := by
  obtain ⟨rBlk, hBlkEnd, csBlk, hsubBlk, evBlk⟩ :=
    hobs "KernelModeled::check_modeled_block" [rcBlk, ptrBlk] hBlkStart hcallMem
  match Obs.«KernelModeled::check_modeled_block».obs evBlk with
  | .run (v_duavfotk := loc) (m_dndliurh := hLoc) (ev_wnggyske := evLoc) (hc80 := hcBlk) .. =>
    have hcfMem : (⟨"KernelModeled::check_family", [rcBlk, ptrBlk, loc], hLoc⟩ : Call F) ∈ calls :=
      hsubBlk _ (by rw [hcBlk]; simp)
    have hownerMid : Bytes.RepAddressRef addrTy hLoc b₀ ptrBlk :=
      Bytes.repAddressRef_heapMono₂ addrTy evLoc.heap_extends hownerRef
    obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
      hfamMod _ _ _ _ b₀ hcfMem hownerMid
    exact ⟨ptrBlk, r_mod, m_mod, m_mod', cs_mod, b₀,
      ev_mod, hne_mod, hb_mod, hownerEq, hsub_mod⟩

/-- `Route.blockRoute E₀ A = some true` directly from a recorded `check_modeled_block` call
and `FamCallsModeled`. -/
theorem blockRoute_true_of_famCallsModeled_gate
    {calls : List (Call F)} {E₀ : Ixon.Env} {A : _root_.Address}
    {rcBlk ptrBlk : SV} {hBlkStart : Heap F} {b₀ : ByteAddr}
    (hcallMem : (⟨"KernelModeled::check_modeled_block", [rcBlk, ptrBlk], hBlkStart⟩ : Call F) ∈ calls)
    (hownerRef : Bytes.RepAddressRef addrTy hBlkStart b₀ ptrBlk)
    (hownerEq : ixAddr b₀ = A)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls) :
    Route.blockRoute E₀ A = some true := by
  obtain ⟨bp, r_mod, m_mod, m_mod', cs_mod, b, ev_mod, hne_mod, hb_mod, hbA, hsub_mod⟩ :=
    modeledObs_of_famCallsModeled_gate hcallMem hownerRef hownerEq hobs hfamMod
  exact blockRoute_true_of_modeledObs hnoCol hbound hcov ev_mod hne_mod hsub_mod hb_mod hbA

/-- `hmodeled` directly from a recorded `check_modeled_block` call and `FamCallsModeled`. -/
theorem hmodeled_of_famCallsModeled_gate
    {calls : List (Call F)} {E₀ : Ixon.Env} {A : _root_.Address}
    {rcBlk ptrBlk : SV} {hBlkStart : Heap F} {b₀ bTarget : ByteAddr}
    (hcallMem : (⟨"KernelModeled::check_modeled_block", [rcBlk, ptrBlk], hBlkStart⟩ : Call F) ∈ calls)
    (hownerRef : Bytes.RepAddressRef addrTy hBlkStart b₀ ptrBlk)
    (hownerEq : ixAddr b₀ = A)
    (hbTarget : ixAddr bTarget = A)
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls) :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr bTarget → False :=
  hmodeled_of_blockRoute_true
    (hbTarget.symm ▸ blockRoute_true_of_famCallsModeled_gate hcallMem hownerRef hownerEq hnoCol
      hbound hcov hobs hfamMod)

/-! ## Section 3: `noBlockProjScopedCtx` (`O1` — forbidding projections on `b₀`) -/

/-- A call `cl` does not project the block `b₀` (neither `KernelModeled::proj_allowed_at` nor
`KernelModeled::proj_ctor` targeting `b₀`). -/
def noBlockProjCall (b₀ : Bytes.Address) (cl : Call F) : Prop :=
  (cl.name = "KernelModeled::proj_allowed_at" →
    ∀ (bp : SV) (i : F), cl.args = [bp, .field i] →
      ∀ b : Bytes.Address, Bytes.RepAddressRef addrTy cl.heap b bp →
        ixAddr b = ixAddr b₀ → False) ∧
  (cl.name = "KernelModeled::proj_ctor" →
    ∀ (bp : SV) (i : F), cl.args = [bp, .field i] →
      ∀ b : Bytes.Address, Bytes.RepAddressRef addrTy cl.heap b bp →
        ixAddr b = ixAddr b₀ → False)

/-- Scoped context extending `cS.allowed` to forbid `KernelModeled::proj_allowed_at` and
`KernelModeled::proj_ctor` calls targeting `b₀`, while preserving `cS.toCtx` and `cS.key`. -/
def noBlockProjScopedCtx (cS : Core.ScopedCtx) (b₀ : Bytes.Address) : Core.ScopedCtx where
  toCtx := cS.toCtx
  allowed := fun cl => cS.allowed cl ∧ noBlockProjCall b₀ cl
  key := cS.key
  key_spec := cS.key_spec

instance noBlockProjScopedCtx_tableKeyed (cS : Core.ScopedCtx) [h : cS.TableKeyed]
    (b₀ : Bytes.Address) : (noBlockProjScopedCtx cS b₀).TableKeyed :=
  ⟨h.key_eq⟩

theorem coreGood_noBlockProjScopedCtx {cS : Core.ScopedCtx} {b₀ : Bytes.Address}
    {cs : List (Call F)} (hgood : Core.CoreGood cS cs)
    (hnoProj : ∀ cl ∈ cs, noBlockProjCall b₀ cl) :
    Core.CoreGood (noBlockProjScopedCtx cS b₀) cs :=
  ⟨hgood.noCollision, hgood.bounded, fun cl hcl => ⟨hgood.allAllowed cl hcl, hnoProj cl hcl⟩⟩

/-- Narrowing `allowed` preserves `Core.ScopedLoadFacts` contravariantly. -/
theorem scopedLoadFacts_mono_allowed {cS : Core.ScopedCtx} {allowed' : Call F → Prop}
    (himp : ∀ cl, allowed' cl → cS.allowed cl)
    (hlf : Core.ScopedLoadFacts cS) :
    Core.ScopedLoadFacts { cS with allowed := allowed' } := by
  have goodUp : ∀ {cs : List (Call F)},
      Core.CoreGood { cS with allowed := allowed' } cs → Core.CoreGood cS cs :=
    fun g => ⟨g.noCollision, g.bounded, fun cl hcl => himp cl (g.allAllowed cl hcl)⟩
  refine {
    getCI := fun addr ptr h h' cs a ev hal hres g ha =>
      hlf.getCI addr ptr h h' cs a ev (himp _ hal) hres (goodUp g) ha
    getCprj := fun bp ptr i j h h' cs b ev hal hfam g hb =>
      hlf.getCprj bp ptr i j h h' cs b ev (himp _ hal) hfam (goodUp g) hb
    getIprj := fun bp ptr i h h' cs b ev hal hfam g hb =>
      hlf.getIprj bp ptr i h h' cs b ev (himp _ hal) hfam (goodUp g) hb
    indRecord := hlf.indRecord
    inductRecord := fun addr ptr h h' cs a nl ty np ni nc u blk idx ev hal hres g ha hld =>
      hlf.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev (himp _ hal) hres g ha hld
    projTables := fun bp ip ptr h h' cs b i ev hal g hb hip hfam hperm =>
      hlf.projTables bp ip ptr h h' cs b i ev (himp _ hal) g hb hip hfam hperm
    projTablesAt := fun bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM halM gM hb hperm
        evG gG hs hld hblk j cvC nP nF hf hnF =>
      hlf.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM (himp _ halM) gM hb hperm
        evG gG hs hld hblk j cvC nP nF hf hnF
    unitLike := hlf.unitLike
    unitLikeRaw := fun ap ptr h h' cs a nl ty u blk p i b cvT caps ev hal hres g ha hld hb hfT hfew
        hz hnrec =>
      hlf.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev (himp _ hal) hres g ha hld hb
        hfT hfew
        ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, himp _ hz.allowed,
          hz.good, hz.blockRep, hz.zeroFields⟩
        ⟨hnrec.ap, hnrec.before, hnrec.after, hnrec.calls, hnrec.observed, himp _ hnrec.allowed,
          hnrec.good, hnrec.parentRep⟩
    eta := hlf.eta
    etaIota := hlf.etaIota
    recordShape := hlf.recordShape
    inductBlock := fun addr ptr h h' cs a b nl ty np ni nc u blk i ev hal hres g ha hld hblk =>
      hlf.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev (himp _ hal) hres g ha hld hblk
    projCtorTele := hlf.projCtorTele
    canonical := hlf.canonical
    storedRes := hlf.storedRes
    findRes := hlf.findRes
    ctorIndRes := hlf.ctorIndRes
    ctorIndPerm := hlf.ctorIndPerm
    roleRes := hlf.roleRes
    projFire := hlf.projFire }

theorem scopedLoadFacts_noBlockProjScopedCtx {cS : Core.ScopedCtx} {b₀ : Bytes.Address}
    (hlf : Core.ScopedLoadFacts cS) :
    Core.ScopedLoadFacts (noBlockProjScopedCtx cS b₀) :=
  scopedLoadFacts_mono_allowed (fun _ h => h.1) hlf

theorem scopedCoreFacts_noBlockProjScopedCtx {cS : Core.ScopedCtx} {b₀ : Bytes.Address}
    (hcore : Core.ScopedCoreFacts cS) :
    Core.ScopedCoreFacts (noBlockProjScopedCtx cS b₀) :=
  ⟨hcore.env, scopedLoadFacts_noBlockProjScopedCtx hcore.loads⟩

/-- `hnoProjAllowed` holds unconditionally for `noBlockProjScopedCtx` (and any environment lift). -/
theorem hnoProjAllowed_noBlockProjScopedCtx {cS : Core.ScopedCtx} {b₀ : Bytes.Address}
    {env' : Env .anon} {bp : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address} {i : F}
    (_ev : ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs)
    (hall : (liftScopedCtx (noBlockProjScopedCtx cS b₀) env').allowedTop
      "KernelModeled::proj_allowed_at" [bp, .field i] h)
    (hb : Bytes.RepAddressRef addrTy h b bp) (hbEq : ixAddr b = ixAddr b₀) :
    False :=
  hall.2.1 rfl bp i rfl b hb hbEq

/-- `proj_ctor` on `b₀` is forbidden for `noBlockProjScopedCtx` (and any environment lift). -/
theorem hnoProjCtor_noBlockProjScopedCtx {cS : Core.ScopedCtx} {b₀ : Bytes.Address}
    {env' : Env .anon} {bp ip ptr : SV} {h h' : Heap F} {cs : List (Call F)}
    {b : Bytes.Address} {i : F}
    (_ev : ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs)
    (hall : (liftScopedCtx (noBlockProjScopedCtx cS b₀) env').allowedTop
      "KernelModeled::proj_ctor" [bp, ip] h)
    (hb : Bytes.RepAddressRef addrTy h b bp) (hip : ip = .field i)
    (hbEq : ixAddr b = ixAddr b₀) :
    False :=
  hall.2.2 rfl bp i (by rw [hip]) b hb hbEq

/-! ## Section 4: Vacuity of narrowed `hnonRec`, `hunitLike`, and `hetaIota` on modeled blocks -/

private theorem not_hashConflict_of_runStore' {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) : ¬ HashConflict calls := by
  rintro ⟨_, _, hx, hy, hne, heq⟩
  exact hne (hS.hashed_inj hx hy heq)

private theorem traversal_cons_with_sub {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {k c : Nat} {h : Heap F}
    (step : Traversal calls ind xrc xni xblk k c h)
    (left : c < ind.ctors.size) (small : ind.ctors.size < 72057594037927936) :
    ∃ ptr ty blk i nf m cs before after output checks,
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (c : F)] h ptr m cs ∧
      loadValue m ptr = .ok (.construct Core.kciEnum "Ctor"
        [.field (ind.lvls.toNat : F), ty, blk, i, .field (c : F), .field (ind.params.toNat : F),
          nf, .field 0]) ∧
      Heap.Extends m before ∧
      (∀ cl ∈ checks, cl ∈ calls) ∧
      ObsFn W "KernelCheck::check_ctor_return_type"
        [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
          xblk, .field (k : F)] before output after checks := by
  obtain ⟨r, h', cs, sub, matched⟩ := step
  match Obs.«KernelCheck::check_modeled_ctors».obs matched with
  | .n0 (op17 := op) .. =>
    have := binop_sub_eq_zero_nat (by omega) (by omega) op
    omega
  | .other (m319 := m3) (m387 := m3a) (ev49 := load) (ld43 := ld) (ev154 := address)
      (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
      (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := result)
      (hc671 := hc) .. =>
    rw [ci, nl, np, safe] at ld
    rw [np] at result
    have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
    exact ⟨_, _, _, _, _, _, _, _, _, _, _,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
      address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
        sort.heap_extends.trans safety.heap_extends,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), result⟩

/-- For a single-inductive block checked by `KernelModeled::check_family`, member 0's sole
constructor has the `ScanTree` return shape required by `FamilyAlias.UnitFree` and
`FamilyAlias.StructRecScan`: after `nP + nF` leading `∀` binders it is a constant applied to
`nP + nI` arguments whose first `nP` are variables. -/
theorem oneMember_ctor_return_tree_of_checkFamily
    {calls : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    {rcBlk ptrBlk locator rFam : SV} {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {bFam : ByteAddr}
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrBlk)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hmuts : c.info = .muts #[.indc ind])
    (hsz : ind.ctors.size = 1) :
    ∃ (ct : Ixon.Constructor) (T Bd : Route.ScanTree),
      ind.ctors[0]? = some ct ∧ ct.params.toNat = ind.params.toNat ∧
      Route.ExprTree c.refs.toList
        (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
        c.sharing.toList 4294967295 ct.typ T ∧
      T.peel (ct.params.toNat + ct.fields.toNat) = some Bd ∧
      (∃ a, Bd.head = .const a) ∧
      Bd.args.length = ct.params.toNat + ind.indices.toNat ∧
      ∀ k < ct.params.toNat, Bd.args[k]? = some .atom := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore' hS
  have horigRows := originalRows hbound hsubFam hownerMid hobsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr bFam) = some c := by rw [hownerEq]; exact hrecA
  have hcAEq : cA = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = #[.indc ind] := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  have hms0 : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst)[0]? = some (.indc ind) := rfl
  obtain ⟨_, rfl, rfl, hnl, hp56, hi56, hc56, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := everyA 0 ind hms0
  have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) ptrBlk 0 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  obtain ⟨ptr, ty, blk, idxV, nf, m, csL, before, after, output, csRet,
    hsubL, evL, hldL, hextRet, hsubRet, evRet⟩ :=
    traversal_cons_with_sub htr (by omega) hc56
  have hbdL : Bounded csL := Core.bounded_sub hsubL hbound
  have hbdRet : Bounded csRet := Core.bounded_sub hsubRet hbound
  obtain ⟨-, -, -, blkBytes, cb₂, ms₂, ind₂, ct, blobs, v₂, hhB, haB, hexB, -, hcb₂, hms₂, hct₂,
    -, hldv₂, hraw₂⟩ := Ingress.get_ci_cprj_spec hbdL base evL
  have hcb₂Eq : cb₂ = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono hsubL hhB) haB hexB
  subst cb₂
  have hms₂Eq : ms₂ = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb₂.symm.trans hmuts)
  subst ms₂
  have hv0 : ZMod.val ((0 : Nat) : F) = 0 := by simp
  rw [hv0] at hms₂ hct₂
  have hind₂Eq : ind₂ = ind := by
    have e : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst).toList[0]? = some (.indc ind) := rfl
    exact Ixon.MutConst.indc.inj (Option.some.inj (hms₂.symm.trans e))
  subst ind₂
  have hct0 : ind.ctors[0]? = some ct := by rwa [← Array.getElem?_toList]
  have hvv₂ := Except.ok.inj (hldv₂.symm.trans hldL)
  obtain ⟨hclv, hccidx, hcpar, hcf, -, tyPtrC, blkPtrC, bC, -, -, hvC, rtyC⟩ := hraw₂
  rw [hvC] at hvv₂
  injection hvv₂ with _ _ hargs
  injection hargs with _ hargs
  injection hargs with htyEq hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with hnpEq hargs
  injection hargs with hnfEq _
  have hparN : ct.params.toNat = ind.params.toNat :=
    Decl.nat_eq_of_field_eq_bounded (by omega) (by omega) hnpEq
  obtain ⟨T, hET, hTA⟩ := Route.treeAt_of_rawConv rtyC
  rw [hownerEq] at hET
  have hTR : Route.TreeAt before tyPtrC T := hTA.mono hextRet
  rw [← htyEq, ← hnfEq] at evRet
  have evRet' : ObsFn W "KernelCheck::check_ctor_return_type"
      [tyPtrC, .field (ind.params.toNat : F), .field (ind.indices.toNat : F),
        .field (ct.fields.toNat : F), .field (ind.lvls.toNat : F), ptrBlk,
        .field ((0 : Nat) : F)] before output after csRet := evRet
  obtain ⟨Bd, hpeel, hhd, hlen, hat⟩ :=
    FamilyAlias.ctor_return_tree hbdRet (by omega) (by omega) hTR evRet'
  refine ⟨ct, T, Bd, hct0, hparN, hET, ?_, hhd, ?_, ?_⟩
  · rw [hparN]; exact hpeel
  · rw [hparN]; exact hlen
  · rw [hparN]; exact hat

/-- A single-inductive, 0-index, 1-constructor, 0-field block whose constructor has the
return-type tree shape has `Route.blockRoute E₀ A = some false`, contradicting
`Route.blockRoute E₀ A = some true`. -/
theorem zeroField_oneMember_false
    {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    (hrecA : recordOf E₀ A = some c)
    (hmuts : c.info = .muts #[.indc ind])
    (hroute : Route.blockRoute E₀ A = some true)
    (hidx : ind.indices.toNat = 0)
    (hsz : ind.ctors.size = 1)
    (hshape : ∃ (ct : Ixon.Constructor) (T Bd : Route.ScanTree),
      ind.ctors[0]? = some ct ∧ ct.params.toNat = ind.params.toNat ∧
      Route.ExprTree c.refs.toList
        (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
        c.sharing.toList 4294967295 ct.typ T ∧
      T.peel (ct.params.toNat + ct.fields.toNat) = some Bd ∧
      (∃ a, Bd.head = .const a) ∧
      Bd.args.length = ct.params.toNat + ind.indices.toNat ∧
      ∀ k < ct.params.toNat, Bd.args[k]? = some .atom)
    (hzeroF : ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat = 0) :
    False := by
  obtain ⟨ct, T, Bd, hct0, _, hET, hpeel, hhd, hlen, hat⟩ := hshape
  have hf0 : ct.fields.toNat = 0 := hzeroF ct hct0
  rw [hf0, Nat.add_zero] at hpeel
  rw [hidx, Nat.add_zero] at hlen
  have hargs : ∀ X ∈ Bd.args, X = .atom := by
    intro X hX
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hX
    have hklt : k < Bd.args.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [hat k (by omega)] at hk
    exact (Option.some.inj hk).symm
  have hctl : ind.ctors.toList = [ct] := by
    obtain ⟨x, hx⟩ := Claim.array_of_size_one ind.ctors hsz
    rw [hx] at hct0
    have e : x = ct := by simpa using hct0
    simp [hx, e]
  have hans : Route.ctorAnswer (Route.isIndAt E₀)
      (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
      c.refs.toList c.sharing.toList ct = some false :=
    FamilyAlias.ctorAnswer_spine_atoms hET hpeel hhd hargs
  have hbr := FamilyAlias.blockRoute_one hrecA hmuts hctl
  rw [hans] at hbr
  have hbrF : Route.blockRoute E₀ A = some false := hbr
  rw [hroute] at hbrF
  cases hbrF

/-- Standalone `struct_block_member_addrs` specification on a `Muts` record in `E₀`, requiring only
`¬ HashedCollision` (no `ScopedCoreFacts`). -/
private theorem struct_block_member_addrs_muts_of_good
    {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {sp x_block r : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (hnc : ¬ View.HashedCollision { env := E₀ } [] cs)
    (hb : Bytes.RepAddressRef addrTy h b x_block)
    (hbA : ixAddr b = A)
    (hrec : recordOf E₀ A = some c)
    (hmuts : c.info = .muts ms)
    (ev : ObsFn W "KernelWhnf::struct_block_member_addrs" [sp, x_block] h r h' cs) :
    ∃ as : List Bytes.Address,
      RepList Core.addrListEnum (Bytes.RepAddressRef addrTy) h' as r ∧
      as.map Core.ixAddr = Ingress.blockRecurAddrs A ms.toList := by
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  rcases Obs.«KernelWhnf::struct_block_member_addrs».obs ev with
    ⟨m2, cs12, w39, w40, w41, w42, x_members, cs92, ev14, ev94, hc111⟩ |
    ⟨m2, cs12, x_info, w39, w40, w41, w42, m134, ev14, hne112, _, _, _, hc146⟩
  · subst hc111
    have hnc12 : ¬ View.HashedCollision { env := E₀ } [] cs12 :=
      fun hc => hnc (Core.collision_mono (fun cl hcl => by simp [hcl]) hc)
    obtain ⟨_, bytes, c', _, hh, ha, hex, _, hrep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb ev14
    have hraw : bytes.toArray = lc.rawBytes.data := by
      have h1 := Core.load_escape hget hnc12 ⟨bytes.toArray⟩ hh (ha.trans hbA)
      exact congrArg ByteArray.data h1
    have hc'Eq : c' = c := by
      have hbEq : (⟨bytes.toArray⟩ : ByteArray) = lc.rawBytes := ByteArray.ext hraw
      rw [hbEq, hdec] at hex
      exact (Except.ok.inj hex).symm
    subst hc'Eq
    obtain ⟨_, _, _, _, _, infoV, shV, rfV, unV, bdV, hvC, hinfoRep, _, _, _, _⟩ := hrep
    injection hvC with _ _ hargsC
    injection hargsC with hinfoEq _
    rw [hmuts] at hinfoRep
    obtain ⟨msPtr, hmsV, hmsRep⟩ := hinfoRep
    rw [← hinfoEq] at hmsV
    injection hmsV with _ _ hargsM
    injection hargsM with hmsPtrEq _
    subst hmsPtrEq
    have hmemRep : Core.Specs.Callees.MembersRep m2 ms.toList x_members :=
      Route.membersRep_of_repMutConstList hmsRep
    obtain ⟨_, as, has, hmap⟩ :=
      Ingress.build_recur_addrs_spec hmemRep
        (Bytes.repAddressRef_heapMono₂ addrTy ev14.heap_extends hb) ev94
    rw [← Ingress.blockRecurAddrs_eq_mapIdx, hbA] at hmap
    exact ⟨as, has, hmap⟩
  · subst hc146
    have hnc12 : ¬ View.HashedCollision { env := E₀ } [] cs12 :=
      fun hc => hnc (Core.collision_mono (fun cl hcl => by simp [hcl]) hc)
    obtain ⟨_, bytes, c', _, hh, ha, hex, _, hrep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb ev14
    have hraw : bytes.toArray = lc.rawBytes.data := by
      have h1 := Core.load_escape hget hnc12 ⟨bytes.toArray⟩ hh (ha.trans hbA)
      exact congrArg ByteArray.data h1
    have hc'Eq : c' = c := by
      have hbEq : (⟨bytes.toArray⟩ : ByteArray) = lc.rawBytes := ByteArray.ext hraw
      rw [hbEq, hdec] at hex
      exact (Except.ok.inj hex).symm
    subst hc'Eq
    obtain ⟨_, _, _, _, _, infoV, _, _, _, _, hvC, hinfoRep, _, _, _, _⟩ := hrep
    injection hvC with _ _ hargsC
    injection hargsC with hinfoEq _
    rw [hmuts] at hinfoRep
    obtain ⟨msPtr, hmsV, _⟩ := hinfoRep
    rw [← hinfoEq] at hmsV
    exact (hne112 [msPtr] rfl hmsV).elim

/-- At a modeled block of one inductive with one constructor and no index, any bounded
collision-free `KernelWhnf::struct_is_rec` run at any `.iPrj ⟨0, A⟩` record answering other than
`1` yields `False`. Unlike `FamilyAlias.struct_is_rec_one`, this requires only `EnvDecoded` and
`Good` (no `ScopedCoreFacts`). -/
theorem struct_is_rec_one_of_good
    {E₀ : Ixon.Env} (hdec : Ingress.EnvDecoded E₀)
    {A : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    (hrecord : recordOf E₀ A = some cb)
    (hmuts : cb.info = .muts #[.indc ind])
    (hproj : recordOf E₀ (Core.iprjAddr A 0) = some (memberProjection A 0 (.indc ind)))
    (hroute : Route.blockRoute E₀ A = some true)
    (hidx : ind.indices.toNat = 0)
    (hsz : ind.ctors.size = 1)
    (hshape : ∃ (ct : Ixon.Constructor) (T Bd : Route.ScanTree),
      ind.ctors[0]? = some ct ∧ ct.params.toNat = ind.params.toNat ∧
      Route.ExprTree cb.refs.toList
        (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
        cb.sharing.toList 4294967295 ct.typ T ∧
      T.peel (ct.params.toNat + ct.fields.toNat) = some Bd ∧
      (∃ a, Bd.head = .const a) ∧
      Bd.args.length = ct.params.toNat + ind.indices.toNat ∧
      ∀ k < ct.params.toNat, Bd.args[k]? = some .atom)
    {sp v : SV} {h h' : Heap F} {cs : List (Call F)} {pa : Bytes.Address} {cm : Ixon.Constant}
    (ev : ObsFn W "KernelWhnf::struct_is_rec" [sp] h v h' cs) (hv : v ≠ .field 1)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] cs) (hbd : Bounded cs)
    (hpa : Bytes.RepAddressRef addrTy h pa sp)
    (hcmRec : recordOf E₀ (ixAddr pa) = some cm)
    (hcmInfo : cm.info = .iPrj ⟨(0 : Nat).toUInt64, A⟩) :
    False := by
  obtain ⟨ct, T', Bd', hct0, hparN, hET', hpeel', hhd, hlen, hat⟩ := hshape
  have hctl : ind.ctors.toList = [ct] := by
    obtain ⟨x, hx⟩ := Claim.array_of_size_one ind.ctors hsz
    rw [hx] at hct0
    have e5 : x = ct := by simpa using hct0
    simp [hx, e5]
  have hR := hroute
  rw [FamilyAlias.blockRoute_one hrecord hmuts hctl] at hR
  have hans : Route.ctorAnswer (Route.isIndAt E₀)
      (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList) cb.refs.toList
      cb.sharing.toList ct = some true := by
    rcases FamilyAlias.orElse_eq_true hR with h1 | h1
    · exact h1
    · cases h1
  obtain ⟨T, Bd, hET, hpeelP, hnest⟩ := FamilyAlias.ctorAnswer_true hans
  have eT : T' = T := Route.ExprTree.functional hET' hET
  subst T'
  rw [hidx, Nat.add_zero] at hlen
  have hargs : ∀ X ∈ Bd'.args, X = .atom := by
    intro X hX
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hX
    have hklt : k < Bd'.args.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [hat k (by omega)] at hk
    exact (Option.some.inj hk).symm
  rw [FamilyAlias.peel_add ct.params.toNat ct.fields.toNat hpeelP] at hpeel'
  have hfs : Bd.fieldsScan
      (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList) = true :=
    FamilyAlias.fieldsScan_of_nested (Route.isIndAt E₀) _ hhd hargs ct.fields.toNat Bd.size Bd
      hpeel' hnest
  obtain ⟨m2, p9, cs15, w42, w43, w44, w45, w46, w47, x_block, w48, m90, v116, m117, cs127, cs149,
    ev17, hs15, ld11, e2_90, ev129, hs127, ev151, hs149⟩ := Core.rs_is_rec ev hv
  have hnc15 : ¬ View.HashedCollision { env := E₀ } [] cs15 :=
    fun hc => hnc (Core.collision_mono hs15 hc)
  have hbd15 : Bounded cs15 := Core.bounded_sub hs15 hbd
  obtain ⟨b, i0, -, hb2, -, hinfo⟩ :=
    Typing.get_ci_induct_record hdec hnc15 hbd15 ev17 hpa ld11 hcmRec
  have hbA : ixAddr b = A := by
    rw [hcmInfo] at hinfo
    injection hinfo with hpp
    injection hpp with _ hb
    exact hb.symm
  have hnc127 : ¬ View.HashedCollision { env := E₀ } [] cs127 :=
    fun hc => hnc (Core.collision_mono hs127 hc)
  obtain ⟨xs, hxs, hxsMap⟩ :=
    struct_block_member_addrs_muts_of_good hnc127
      (Core.se_addrRep_mono e2_90 hb2) hbA hrecord hmuts ev129
  have hxsSingle : ∃ a₀, xs = [a₀] ∧ ixAddr a₀ = Core.iprjAddr A 0 := by
    have hmap' : xs.map ixAddr = [Core.iprjAddr A 0] := by
      simpa [Ingress.blockRecurAddrs, Ingress.blockRecurAddrsAux,
        Core.Specs.Callees.memberProjInfo, Core.projAddr, Core.iprjAddr] using hxsMap
    cases xs with
    | nil => simp at hmap'
    | cons a₀ rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap'
        exact ⟨a₀, rfl, hmap'⟩
      | cons _ _ => simp at hmap'
  obtain ⟨a₀, rfl, hxa₀⟩ := hxsSingle
  obtain ⟨xm, ptr1, h1, h2, cs1, v1, -, hrep1, ev1, hs1, ld1, hscan⟩ :=
    Core.rs_scan_members (cs149.length + 1) (Nat.lt_succ_self _) ev151 hxs hxs hv a₀
      List.mem_cons_self
  have hnc1 : ¬ View.HashedCollision { env := E₀ } [] cs1 :=
    fun hc => hnc (Core.collision_mono (fun x hx => hs149 x (hs1 x hx)) hc)
  have hbd1 : Bounded cs1 := Core.bounded_sub (fun x hx => hs149 x (hs1 x hx)) hbd
  have hproj₀ : recordOf E₀ (ixAddr a₀) = some (memberProjection A 0 (.indc ind)) := by
    rw [hxa₀]; exact hproj
  obtain ⟨tyPtr0, blkPtr, hld1, hp56, hi56, hc56⟩ :=
    Typing.former_get_ci_value hnc1 hbd1 hrep1 ev1 hproj₀ hrecord hmuts
  have hv1 := Except.ok.inj (ld1.symm.trans hld1)
  obtain ⟨rr, h3, cs3, ev3, hs3, hrr, -, hxs2⟩ := hscan _ _ _ _ _ _ _ _ hv1
  obtain ⟨b', i1, -, hb'2, -, hinfo'⟩ :=
    Typing.get_ci_induct_record hdec hnc1 hbd1 ev1 hrep1 hld1 hproj₀
  have hb'A : ixAddr b' = A := by
    have h0 : (memberProjection A 0 (.indc ind)).info = .iPrj ⟨(0 : Nat).toUInt64, A⟩ := rfl
    rw [h0] at hinfo'
    injection hinfo' with hpp
    injection hpp with _ hb
    exact hb.symm
  have hK : ZMod.val ((ind.ctors.size : F) - 0) = ind.ctors.size := by
    rw [sub_zero]
    exact ZMod.val_natCast_of_lt (Nat.lt_trans hc56 (by decide))
  obtain ⟨hh1, hh2, ptrc, csc, nlc, tyc, restc, ehc, evc, hsc, ldc, hfc⟩ :=
    FamilyAlias.scan_ctors_tree ind.ctors.size hK ev3 hxs2 hrr 0 (by omega)
  have hncC : ¬ View.HashedCollision { env := E₀ } [] csc :=
    fun hc => hnc (Core.collision_mono (fun x hx => hs149 x (hs3 x (hsc x hx))) hc)
  have hbdC : Bounded csc := Core.bounded_sub (fun x hx => hs149 x (hs3 x (hsc x hx))) hbd
  have hb'1 : Bytes.RepAddressRef addrTy hh1 b' blkPtr := Core.se_addrRep_mono ehc hb'2
  obtain ⟨-, -, -, blkBytes, cb₂, ms₂, ind₂, ct₂, blobs, v₂, hhB, haB, hexB, -, hcb₂, hms₂, hct₂,
    -, hldv₂, hraw₂⟩ := Ingress.get_ci_cprj_spec hbdC hb'1 evc
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrecord
  have hbB : blkBytes = lcB.rawBytes :=
    Core.load_escape hgetB hncC blkBytes hhB (haB.trans hb'A)
  have e1 : cb₂ = cb := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
  subst cb₂
  have e2 : ms₂ = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb₂.symm.trans hmuts)
  subst ms₂
  have hv0 : ZMod.val ((0 : Nat) : F) = 0 := by simp
  rw [hv0] at hms₂
  have e3 : ind₂ = ind := by
    have e : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst).toList[0]? = some (.indc ind) := rfl
    exact Ixon.MutConst.indc.inj (Option.some.inj (hms₂.symm.trans e))
  subst ind₂
  have hct₂' : ind.ctors.toList[0]? = some ct₂ := by
    have hcz : ZMod.val ((0 : F) + ((0 : Nat) : F)) = 0 := by simp
    rw [← hcz]; exact hct₂
  rw [hctl] at hct₂'
  have e4 : ct₂ = ct := by simpa using hct₂'.symm
  subst ct₂
  have hv2 : v₂ = .construct Core.kciEnum "Ctor" (nlc :: tyc :: restc) :=
    Except.ok.inj (hldv₂.symm.trans ldc)
  obtain ⟨-, -, -, -, -, tyPtrC, blkPtrC, bC, -, -, hvC, rtyC⟩ := hraw₂
  rw [hvC] at hv2
  injection hv2 with _ _ hargs2
  injection hargs2 with _ hargs2
  injection hargs2 with htyc _
  obtain ⟨T₂, hET₂, hTA⟩ := Route.treeAt_of_rawConv rtyC
  rw [hb'A] at hET₂
  have eT2 : T₂ = T := Route.ExprTree.functional hET₂ hET
  subst T₂
  rw [htyc] at hTA
  have hf := hfc T hTA
  rw [ZMod.val_natCast_of_lt (Nat.lt_trans hp56 (by decide)), ← hparN,
    FamilyAlias.peelTol_of_peel _ hpeelP] at hf
  have hMM : ∀ x ∈ Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList,
      x ∈ ([a₀] : List Bytes.Address).map Core.ixAddr := by
    intro x hx
    rw [← hxsMap] at hx
    exact hx
  have ht := FamilyAlias.fieldsScan_mono hMM Bd hfs
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- Helper: in a `ReadsBlock` where every member is `.indc`, `FewInductives` at `A` forces the
block to have a single inductive member `#[.indc ind]`. -/
private theorem readsBlock_single_member_of_fewInductives
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    {A : _root_.Address} {c : Ixon.Constant}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (hrecA : recordOf E₀ A = some c)
    (hb₀ : ixAddr b₀ = A)
    (hS : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hfew : Core.FewInductives ⟨E₀, env, t, lim⟩ A) :
    ∃ ind : Ixon.Inductive, c.info = .muts #[.indc ind] ∧ dataRest = [] := by
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, hfirst0, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀.symm ▸ hrecA))
  subst source
  have hrecAt : Ix.Cert.recordAt E₀ A = some c := (hS.recordOf_eq_recordAt A).symm.trans hrecA
  have hle1 := hfew c members hrecAt hmutsR
  have hfilt : (members.toList.filter Core.isIndc).length = inds.length := by
    rw [horderR]
    have haux : ∀ xs : List Ixon.Inductive, (List.filter Core.isIndc (xs.map .indc)).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [List.map_cons, List.filter_cons, Core.isIndc, ih]
    exact haux inds
  have hlenEq : (m0 :: dataRest).length = inds.length := by
    have haux : ∀ {i : Nat} {is : List Ixon.Inductive} {rs : List (List (Ix.Kernel.Inductives.Gate.CtorRecord .anon))}
        {ds : List Member},
        Declared.DeclaredMembers t E₀ (ixAddr b₀) c members i is rs ds → ds.length = is.length := by
      intro i is rs ds h
      induction h with
      | nil => rfl
      | cons _ _ _ ih => exact congrArg Nat.succ ih
    exact haux hdeclR
  have hindsLen : inds.length = 1 := by simp only [List.length_cons] at hlenEq; omega
  have hdataNil : dataRest = [] := by
    cases dataRest with
    | nil => rfl
    | cons _ _ => simp only [List.length_cons] at hlenEq; omega
  obtain ⟨ind, hindsEq⟩ : ∃ ind, inds = [ind] := by
    cases inds with
    | nil => simp at hindsLen
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp at hindsLen
  have hmemEq : members = #[.indc ind] := by
    have hlist : members.toList = [.indc ind] := by rw [horderR, hindsEq]; rfl
    exact Array.ext' hlist
  exact ⟨ind, hmemEq ▸ hmutsR, hdataNil⟩

/-- `block_is_multi = 0` on `b` implies `FewInductives` at `ixAddr b`. -/
theorem fewInductives_of_block_is_multi_zero
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    (hdec : Ingress.EnvDecoded E₀)
    {bq : SV} {h3 h4 : Heap F} {cs3 : List (Call F)} {b : Bytes.Address}
    (ev : ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3)
    (good : Core.Good ⟨E₀, env, t, lim⟩ cs3)
    (hb : Bytes.RepAddressRef addrTy h3 b bq) :
    Core.FewInductives ⟨E₀, env, t, lim⟩ (ixAddr b) := by
  intro cst ms hcst hmuts
  obtain ⟨lc, hget, _, hdeExact, _⟩ := hdec.recordAt_deConstantExact hcst
  have hdecodeEq : ∀ {cs12 : List (Call F)} {m2 : Heap F} {val : SV},
      (∀ cl ∈ cs12, cl ∈ cs3) →
      ObsFn W "Ingress::load_verified_constant" [bq] h3 val m2 cs12 →
      ∃ sh rf un bd lp,
        val = .construct "Ixon::Constant" "Mk"
          [.construct "Ixon::ConstantInfo" "Muts" [lp], sh, rf, un, bd] ∧
        Core.Specs.Callees.MembersRep m2 ms.toList lp := by
    intro cs12 m2 val hsub12 ev14
    have hnc12 : ¬ View.HashedCollision { env := E₀ } [] cs12 :=
      fun hc => good.1 (Core.collision_mono hsub12 hc)
    obtain ⟨_, bytes, c', _, hh, ha, hex, _, hrep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb ev14
    have hbEq : (⟨bytes.toArray⟩ : ByteArray) = lc.rawBytes :=
      Core.load_escape hget hnc12 ⟨bytes.toArray⟩ hh ha
    have hc'Eq : c' = cst := by rw [hbEq, hdeExact] at hex; exact (Except.ok.inj hex).symm
    subst hc'Eq
    obtain ⟨_, _, _, _, _, infoV, shV, rfV, unV, bdV, hvC, hinfoRep, _, _, _, _⟩ := hrep
    rw [hmuts] at hinfoRep
    obtain ⟨lp, hmsV, hmsRep⟩ := hinfoRep
    rw [hmsV] at hvC
    exact ⟨shV, rfV, unV, bdV, lp, hvC, Route.membersRep_of_repMutConstList hmsRep⟩
  have hisIndcEq : Core.isIndc = Core.Specs.Callees.isIndc := by
    funext m; cases m <;> rfl
  rw [hisIndcEq]
  rcases Obs.«KernelModeled::block_is_multi».obs ev with
    ⟨m2, cs12, w39, w40, w41, w42, x_members, m90, cs101, ev14, ev103, _, _, hc118⟩ |
    ⟨m2, cs12, w39, w40, w41, w42, x_members, m90, cs101, ev14, ev103, _, _, hc126⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he131, _, _⟩ |
    ⟨m2, cs12, x_info, _, _, _, _, ev14, hne134, _, _, hc140⟩
  · have hcall : (⟨"KernelModeled::muts_indc_count", [x_members], m2⟩ : Call F) ∈ cs3 := by
      rw [hc118]; simp
    obtain ⟨_, _, _, _, lp, hvC, hmemRep⟩ := hdecodeEq (fun cl hcl => by rw [hc118]; simp [hcl]) ev14
    injection hvC with _ _ hargs
    injection hargs with hinfo _
    injection hinfo with _ _ hargsM
    injection hargsM with hlp _
    subst hlp
    have hlen : ms.toList.length < 2 ^ 39 := RomBound.bounded_length_lt good.2 hcall (by simp) hmemRep
    have hflen : (ms.toList.filter Core.Specs.Callees.isIndc).length < 2 ^ 39 :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
    obtain ⟨hcnt, _⟩ := Core.ModeledAux.muts_indc_count_spec hmemRep ev103
    have h0 : (ms.toList.filter Core.Specs.Callees.isIndc).length = 0 :=
      (Core.ModeledAux.natCast_inj_lt (by decide) hflen (Aiur.Value.field.inj hcnt)).symm
    omega
  · have hcall : (⟨"KernelModeled::muts_indc_count", [x_members], m2⟩ : Call F) ∈ cs3 := by
      rw [hc126]; simp
    obtain ⟨_, _, _, _, lp, hvC, hmemRep⟩ := hdecodeEq (fun cl hcl => by rw [hc126]; simp [hcl]) ev14
    injection hvC with _ _ hargs
    injection hargs with hinfo _
    injection hinfo with _ _ hargsM
    injection hargsM with hlp _
    subst hlp
    have hlen : ms.toList.length < 2 ^ 39 := RomBound.bounded_length_lt good.2 hcall (by simp) hmemRep
    have hflen : (ms.toList.filter Core.Specs.Callees.isIndc).length < 2 ^ 39 :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
    obtain ⟨hcnt, _⟩ := Core.ModeledAux.muts_indc_count_spec hmemRep ev103
    have h1 : (ms.toList.filter Core.Specs.Callees.isIndc).length = 1 :=
      (Core.ModeledAux.natCast_inj_lt (a := 1) (by decide) hflen
        (by simpa using Aiur.Value.field.inj hcnt)).symm
    omega
  · exact absurd (Aiur.Value.field.inj he131) (by decide)
  · subst hc140
    obtain ⟨_, _, _, _, lp, hvC, _⟩ := hdecodeEq (fun cl hcl => by simp [hcl]) ev14
    injection hvC with _ _ hargs
    injection hargs with hinfo _
    exact (hne134 [lp] rfl hinfo).elim

/-- Helper: extract member 0's `Ixon.Inductive` field counts and constructor metadata from
`ReadsBlock` when `dataRest = []`. -/
private theorem readsBlock_single_member_ctor_fields
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {m0 : Member} {es : List Eliminator}
    (hrecA : recordOf E₀ A = some c)
    (hb₀ : ixAddr b₀ = A)
    (hmuts : c.info = .muts #[.indc ind])
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk [m0] es) :
    ind.indices.toNat = m0.shape.nIdx ∧
    ind.ctors.size = m0.shape.ctors.length ∧
    ∀ (k : Nat) (ct_raw : Ixon.Constructor) (ct_sh : ConstantVal .anon × Nat),
      ind.ctors[k]? = some ct_raw → m0.shape.ctors[k]? = some ct_sh →
      ct_raw.fields.toNat = ct_sh.2 := by
  obtain ⟨source, members, _, inds, _, _, _, _, _, _, rows,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀.symm ▸ hrecA))
  subst source
  have hmemEq : members = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts)
  subst members
  have hindsEq : inds = [ind] := by
    cases inds with
    | nil => simp at horderR
    | cons x xs =>
      cases xs with
      | nil =>
        have h1 : [Ixon.MutConst.indc ind] = [Ixon.MutConst.indc x] := horderR
        injection h1 with hx _
        exact congrArg (· :: []) (Ixon.MutConst.indc.inj hx).symm
      | cons _ _ => simp at horderR
  subst inds
  obtain ⟨ty, xs, hm0Eq, _, hxs⟩ := hdeclR.atMember (j := 0) (ind := ind) rfl
  have hm0 : m0 = Declared.fromRecord t (ixAddr b₀) 0 ind ty xs := by simpa using hm0Eq
  have hxsLen : xs.length = ind.ctors.toList.length := by
    have haux : ∀ {α β : Type} {f : α → Option β} {as : List α} {bs : List β},
        as.mapM f = some bs → bs.length = as.length := by
      intro α β f as
      induction as with
      | nil => intro bs h; simp at h; subst h; rfl
      | cons a as ih =>
        intro bs h
        rw [List.mapM_cons] at h
        cases hfa : f a with
        | none => rw [hfa] at h; cases h
        | some b =>
          rw [hfa] at h
          cases hrest : as.mapM f with
          | none => rw [hrest] at h; cases h
          | some bs' =>
            rw [hrest] at h
            simp only [bind, Option.bind, pure, Option.some.injEq] at h
            subst h
            exact congrArg Nat.succ (ih hrest)
    exact haux hxs
  have hxsGet : ∀ {k : Nat} {ct_raw : Ixon.Constructor}
      {cr : Ix.Kernel.Inductives.Gate.CtorRecord .anon},
      ind.ctors.toList[k]? = some ct_raw → xs[k]? = some cr →
      ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c #[.indc ind] ct_raw = some cr := by
    have haux : ∀ {α β : Type} {f : α → Option β} {as : List α} {bs : List β},
        as.mapM f = some bs → ∀ (k : Nat) a b, as[k]? = some a → bs[k]? = some b → f a = some b := by
      intro α β f as
      induction as with
      | nil => intro bs _ k a _ ha; simp at ha
      | cons a₀ as ih =>
        intro bs h
        rw [List.mapM_cons] at h
        cases hfa : f a₀ with
        | none => rw [hfa] at h; cases h
        | some b₀ =>
          rw [hfa] at h
          cases hrest : as.mapM f with
          | none => rw [hrest] at h; cases h
          | some bs' =>
            rw [hrest] at h
            simp only [bind, Option.bind, pure, Option.some.injEq] at h
            subst h
            intro k a b ha hb
            cases k with
            | zero =>
              have ha' : a₀ = a := Option.some.inj ha
              have hb' : b₀ = b := Option.some.inj hb
              subst ha' hb'; exact hfa
            | succ k' => exact ih hrest k' a b ha hb
    intro k ct_raw cr h1 h2
    exact haux hxs k ct_raw cr h1 h2
  have hidxEq : ind.indices.toNat = m0.shape.nIdx := by
    rw [hm0]; rfl
  have hctLenEq : ind.ctors.size = m0.shape.ctors.length := by
    rw [hm0]
    simp [Member.shape, Declared.fromRecord, Declared.fieldRows, hxsLen]
  refine ⟨hidxEq, hctLenEq, ?_⟩
  intro k ct_raw ct_sh hraw hsh
  rw [hm0] at hsh
  simp only [Member.shape, Declared.fromRecord, Declared.fieldRows, List.map_map,
    List.getElem?_map] at hsh
  cases hxk : xs[k]? with
  | none => rw [hxk] at hsh; cases hsh
  | some cr =>
    rw [hxk] at hsh
    simp only [Option.map_some, Option.some.injEq, Function.comp_def] at hsh
    have hwire := hxsGet (by rwa [Array.getElem?_toList]) hxk
    unfold ctorWireAt at hwire
    simp only [Option.map_eq_some_iff] at hwire
    obtain ⟨tyC, _, hcrEq⟩ := hwire
    rw [← hcrEq] at hsh
    exact congrArg Prod.snd hsh

/-- **Narrowed Stage 1 `hnonRec` discharge**: on a modeled block (`Route.blockRoute E₀ A = some true`),
the narrowed `hnonRec` hypothesis of `ScopedLiftInstances.newLoads_consBlockInds_narrow` is
vacuously satisfied (`False.elim`). -/
theorem hnonRec_narrow_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec bFam : ByteAddr} {ptrBlk rcBlk ptrFam locator rFam : SV}
    {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {cS : Core.ScopedCtx}
    (hcS_E : cS.E = E₀) (hcS_t : cS.t = t) (hcS_env : cS.env = env) (hcS_lim : cS.lim = lim)
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hb₀ : ixAddr b₀ = A)
    (hroute : Route.blockRoute E₀ A = some true)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hcvLen : cvTas.length = p₁.members.length) :
    ∀ (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length)
      (ct : ConstantVal .anon × Nat),
      ixAddr a = Core.iprjAddr (ixAddr b₀) j →
      Core.FewInductives (liftScopedCtx cS
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env)).toCtx (ixAddr b₀) →
      (p₁.members[j]'(hcvLen ▸ hj)).nIdx = 0 →
      (p₁.members[j]'(hcvLen ▸ hj)).ctors = [ct] →
      ct.2 = 0 →
      Core.NonrecursiveLoad (liftScopedCtx cS
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env)) a →
      blockRawRec p₀ = false := by
  intro a j hj ct _ hfew hni0 hctEq hc2 _
  exfalso
  have hfew' : Core.FewInductives ⟨E₀, (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env), t, lim⟩ A := by
    simpa only [liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim, hb₀] using hfew
  obtain ⟨ind, hmuts, hdataNil⟩ :=
    readsBlock_single_member_of_fewInductives hrecA hb₀ hS hread hfew'
  subst hdataNil
  obtain ⟨_, ⟨_, _, hp1Eq⟩, _, _⟩ := blockIndsRunJ_freshAt hInd
  have hp1Members : p₁.members = [m0.shape] := by
    rw [hp1Eq, BlockShape.withSorts_members, hpMembers]; rfl
  have hj0 : j = 0 := by
    have hjM : j < p₁.members.length := hcvLen ▸ hj
    rw [hp1Members] at hjM
    simp only [List.length_singleton] at hjM
    omega
  subst hj0
  have hmem0 : p₁.members[0]'(hcvLen ▸ hj) = m0.shape := by
    have h1 : p₁.members[0]? = some m0.shape := by rw [hp1Members]; rfl
    rw [List.getElem?_eq_getElem (hcvLen ▸ hj)] at h1
    exact Option.some.inj h1
  rw [hmem0] at hni0 hctEq
  obtain ⟨hidxEq, hctLenEq, hctFields⟩ :=
    readsBlock_single_member_ctor_fields hrecA hb₀ hmuts hread
  have hidx0 : ind.indices.toNat = 0 := hidxEq.trans hni0
  have hsz1 : ind.ctors.size = 1 := by rw [hctLenEq, hctEq]; rfl
  have hshape :=
    oneMember_ctor_return_tree_of_checkFamily hobsFam hsubFam hownerMid hownerEq
      hrecA hS hbound hmuts hsz1
  refine zeroField_oneMember_false hrecA hmuts hroute hidx0 hsz1 hshape ?_
  intro ct_raw hct0
  have hsh0 : m0.shape.ctors[0]? = some ct := by rw [hctEq]; rfl
  exact (hctFields 0 ct_raw ct hct0 hsh0).trans hc2

/-- Helper: `Traversal` step keeping the next-slot continuation for iterating to slot `k`. -/
private theorem traversal_step_to {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {k : Nat}
    (small : ind.ctors.size < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F},
        Traversal calls ind xrc xni xblk k c h →
        ∀ j, c ≤ j → j < ind.ctors.size →
          ∃ h' ptr ty blk i nf m cs,
            Heap.Extends h h' ∧
            (∀ cl ∈ cs, cl ∈ calls) ∧
            ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (j : F)] h' ptr m cs ∧
            loadValue m ptr = .ok (.construct Core.kciEnum "Ctor"
              [.field (ind.lvls.toNat : F), ty, blk, i, .field (j : F), .field (ind.params.toNat : F),
                nf, .field 0]) := by
  intro rem
  induction rem with
  | zero => intro c hc _ _ j hj hlt; omega
  | succ rem ih =>
    intro c hc h htr j hj hlt
    obtain ⟨ptr, ty, blk, i, nf, m, cs, before, after, output, checks, next,
      hsub, evL, hld, hext1, _, evRet, hext2, htrNext⟩ :=
      Traversal.cons htr (by omega) small
    by_cases heq : j = c
    · subst heq
      exact ⟨h, ptr, ty, blk, i, nf, m, cs, Heap.Extends.refl _, hsub, evL, hld⟩
    · obtain ⟨h', ptr', ty', blk', i', nf', m', cs', hext3, hsub', evL', hld'⟩ :=
        ih (c + 1) (by omega) htrNext j (by omega) hlt
      exact ⟨h', ptr', ty', blk', i', nf', m', cs',
        evL.heap_extends.trans (hext1.trans (evRet.heap_extends.trans (hext2.trans hext3))),
        hsub', evL', hld'⟩

/-- In a block checked by `KernelModeled::check_family`, every constructor `ct` at `(j, k)` has
`ct.cidx.toNat = k`. -/
private theorem ctor_cidx_eq_of_checkFamily
    {calls : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {members : Array Ixon.MutConst}
    {rcBlk ptrFam locator rFam : SV} {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {bFam : ByteAddr}
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hmuts : c.info = .muts members)
    {j k : Nat} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (hmsJ : members[j]? = some (.indc ind))
    (hctK : ind.ctors[k]? = some ct) :
    ct.cidx.toNat = k := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore' hS
  have horig := originalRows hbound hsubFam hownerMid hobsFam
  have hchkOrig := OriginalRows.checked hbound horig unique
  obtain ⟨_, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr bFam) = some c := by rw [hownerEq]; exact hrecA
  have hcAEq : cA = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  obtain ⟨_, rfl, rfl, _, _, _, hc56, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := everyA j ind hmsJ
  have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) ptrFam j 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  have hkLt : k < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hctK).1
  obtain ⟨h', ptr, ty, blk, i, nf, m, csL, hext, hsubL, evL, hldL⟩ :=
    traversal_step_to hc56 ind.ctors.size 0 (Nat.zero_add _) htr k (Nat.zero_le _) hkLt
  have hbdL : Bounded csL := Core.bounded_sub hsubL hbound
  obtain ⟨-, -, -, _, cb₂, ms₂, ind₂, ct₂, _, v₂, hhB, haB, hexB, -, hcb₂, hms₂, hct₂,
    -, hldv₂, hraw₂⟩ :=
    Ingress.get_ci_cprj_spec hbdL (Bytes.repAddressRef_heapMono₂ addrTy hext base) evL
  have hcb₂Eq : cb₂ = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono hsubL hhB) haB hexB
  subst cb₂
  have hms₂Eq : ms₂ = members := Ixon.ConstantInfo.muts.inj (hcb₂.symm.trans hmuts)
  subst ms₂
  have hjLt : j < members.size := (Array.getElem?_eq_some_iff.mp hmsJ).1
  have hmsLt : members.size < 72057594037927936 := Nat.lt_trans smallA (by decide)
  have hjVal : ZMod.val ((j : Nat) : F) = j :=
    ZMod.val_natCast_of_lt (Nat.lt_trans (Nat.lt_trans hjLt hmsLt) (by decide))
  have hkVal : ZMod.val ((k : Nat) : F) = k :=
    ZMod.val_natCast_of_lt (Nat.lt_trans (Nat.lt_trans hkLt hc56) (by decide))
  rw [hjVal] at hms₂
  rw [hkVal] at hct₂
  have hind₂Eq : ind₂ = ind := by
    have hmsJ' : members.toList[j]? = some (.indc ind) := by rwa [Array.getElem?_toList]
    exact Ixon.MutConst.indc.inj (Option.some.inj (hms₂.symm.trans hmsJ'))
  subst ind₂
  have hct₂Eq : ct₂ = ct := by
    have hctK' : ind.ctors.toList[k]? = some ct := by rwa [Array.getElem?_toList]
    exact Option.some.inj (hct₂.symm.trans hctK')
  subst ct₂
  have hvv := Except.ok.inj (hldv₂.symm.trans hldL)
  obtain ⟨_, hccidx, _, _, _, _, _, _, _, _, hvC, _⟩ := hraw₂
  rw [hvC] at hvv
  injection hvv with _ _ hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with _ hargs
  injection hargs with hcidxF _
  exact Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hccidx (by decide))
    (Nat.lt_trans (Nat.lt_trans hkLt hc56) (by decide)) hcidxF

/-- Helper: locate a constructor `(cvC, nF)` in `ctorsAs` at its canonical address
`cprjAddr A i' j'` and pin `(ixAddr b, ZMod.val i) = (A, i')` and `j' = 0`. -/
private theorem ctor_in_ctorsAs_pins_block
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant}
    {env env₁ : Env .anon} {b₀ bRec bFam : ByteAddr} {ptrBlk rcBlk ptrFam locator rFam : SV}
    {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hmemLt : (m0 :: dataRest).length < UInt64.size)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    {b : Bytes.Address} {i : F} {cvC : ConstantVal .anon} {nPc nF : Nat}
    (hbh : Core.HashedBlockAt E₀ (ixAddr b))
    (hfC : (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find?
      (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc nF))
    (hmemC : ∃ cs' ∈ ctorsAs, (cvC, nF) ∈ cs') :
    ixAddr b = A ∧
      ∃ (_ : ZMod.val i < (m0 :: dataRest).length)
        (hiC : ZMod.val i < ctorsAs.length)
        (hj : 0 < (ctorsAs[ZMod.val i]'hiC).length),
        ((ctorsAs[ZMod.val i]'hiC)[0]'hj) = (cvC, nF) ∧
        ∀ ind : Ixon.Inductive,
          (∃ ms, c.info = .muts ms ∧ ms[ZMod.val i]? = some (.indc ind)) →
          ∀ ct_raw, ind.ctors[0]? = some ct_raw → ct_raw.fields.toNat = nF := by
  obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀.symm ▸ hrecA))
  subst source
  obtain ⟨_, ⟨_, _, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hctorsNames, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpMembersP : (p₀.complete p₁).members = (m0 :: dataRest).map Member.shape := hp1Members
  have hcvLen : cvTas.length = (p₀.complete p₁).members.length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hpMembersP, ← hpMembers]; exact h1
  have hfst : ((p₀.complete p₁).members.zip cvTas).map Prod.fst = (m0 :: dataRest).map Member.shape := by
    rw [List.map_fst_zip (by omega)]; exact hpMembersP
  have hctorsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hctorsNames
    simp only [List.map_map, Function.comp_def] at h1
    calc ctorsAs.map (·.map (·.1.name))
        = (((p₀.complete p₁).members.zip cvTas).map Prod.fst).map (fun ms => ms.ctors.map (·.1.name)) := by
          simpa [BlockParts.complete_toBlockShape, List.map_map, Function.comp_def] using h1
      _ = (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
          rw [hfst, List.map_map]; rfl
  have hlenCtorsAs : ctorsAs.length = (m0 :: dataRest).length := by
    have h1 := congrArg List.length hctorsMapNames
    simpa using h1
  obtain ⟨cs', hcs', hxMem⟩ := hmemC
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hcs'
  obtain ⟨j', hj', hpairEq⟩ := List.mem_iff_getElem.mp hxMem
  have hi'D : i' < (m0 :: dataRest).length := hlenCtorsAs ▸ hi'
  have hgetRow := congrArg (fun l => l[i']?) hctorsMapNames
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi'D,
    Option.map_some, Option.some.injEq] at hgetRow
  have hj'D : j' < ((m0 :: dataRest)[i']'hi'D).ctors.length := by
    have hlenR := congrArg List.length hgetRow
    simp only [List.length_map, Member.shape] at hlenR
    omega
  have hgetJ := congrArg (fun l => l[j']?) hgetRow
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Member.shape,
    List.getElem?_eq_getElem hj'D, Option.map_some, Option.some.injEq] at hgetJ
  have hcvName_eq : cvC.name = (((m0 :: dataRest)[i']'hi'D).ctors[j']'hj'D).key := by
    rw [← congrArg (fun p => p.1.name) hpairEq]; exact hgetJ
  have hdeclLen : (m0 :: dataRest).length = inds.length := by
    have haux : ∀ {k : Nat} {is : List Ixon.Inductive}
        {rs : List (List (Ix.Kernel.Inductives.Gate.CtorRecord .anon))} {ds : List Member},
        Declared.DeclaredMembers t E₀ (ixAddr b₀) c members k is rs ds → ds.length = is.length := by
      intro k is rs ds h; induction h with
      | nil => rfl
      | cons _ _ _ ih => exact congrArg Nat.succ ih
    exact haux hdeclR
  have hi'I : i' < inds.length := hdeclLen ▸ hi'D
  let ind' := inds[i']'hi'I
  obtain ⟨ty', xs', hmEq', _, hxs'⟩ := hdeclR.atMember (List.getElem?_eq_getElem hi'I)
  have hmAt : (m0 :: dataRest)[i']'hi'D = Declared.fromRecord t (ixAddr b₀) (0 + i') ind' ty' xs' :=
    Option.some.inj ((List.getElem?_eq_getElem hi'D).symm.trans hmEq')
  have hmsI' : members[i']? = some (.indc ind') := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map, List.getElem?_eq_getElem hi'I]; rfl
  have hxsLen : xs'.length = ind'.ctors.toList.length := by
    have haux : ∀ {α β : Type} {f : α → Option β} {as : List α} {bs : List β},
        as.mapM f = some bs → bs.length = as.length := by
      intro α β f as; induction as with
      | nil => intro bs h; simp at h; subst h; rfl
      | cons a as ih =>
        intro bs h; rw [List.mapM_cons] at h
        cases hfa : f a with
        | none => rw [hfa] at h; cases h
        | some b =>
          rw [hfa] at h
          cases hrest : as.mapM f with
          | none => rw [hrest] at h; cases h
          | some bs' =>
            rw [hrest] at h; simp only [bind, Option.bind, pure, Option.some.injEq] at h
            subst h; exact congrArg Nat.succ (ih hrest)
    exact haux hxs'
  have hxsLen' : xs'.length = ind'.ctors.size := hxsLen.trans Array.length_toList
  have hlenM : ((m0 :: dataRest)[i']'hi'D).ctors.length = xs'.length := by
    rw [hmAt]; simp [Declared.fromRecord, Declared.fieldRows]
  have hj'Xs : j' < xs'.length := hlenM ▸ hj'D
  have hj'Ct : j' < ind'.ctors.size := hxsLen' ▸ hj'Xs
  have hfrAt : ((m0 :: dataRest)[i']'hi'D).ctors[j']'hj'D =
      ⟨keyOf t (ctorAddr (ixAddr b₀) i' (xs'[j']'hj'Xs).cidx), xs'[j']'hj'Xs⟩ := by
    have h1 : ((m0 :: dataRest)[i']'hi'D).ctors[j']? =
        some ⟨keyOf t (ctorAddr (ixAddr b₀) (0 + i') (xs'[j']'hj'Xs).cidx), xs'[j']'hj'Xs⟩ := by
      rw [hmAt]
      simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map,
        List.getElem?_eq_getElem hj'Xs, Option.map_some]
    rw [List.getElem?_eq_getElem hj'D] at h1
    simpa only [Nat.zero_add] using Option.some.inj h1
  have hwireJ' : ctorWireAt t (fun x => E₀.blobs.get? x) (ixAddr b₀) c members
      (ind'.ctors[j']'hj'Ct) = some (xs'[j']'hj'Xs) := by
    have haux : ∀ {α β : Type} {f : α → Option β} {as : List α} {bs : List β},
        as.mapM f = some bs → ∀ (k : Nat) a b, as[k]? = some a → bs[k]? = some b → f a = some b := by
      intro α β f as; induction as with
      | nil => intro bs _ k a _ ha; simp at ha
      | cons a₀ as ih =>
        intro bs h; rw [List.mapM_cons] at h
        cases hfa : f a₀ with
        | none => rw [hfa] at h; cases h
        | some b₀ =>
          rw [hfa] at h
          cases hrest : as.mapM f with
          | none => rw [hrest] at h; cases h
          | some bs' =>
            rw [hrest] at h; simp only [bind, Option.bind, pure, Option.some.injEq] at h
            subst h; intro k a b ha hb; cases k with
            | zero =>
              have ha' := Option.some.inj ha; have hb' := Option.some.inj hb
              subst ha' hb'; exact hfa
            | succ k' => exact ih hrest k' a b ha hb
    exact haux hxs' j' (ind'.ctors[j']'hj'Ct) (xs'[j']'hj'Xs)
      (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hj'Ct])
      (List.getElem?_eq_getElem hj'Xs)
  have hrawCidx : (ind'.ctors[j']'hj'Ct).cidx.toNat = j' :=
    ctor_cidx_eq_of_checkFamily hobsFam hsubFam hownerMid hownerEq hrecA hS hbound hmutsR hmsI'
      (Array.getElem?_eq_getElem hj'Ct)
  have hcidxJ' : (xs'[j']'hj'Xs).cidx = j' := by
    unfold ctorWireAt at hwireJ'
    simp only [Option.map_eq_some_iff] at hwireJ'
    obtain ⟨_, _, hcrEq⟩ := hwireJ'
    rw [← hcrEq]; exact hrawCidx
  have hcvAddr : cvC.name = keyOf t (Core.cprjAddr A i' j') := by
    rw [hcvName_eq, hfrAt, hcidxJ', hb₀]
    rfl
  have hcvNameF : cvC.name = keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0) := by
    unfold Env.find? at hfC
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfC
  have hcpEq : Core.cprjAddr A i' j' = Core.cprjAddr (ixAddr b) (ZMod.val i) 0 :=
    Core.keyOf_inj htwf (hcvAddr.symm.trans hcvNameF)
  have hrecC : Ix.Cert.recordAt E₀ (Core.cprjAddr (ixAddr b) (ZMod.val i) 0) =
      some (constructorProjection A i' j') := by
    rw [← hcpEq]
    have h1 := (hmembersA members hmutsR i' (.indc ind') hmsI').2 ind' j' rfl hj'Ct
    exact (hS.recordOf_eq_recordAt _).symm.trans h1
  have hinfoC := hheldC_of_runStore hS (ixAddr b) hbh (ZMod.val i) 0 _ hrecC
  have hinfo0 : (constructorProjection A i' j').info = .cPrj ⟨i'.toUInt64, j'.toUInt64, A⟩ := rfl
  rw [hinfo0] at hinfoC
  have hp := Ixon.ConstantInfo.cPrj.inj hinfoC
  have hbEq : ixAddr b = A := (congrArg Ixon.ConstructorProj.block hp).symm
  have hi'64 : i' < UInt64.size := Nat.lt_trans hi'D hmemLt
  have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
  have hiEq : i' = ZMod.val i := by
    have h1 := congrArg UInt64.toNat (congrArg Ixon.ConstructorProj.idx hp)
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi'64,
      Nat.mod_eq_of_lt hi64] at h1
    exact h1
  have hj'64 : j' < UInt64.size := by
    rw [← hrawCidx]; exact (ind'.ctors[j']'hj'Ct).cidx.toBitVec.isLt
  have hj'Eq0 : j' = 0 := by
    have h1 := congrArg UInt64.toNat (congrArg Ixon.ConstructorProj.cidx hp)
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj'64,
      Nat.zero_mod] at h1
    exact h1
  subst hiEq hj'Eq0
  refine ⟨hbEq, hi'D, hi', hj', hpairEq, ?_⟩
  intro ind ⟨ms₂, hmuts₂, hms₂I⟩ ct_raw hct0
  have hms₂Eq : ms₂ = members := Ixon.ConstantInfo.muts.inj (hmuts₂.symm.trans hmutsR)
  subst ms₂
  have hindEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hms₂I.symm.trans hmsI'))
  subst ind
  have hctEq : ct_raw = ind'.ctors[0]'hj'Ct :=
    Option.some.inj (hct0.symm.trans (Array.getElem?_eq_getElem hj'Ct))
  subst ct_raw
  have hzipAt : ((p₀.complete p₁).members.zip cvTas)[ZMod.val i]? =
      some (((m0 :: dataRest)[ZMod.val i]'hi'D).shape, cvTas[ZMod.val i]'(by rw [hcvLen, hpMembersP, List.length_map]; exact hi'D)) := by
    have hiZ : ZMod.val i < ((p₀.complete p₁).members.zip cvTas).length := by
      rw [List.length_zip, hcvLen, hpMembersP, List.length_map, Nat.min_self]
      exact hi'D
    rw [List.getElem?_eq_getElem hiZ, List.getElem_zip]
    have hmP : (p₀.complete p₁).members[ZMod.val i]'(by rw [hpMembersP, List.length_map]; exact hi'D) =
        ((m0 :: dataRest)[ZMod.val i]'hi'D).shape := by
      have h1 : (p₀.complete p₁).members[ZMod.val i]? = some ((m0 :: dataRest)[ZMod.val i]'hi'D).shape := by
        rw [hpMembersP, List.getElem?_map, List.getElem?_eq_getElem hi'D]; rfl
      rw [List.getElem?_eq_getElem (by rw [hpMembersP, List.length_map]; exact hi'D)] at h1
      exact Option.some.inj h1
    rw [hmP]
  obtain ⟨ctorsA, sortss', hctA, _, hdeclC⟩ := hCtors.2.2 (ZMod.val i) _ hzipAt
  have hctAEq : ctorsA = ctorsAs[ZMod.val i]'hi' :=
    Option.some.inj (hctA.symm.trans (List.getElem?_eq_getElem hi'))
  subst ctorsA
  have hsh0 : ((m0 :: dataRest)[ZMod.val i]'hi'D).shape.ctors[0]? =
      some ((((m0 :: dataRest)[ZMod.val i]'hi'D).ctors[0]'hj'D).cv, (((m0 :: dataRest)[ZMod.val i]'hi'D).ctors[0]'hj'D).raw.fields) := by
    simp [Member.shape, List.getElem?_eq_getElem hj'D]
  obtain ⟨hnFEq, _, _, _⟩ := hdeclC.2.2 0 _ ((ctorsAs[ZMod.val i]'hi')[0]'hj') hsh0
    (List.getElem?_eq_getElem hj')
  have hnFpair : ((ctorsAs[ZMod.val i]'hi')[0]'hj').2 = nF := congrArg Prod.snd hpairEq
  rw [← hnFpair, hnFEq, hfrAt]
  dsimp only
  unfold ctorWireAt at hwireJ'
  simp only [Option.map_eq_some_iff] at hwireJ'
  obtain ⟨_, _, hcrEq⟩ := hwireJ'
  rw [← hcrEq]; rfl

/-- Helper: extract `ind.indices.toNat = 0` and `ind.ctors.size = 1` from an `Ingress::get_ci`
observation returning `Induct [nl, ty, np, 0, 1, u, blk, i]` on a single-inductive block `#[.indc ind]`. -/
private theorem induct_zeroIdx_oneCtor_of_get_ci
    {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    {ap ptr nl ty np u blk : SV} {h h' : Heap F} {cs : List (Call F)}
    {a b : Bytes.Address} {i : F}
    (hrecA : recordOf E₀ A = some c)
    (hmuts : c.info = .muts #[.indc ind])
    (hnc : ¬ View.HashedCollision { env := E₀ } [] cs)
    (hbd : Bounded cs)
    (ha : Bytes.RepAddressRef addrTy h a ap)
    (ev : ObsFn W "Ingress::get_ci" [ap] h ptr h' cs)
    (hld : loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, .field 0, .field 1, u, blk, .field i]))
    (hb : Bytes.RepAddressRef addrTy h' b blk)
    (hbA : ixAddr b = A) :
    ind.indices.toNat = 0 ∧ ind.ctors.size = 1 := by
  obtain ⟨_, _, cm, _, _, _, _, _, _, _, hres⟩ := Ingress.get_ci_spec hbd ha ev
  rcases Route.getCIRaw_isInduct hres hld with ⟨hiPrj, _⟩ | ⟨_, hno⟩
  · cases hcm : cm.info with
    | iPrj p =>
      dsimp only [Ingress.GetCIRawResult] at hres
      rw [hcm] at hres
      dsimp only [Ingress.RawInductValRep] at hres
      obtain ⟨_, blkBytes, cb', ms', ind', v', hhB, haB, hexB, _, hcb', hms', hld',
        _, _, hi56, hc56, _, _, blkPtr, b', hb'Eq, hb'Rep, hv', _⟩ := hres
      have hvEq : v' = .construct Core.kciEnum "Induct"
          [nl, ty, np, .field 0, .field 1, u, blk, .field i] :=
        Except.ok.inj (hld'.symm.trans hld)
      rw [hv'] at hvEq
      injection hvEq with _ _ hargs
      injection hargs with _ hargs
      injection hargs with _ hargs
      injection hargs with _ hargs
      injection hargs with hniEq hargs
      injection hargs with hncEq hargs
      injection hargs with _ hargs
      injection hargs with hblkEq hidxEq
      injection hidxEq with hidxEq _
      subst hblkEq
      have hbEq' : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb'Rep hb
      subst hbEq'
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrecA
      have hblkBytesEq : blkBytes = lcB.rawBytes :=
        Core.load_escape hgetB hnc blkBytes hhB (haB.trans (hb'Eq.symm.trans hbA))
      have hcb'Eq : cb' = c := by rw [hblkBytesEq, hdecB] at hexB; exact (Except.ok.inj hexB).symm
      subst cb'
      have hms'Eq : ms' = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
      subst ms'
      have hp0 : p.idx.toNat = 0 := by
        have hpLt : p.idx.toNat < 1 := (List.getElem?_eq_some_iff.mp hms').1
        omega
      rw [hp0] at hms'
      have hind'Eq : ind' = ind := by
        have e : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst).toList[0]? = some (.indc ind) := rfl
        exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans e))
      subst ind'
      exact ⟨Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hi56 (by decide)) (by decide) hniEq,
        Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hc56 (by decide)) (by decide) hncEq⟩
    | defn _ | axio _ | quot _ | recr _ | dPrj _ | cPrj _ | rPrj _ | muts _ =>
      simp [Route.isIPrj, hcm] at hiPrj
  · exact (hno _ rfl).elim

/-- **Stage 2 `hunitLike` discharge**: on a modeled block (`Route.blockRoute E₀ A = some true`),
the `hunitLike` residual obligation of `ordinaryNewLoads2_discharge` / `OrdinaryStageResidual`
is vacuously satisfied (`False.elim`). -/
theorem hunitLike_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec bFam : ByteAddr} {ptrBlk rcBlk ptrFam locator rFam : SV}
    {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {cS : Core.ScopedCtx}
    (hcS_E : cS.E = E₀) (hcS_t : cS.t = t) (hcS_env : cS.env = env) (hcS_lim : cS.lim = lim)
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hmemLt : (m0 :: dataRest).length < UInt64.size)
    (hroute : Route.blockRoute E₀ A = some true)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss) :
    let cS₁ := liftScopedCtx cS (consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env)
    let p := p₀.complete p₁
    ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SV) (npF i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
      ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
      Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a ap →
      loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
        [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h' b blk →
      (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (ixAddr a)) = some (.indInfo cvT caps) →
      Core.FewInductives (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx (ixAddr b) →
      (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
        some (.ctorInfo cvC nPc 0) →
      (∃ cs' ∈ ctorsAs, (cvC, 0) ∈ cs') →
      caps.unitlike = true ∧ caps.unitParams = ZMod.val npF ∧
        (reservedBasisNames.contains (keyOf t (ixAddr a)) = false ∨
          (ZMod.val npF = 0 ∧ ∀ us,
            isUnitLikeTy (consBlockCtors p.nP ctorsAs cS₁.env)
              (.const (keyOf t (ixAddr a)) us) = true)) := by
  intro cS₁ p ap ptr h h' cs a nl ty u blk npF i b cvT caps cvC nPc
    ev good ha hld hb _ hfew hfC hmemC
  exfalso
  have goodE : Core.Good ⟨E₀, (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)), t, lim⟩ cs := by
    simpa only [cS₁, liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim] using good
  have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
    Ingress.hashedBlockAt_of_get_ci_induct goodE ev ha hld hb
  have hfC' : (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)).find?
      (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc 0) := by
    simpa only [cS₁, liftScopedCtx, hcS_env] using hfC
  obtain ⟨hbA, hiD, hiC, hj0, _, hfieldsEq⟩ :=
    ctor_in_ctorsAs_pins_block hobsFam hsubFam hownerMid hownerEq hrecA hS hbound htwf hmembersA
      hb₀ hmemLt hread hpMembers hInd hCtors hbh hfC' hmemC
  have hfewA : Core.FewInductives ⟨E₀, (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)), t, lim⟩ A := by
    simpa only [cS₁, liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim, hbA] using hfew
  obtain ⟨ind, hmuts, hdataNil⟩ :=
    readsBlock_single_member_of_fewInductives hrecA hb₀ hS hread hfewA
  subst hdataNil
  have hiVal0 : ZMod.val i = 0 := by simp only [List.length_singleton] at hiD; omega
  obtain ⟨hidx0, hsz1⟩ :=
    induct_zeroIdx_oneCtor_of_get_ci hrecA hmuts goodE.1 goodE.2 ha ev hld hb hbA
  have hshape :=
    oneMember_ctor_return_tree_of_checkFamily hobsFam hsubFam hownerMid hownerEq
      hrecA hS hbound hmuts hsz1
  refine zeroField_oneMember_false hrecA hmuts hroute hidx0 hsz1 hshape ?_
  intro ct_raw hct0
  exact hfieldsEq ind ⟨#[.indc ind], hmuts, by rw [hiVal0]; rfl⟩ ct_raw hct0

/-- **Stage 2 `hetaIota` discharge**: on a modeled block (`Route.blockRoute E₀ A = some true`),
the `hetaIota` residual obligation of `ordinaryNewLoads2_discharge` / `OrdinaryStageResidual`
is vacuously satisfied (`False.elim`). -/
theorem hetaIota_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec bFam : ByteAddr} {ptrBlk rcBlk ptrFam locator rFam : SV}
    {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    (hcS_E : cS.E = E₀) (hcS_t : cS.t = t) (hcS_env : cS.env = env) (hcS_lim : cS.lim = lim)
    (hallowGetCI : ∀ ap h, cS.allowedTop "Ingress::get_ci" [ap] h)
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hmemLt : (m0 :: dataRest).length < UInt64.size)
    (hroute : Route.blockRoute E₀ A = some true)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hlf₁ : Core.ScopedLoadFacts (liftScopedCtx cS (consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env))) :
    let cS₁ := liftScopedCtx cS (consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env)
    let p := p₀.complete p₁
    ∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
      ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 →
      Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs1 →
      Bytes.RepAddressRef addrTy h1 pa pp →
      loadValue h2 ptr = .ok (.construct Core.kciEnum "Induct"
        [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h2 b blk →
      (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (ixAddr pa)) = some (.indInfo cvT caps) →
      (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
        some (.ctorInfo cvc cnP cnF) →
      (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
        ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧
        Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
      (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
        ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧
        Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
      Core.piSortAt (ZMod.val m) (Core.posOf cvT.levelParams cvT.type) = some l →
      (Level.subst (List.range us.length) us l).isNeverZero = true →
      (∃ cs' ∈ ctorsAs, (cvc, cnF) ∈ cs') →
      (caps.eta = true ∧
        caps.etaCtor = some (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧
        caps.etaFields = cnF ∧ caps.etaParams = cnP ∧ cnP = ZMod.val m ∧
        cvc.levelParams = cvT.levelParams) ∧
        Core.EtaUseFacts (consBlockCtors p.nP ctorsAs cS₁.env) (keyOf t (ixAddr pa))
          (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF := by
  intro cS₁ p pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l
    ev1 good1 hpa hld1 hb1 _ hfC hmul hrec _ _ hmemC
  exfalso
  have good1E : Core.Good ⟨E₀, (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)), t, lim⟩ cs1 := by
    simpa only [cS₁, liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim] using good1
  have hbh : Core.HashedBlockAt E₀ (ixAddr b) :=
    Ingress.hashedBlockAt_of_get_ci_induct good1E ev1 hpa hld1 hb1
  have hfC' : (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)).find?
      (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvc cnP cnF) := by
    simpa only [cS₁, liftScopedCtx, hcS_env] using hfC
  obtain ⟨hbA, hiD, _, _, _, _⟩ :=
    ctor_in_ctorsAs_pins_block hobsFam hsubFam hownerMid hownerEq hrecA hS hbound htwf hmembersA
      hb₀ hmemLt hread hpMembers hInd hCtors hbh hfC' hmemC
  obtain ⟨bq, h3, h4, cs3, evM, good3, hb3⟩ := hmul
  have good3E : Core.Good ⟨E₀, (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)), t, lim⟩ cs3 := by
    simpa only [cS₁, liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim] using good3
  have hfew := fewInductives_of_block_is_multi_zero hS.decoded evM good3E hb3
  rw [hbA] at hfew
  obtain ⟨ind, hmuts, hdataNil⟩ :=
    readsBlock_single_member_of_fewInductives hrecA hb₀ hS hread hfew
  subst hdataNil
  have hiVal0 : ZMod.val i = 0 := by simp only [List.length_singleton] at hiD; omega
  obtain ⟨hidx0, hsz1⟩ :=
    induct_zeroIdx_oneCtor_of_get_ci hrecA hmuts good1E.1 good1E.2 hpa ev1 hld1 hb1 hbA
  have hresPa : cS₁.κ (ixAddr pa) ≠ unresolvedKey := by
    rw [cS₁.κ_eq]; exact Core.Resolved.ne
  have good1₁ : Core.Good cS₁.toCtx cs1 := ⟨good1.1, good1.2⟩
  obtain ⟨cm, b'', i'', hcmAt, hbRep'', hiEq'', hcmInfo⟩ :=
    hlf₁.inductRecord pp ptr h1 h2 cs1 pa nl ty (.field m) (.field 0) (.field 1) u blk (.field i)
      ev1 (hallowGetCI pp h1) hresPa good1₁ hpa hld1
  have hb''Eq : b'' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hbRep'' hb1
  have hi''Eq : i'' = i := Aiur.Value.field.inj hiEq''.symm
  subst hb''Eq hi''Eq
  have hcmRec : recordOf E₀ (ixAddr pa) = some cm := by
    have h1 : Ix.Cert.recordAt E₀ (ixAddr pa) = some cm := by
      simpa only [cS₁, liftScopedCtx, hcS_E] using hcmAt
    exact (hS.recordOf_eq_recordAt (ixAddr pa)).trans h1
  have hcmInfo0 : cm.info = .iPrj ⟨(0 : Nat).toUInt64, A⟩ := by
    rw [hcmInfo, hiVal0, hbA]
  have hproj0 : recordOf E₀ (Core.iprjAddr A 0) = some (memberProjection A 0 (.indc ind)) :=
    (hmembersA #[.indc ind] hmuts 0 (.indc ind) rfl).1
  have hshape :=
    oneMember_ctor_return_tree_of_checkFamily hobsFam hsubFam hownerMid hownerEq
      hrecA hS hbound hmuts hsz1
  obtain ⟨sp, v, h5, h6, cs5, evR, hneR, good5, hpa5⟩ := hrec
  have good5E : Core.Good ⟨E₀, (consBlockCtors p.nP ctorsAs (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)), t, lim⟩ cs5 := by
    simpa only [cS₁, liftScopedCtx, hcS_E, hcS_t, hcS_env, hcS_lim] using good5
  exact struct_is_rec_one_of_good hS.decoded hrecA hmuts hproj0 hroute hidx0 hsz1 hshape
    evR hneR good5E.1 good5E.2 hpa5 hcmRec hcmInfo0

/-! ## Section 5: Scoped `TableKeyed` `ScopedLoadFacts` lift under `noBlockProjScopedCtx` -/

/-- Scoped analogue of `NewLoads` carrying `c.allowedTop` on `projTables` and `CoreGood` on
`getCprj` / `getIprj`, enabling `ScopedLoadFacts` lifting under arbitrary `c.allowed` predicates
such as `noBlockProjScopedCtx` without requiring `∀ cl, c.allowed cl`. -/
structure ScopedNewLoads (c : Core.ScopedCtx) (added : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr → (∃ cn ∈ added, cn.name = Core.keyOf c.t (ixAddr a)) →
      ∃ ci, c.env.find? (c.κ (ixAddr a)) = some ci ∧ CIPtrRep c.κ h' ptr ci
  getCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
    c.allowedTop "Ingress::get_ci_cprj" [bp, .field i, .field j] h →
    FamNew c added (ixAddr b) (ZMod.val i) → CoreGood c cs →
    Bytes.RepAddressRef addrTy h b bp →
      (∃ ci₀, CIPtrRep c.κ h' ptr ci₀) ∧
      ∀ cv nP nF, c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j))) =
          some (.ctorInfo cv nP nF) → CIPtrRep c.κ h' ptr (.ctorInfo cv nP nF)
  getIprj : ∀ (bp ptr : SourceValue F) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
    c.allowedTop "Ingress::get_ci_iprj" [bp, .field i] h →
    FamNew c added (ixAddr b) (ZMod.val i) → CoreGood c cs →
    Bytes.RepAddressRef addrTy h b bp →
      ∃ ci, c.env.find? (c.κ (iprjAddr (ixAddr b) (ZMod.val i))) = some ci ∧ CIPtrRep c.κ h' ptr ci
  inductRecord : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = Core.keyOf c.t (ixAddr a)) → Good c.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩
  projTables : ∀ (bp ip ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs →
    c.allowedTop "KernelModeled::proj_ctor" [bp, ip] h → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    FamNew c added (ixAddr b) (ZMod.val i) →
    ProjPermitted c.κ (iprjAddr (ixAddr b) (ZMod.val i)) →
    (∃ ci, c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some ci ∧
      CIPtrRep c.κ h' ptr ci) ∧
    ∀ (sap sptr nl ty np u blk : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F))
      (s : Bytes.Address),
    ObsFn W "Ingress::get_ci" [sap] h1 sptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 s sap →
    loadValue h2 sptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      (cvC.type.stripPis 1).isSome = true →
      ∃ tbl : ProjTable .anon,
        c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
          some (.projInfo tbl) ∧
        tbl.structName = c.κ (iprjAddr (ixAddr b) (ZMod.val i)) ∧
        tbl.ctor = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
        tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
        (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
          xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
        (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
          TowerHead c.env (tbl.entry f)) ∧
        structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
        (∃ sorts : List Level, sorts.length = nF ∧
          tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
        ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
          ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  projTablesAt : ∀ (bp sap ptr nl ty np u blk : SourceValue F) (h h' h1 h2 : Heap F)
      (cs cs1 : List (Call F)) (b s : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
    c.allowedTop "KernelModeled::proj_allowed_at" [bp, .field i] h → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp →
    ObsFn W "Ingress::get_ci" [sap] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 s sap →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      ConstantInfo.ctorInfo cvC nP nF ∈ added → 0 < nF →
      ∃ tbl : ProjTable .anon,
        c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
          some (.projInfo tbl) ∧
        tbl.structName = c.κ (iprjAddr (ixAddr b) (ZMod.val i)) ∧
        tbl.ctor = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) ∧ tbl.numParams = nP ∧
        tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
        (∀ cb xs ind, Ix.Cert.recordAt c.E (ixAddr b) = some cb → cb.info = .muts xs →
          xs[ZMod.val i]? = some (.indc ind) → nP = ind.params.toNat) ∧
        (∀ f, f < nF → c.env.findProj? tbl.structName f = some (tbl.entry f) ∧
          TowerHead c.env (tbl.entry f)) ∧
        structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
        (∃ sorts : List Level, sorts.length = nF ∧
          tbl.guards = structProjGuards cvC.type nP nF sorts) ∧
        ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
          ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf tbl.structSort
  unitLike : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon)
      (cvC : ConstantVal .anon) (nPc : Nat),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs → Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) →
    FewInductives c.toCtx (ixAddr b) →
    c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc 0) →
    (ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvC nPc 0 ∈ added) →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  unitLikeRaw : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon),
    ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
    Good c.toCtx cs → Bytes.RepAddressRef addrTy h a ap →
    loadValue h' ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    c.env.find? (c.κ (ixAddr a)) = some (.indInfo cvT caps) →
    ConstantInfo.indInfo cvT caps ∈ added → FewInductives c.toCtx (ixAddr b) →
    ZeroFieldCtorLoad c b i → NonrecursiveLoad c a →
    caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
      (reservedBasisNames.contains (c.κ (ixAddr a)) = false ∨
        (ZMod.val p = 0 ∧ ∀ us, isUnitLikeTy c.env (.const (c.κ (ixAddr a)) us) = true))
  eta : ∀ (ac b sa : Bytes.Address) (i : F) (j : Nat) (cvc cvT : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel)
      (bp ptr nl ty np u blk idx : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F)),
    c.env.find? (c.κ (ixAddr ac)) = some (.ctorInfo cvc cnP cnF) →
    cvc.name = c.κ (cprjAddr (ixAddr b) (ZMod.val i) j) → 0 < cnF →
    ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 b bp →
    loadValue h2 ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, .field 0, .field 1, u, blk, idx]) →
    c.env.find? (c.κ (iprjAddr (ixAddr b) (ZMod.val i))) = some (.indInfo cvT caps) →
    (∃ (bq : SourceValue F) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_modeled" [bq] h3 (.field 0) h4 cs3 ∧ Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    piSortAt cnP (posOf cvT.levelParams cvT.type) = some l →
    (¬ ∀ φ, Level.eval φ (Level.subst (List.range us.length) us l) = 0) →
    (∃ (sp v : SourceValue F) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 sa sp) →
    ixAddr sa = iprjAddr (ixAddr b) (ZMod.val i) →
    (ConstantInfo.ctorInfo cvc cnP cnF ∈ added ∨ ConstantInfo.indInfo cvT caps ∈ added) →
    (caps.eta = true ∧ caps.etaCtor = some (c.κ (ixAddr ac)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cvc.levelParams = cvT.levelParams) ∧
      EtaUseFacts c.env (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))
      (c.κ (ixAddr ac)) cvT caps cnP cnF
  etaIota : ∀ (pp ptr nl ty u blk : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
    ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 → Good c.toCtx cs1 →
    Bytes.RepAddressRef addrTy h1 pa pp →
    loadValue h2 ptr = .ok (.construct kciEnum "Induct"
      [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h2 b blk →
    c.env.find? (c.κ (ixAddr pa)) = some (.indInfo cvT caps) →
    c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvc cnP cnF) →
    (∃ (bq : SourceValue F) (h3 h4 : Heap F) (cs3 : List (Call F)),
      ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧ Good c.toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
    (∃ (sp v : SourceValue F) (h5 h6 : Heap F) (cs5 : List (Call F)),
      ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧ Good c.toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
    piSortAt (ZMod.val m) (posOf cvT.levelParams cvT.type) = some l →
    (Level.subst (List.range us.length) us l).isNeverZero = true →
    (ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvc cnP cnF ∈ added) →
    (caps.eta = true ∧
      caps.etaCtor = some (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧ caps.etaFields = cnF ∧
      caps.etaParams = cnP ∧ cnP = ZMod.val m ∧ cvc.levelParams = cvT.levelParams) ∧
      EtaUseFacts c.env (c.κ (ixAddr pa))
      (c.κ (cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF
  inductBlock : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SourceValue F) (i : F),
    ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = Core.keyOf c.t (ixAddr a)) → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h a addr →
    loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)
  projCtorTele : ∀ (bp ip ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
    ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs → Good c.toCtx cs →
    Bytes.RepAddressRef addrTy h b bp → ip = .field i →
    ∀ (j : Nat) (cvC : ConstantVal .anon) (nP nF : Nat) (tbl : ProjTable .anon),
      c.env.find? (c.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF) →
      c.env.find? (projTableName (c.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
        some (.projInfo tbl) →
      (ConstantInfo.ctorInfo cvC nP nF ∈ added ∨ ConstantInfo.projInfo tbl ∈ added) →
      Expr.ctorTeleOk cvC.type (nP + nF) = true
  projFire : ∀ (k : KKey) (tbl : ProjTable .anon),
    ConstantInfo.projInfo tbl ∈ added →
    c.env.find? (projTableName k) = some (.projInfo tbl) →
    Level.isEquiv tbl.structSort .zero = some true →
    ∃ (kc : KKey) (cvC : ConstantVal .anon) (nP nF : Nat),
      c.env.find? kc = some (.ctorInfo cvC nP nF) ∧ ProjTableFires c.t c.E k tbl kc cvC
  ctorIndRes : ∀ (b : _root_.Address) (i j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
    HashedBlockAt c.E b →
    c.env.find? (c.κ (cprjAddr b i j)) = some (.ctorInfo cv nP nF) →
    ConstantInfo.ctorInfo cv nP nF ∈ added → c.κ (iprjAddr b i) ≠ unresolvedKey

private theorem find?_append_cases_s12 {env : Env .anon} {added : List (ConstantInfo .anon)}
    {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : (⟨added ++ env.consts⟩ : Env .anon).find? k = some ci) :
    ci ∈ added ∨ env.find? k = some ci := by
  unfold Env.find? at hf
  rw [List.find?_append] at hf
  cases h1 : added.find? (·.name == k) with
  | some x =>
    rw [h1] at hf
    have heq : x = ci := Option.some.inj hf
    subst heq
    exact Or.inl (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at hf
    exact Or.inr hf

/-- Lift `Core.ScopedLoadFacts` across `env' = ⟨added ++ cS.env.consts⟩` for any `TableKeyed`
`ScopedCtx`, preserving `cS.allowed` and passing `cS.allowedTop` to `ScopedNewLoads.projTables`
and `CoreGood` to `ScopedNewLoads.getCprj` / `getIprj`. -/
theorem scopedLoadFacts_lift_tableKeyed_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {added : List (ConstantInfo .anon)}
    (hlf : Core.ScopedLoadFacts cS)
    (hext : EnvExt cS.env ⟨added ++ cS.env.consts⟩)
    (heta : EtaStable cS.env)
    (hnew : ScopedNewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added) :
    Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) := by
  let env' : Env .anon := ⟨added ++ cS.env.consts⟩
  let cS' : Core.ScopedCtx := liftScopedCtx cS env'
  have hκtab : cS.κ = Core.keyOf cS.t := cS.κ_eq
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      env'.find? (cS'.κ x) = some y → y ∉ added → cS.env.find? (cS.κ x) = some y := by
    intro x y hf hne
    rcases find?_append_cases_s12 hf with hm | ho
    · exact absurd hm hne
    · exact ho
  have fam : ∀ {b : _root_.Address} {i : Nat},
      cS'.FamAt b i → cS.FamAt b i ∨ FamNew cS' added b i := by
    intro b i hfam
    rcases hfam with ⟨cv, caps, hf⟩ | ⟨j, cv, nP, nF, hf⟩
    · by_cases hm : ConstantInfo.indInfo cv caps ∈ added
      · exact Or.inr (Or.inl ⟨cv, caps, hf, hm⟩)
      · exact Or.inl (Or.inl ⟨cv, caps, old hf hm⟩)
    · by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
      · exact Or.inr (Or.inr ⟨j, cv, nP, nF, hf, hm⟩)
      · exact Or.inl (Or.inr ⟨j, cv, nP, nF, old hf hm⟩)
  have goodOld : ∀ {cs : List (Call F)}, CoreGood cS' cs → CoreGood cS cs :=
    fun g => ⟨g.noCollision, g.bounded, g.allAllowed⟩
  refine {
    getCI := by
      intro addr ptr h h' cs a ev hal _ good ha
      by_cases hhit : ∃ cn ∈ added, cn.name = Core.keyOf cS.t (ixAddr a)
      · exact hnew.getCI addr ptr h h' cs a ev good.raw ha hhit
      · obtain ⟨ci, hf, hrep⟩ := hlf.getCI addr ptr h h' cs a ev hal
          (by rw [hκtab]; exact Core.Resolved.ne) (goodOld good) ha
        exact ⟨ci, hext.find hf, hrep⟩
    getCprj := by
      intro bp ptr i j h h' cs b ev hal hfam good hb
      rcases fam hfam with hold | hn
      · obtain ⟨h0, hall⟩ := hlf.getCprj bp ptr i j h h' cs b ev hal hold (goodOld good) hb
        refine ⟨h0, fun cv nP nF hf => ?_⟩
        by_cases hm : ConstantInfo.ctorInfo cv nP nF ∈ added
        · exact (hnew.getCprj bp ptr i j h h' cs b ev hal
            (Or.inr ⟨_, cv, nP, nF, hf, hm⟩) good hb).2 cv nP nF hf
        · exact hall cv nP nF (old hf hm)
      · exact hnew.getCprj bp ptr i j h h' cs b ev hal hn good hb
    getIprj := by
      intro bp ptr i h h' cs b ev hal hfam good hb
      rcases fam hfam with hold | hn
      · obtain ⟨ci, hf, hrep⟩ := hlf.getIprj bp ptr i h h' cs b ev hal hold (goodOld good) hb
        exact ⟨ci, hext.find hf, hrep⟩
      · exact hnew.getIprj bp ptr i h h' cs b ev hal hn good hb
    indRecord := hlf.indRecord
    inductRecord := by
      intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hal _ good ha hld
      by_cases hhit : ∃ cn ∈ added, cn.name = Core.keyOf cS.t (ixAddr a)
      · exact hnew.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev hhit good ha hld
      · exact hlf.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev hal
          (by rw [hκtab]; exact Core.Resolved.ne) good ha hld
    projTables := by
      intro bp ip ptr h h' cs b i ev hal good hb hip hfam hperm
      rcases fam hfam with hold | hn
      · obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
          hlf.projTables bp ip ptr h h' cs b i ev hal good hb hip hold
            (cS.projPermitted_of_tableKeyed _)
        refine ⟨⟨ci, hext.find hf, hrep⟩, ?_⟩
        intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
        by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
        · exact (hnew.projTables bp ip ptr h h' cs b i ev hal good hb hip
            (Or.inr ⟨j, cvC, nP, nF, hctor', hm⟩) hperm).2 sap sptr nl ty np u blk h1 h2 cs1 s
            evS gS hsS hldS hbS j cvC nP nF hctor' hbind
        · obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
            htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF
              (old hctor' hm) hbind
          refine ⟨tbl, hext.find ht1, ht2, ht3, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
          intro f hf'
          obtain ⟨hp, hth⟩ := ht8 f hf'
          exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      · exact hnew.projTables bp ip ptr h h' cs b i ev hal good hb hip hn hperm
    projTablesAt := by
      intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb hperm evG hgG hs hld hblk
        j cvC nP nF hctor' hnF
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added
      · exact hnew.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb
          evG hgG hs hld hblk j cvC nP nF hctor' hm hnF
      · obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          hlf.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hall hgM hb hperm evG hgG
            hs hld hblk j cvC nP nF (old hctor' hm) hnF
        refine ⟨tbl, hext.find ht1, ht2, ht3, ht4, ht5, ht6, ht7, ?_, ht9, ht10, ht11⟩
        intro f hf'
        obtain ⟨hp, hth⟩ := ht8 f hf'
        exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
    unitLike := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvC nPc 0 ∈ added
      · exact hnew.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb
          hfT hfew hfC hm
      · have hT₁ := old hfT (fun e => hm (Or.inl e))
        have hC₁ := old hfC (fun e => hm (Or.inr e))
        obtain ⟨hu1, hu2, hres⟩ :=
          hlf.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb
            hT₁ hfew hC₁
        refine ⟨hu1, hu2, ?_⟩
        rcases hres with hnr | ⟨hp0, hult⟩
        · exact Or.inl hnr
        · exact Or.inr ⟨hp0, fun us => by
            have h1 := hult us
            unfold isUnitLikeTy at h1 ⊢
            dsimp only [liftScopedCtx] at h1 ⊢
            simp only [Bool.and_eq_true] at h1 ⊢
            refine ⟨⟨h1.1.1, ?_⟩, ?_⟩
            · cases hp1 : cS.env.find? punitName with
              | none => rw [hp1] at h1; cases h1.1.2
              | some ci =>
                rw [hp1] at h1
                rw [hext.find hp1]
                exact h1.1.2
            · cases hp2 : cS.env.find? punitRecName with
              | none => rw [hp2] at h1; cases h1.2
              | some ci =>
                rw [hp2] at h1
                rw [hext.find hp2]
                exact h1.2⟩
    unitLikeRaw := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev hal _ good ha hld hb hfT hfew hz hnrec
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb hfT
          hm hfew hz hnrec
      · have hT₁ := old hfT hm
        obtain ⟨hu1, hu2, hres⟩ :=
          hlf.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps ev hal
            (by rw [hκtab]; exact Core.Resolved.ne) good ha hld hb hT₁ hfew
            ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, hz.allowed,
              hz.good, hz.blockRep, hz.zeroFields⟩
            ⟨hnrec.ap, hnrec.before, hnrec.after, hnrec.calls, hnrec.observed, hnrec.allowed,
              hnrec.good, hnrec.parentRep⟩
        refine ⟨hu1, hu2, ?_⟩
        rcases hres with hnr | ⟨hp0, hult⟩
        · exact Or.inl hnr
        · exact Or.inr ⟨hp0, fun us => by
            have h1 := hult us
            unfold isUnitLikeTy at h1 ⊢
            dsimp only [liftScopedCtx] at h1 ⊢
            simp only [Bool.and_eq_true] at h1 ⊢
            refine ⟨⟨h1.1.1, ?_⟩, ?_⟩
            · cases hp1 : cS.env.find? punitName with
              | none => rw [hp1] at h1; cases h1.1.2
              | some ci =>
                rw [hp1] at h1
                rw [hext.find hp1]
                exact h1.1.2
            · cases hp2 : cS.env.find? punitRecName with
              | none => rw [hp2] at h1; cases h1.2
              | some ci =>
                rw [hp2] at h1
                rw [hext.find hp2]
                exact h1.2⟩
    eta := by
      intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
        hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
      by_cases hm : ConstantInfo.ctorInfo cvc cnP cnF ∈ added ∨ ConstantInfo.indInfo cvT caps ∈ added
      · exact hnew.eta ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa hm
      · have hC₁ := old hfC (fun e => hm (Or.inl e))
        have hT₁ := old hfT (fun e => hm (Or.inr e))
        obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ :=
          hlf.eta ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
            hC₁ hnm hpos ev good hb hld hT₁ hmod hsort hnz hrec hsa
        refine ⟨⟨he1, he2, he3, he4, he5⟩, ?_⟩
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
    etaIota := by
      intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb
        hfT hfC hmul hrec hsort hnz
      by_cases hm : ConstantInfo.indInfo cvT caps ∈ added ∨ ConstantInfo.ctorInfo cvc cnP cnF ∈ added
      · exact hnew.etaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev
          good hpa hld hb hfT hfC hmul hrec hsort hnz hm
      · have hT₁ := old hfT (fun e => hm (Or.inl e))
        have hC₁ := old hfC (fun e => hm (Or.inr e))
        obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ :=
          hlf.etaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa
            hld hb hT₁ hC₁ hmul hrec hsort hnz
        refine ⟨⟨he1, he2, he3, he4, he5, he6⟩, ?_⟩
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
    recordShape := hlf.recordShape
    inductBlock := by
      intro addr ptr h h' cs a b nl ty np ni nc u blk i ev hal _ good ha hld hblk
      by_cases hhit : ∃ cn ∈ added, cn.name = Core.keyOf cS.t (ixAddr a)
      · exact hnew.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev hhit good ha hld hblk
      · exact hlf.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev hal
          (by rw [hκtab]; exact Core.Resolved.ne) good ha hld hblk
    projCtorTele := by
      intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
      by_cases hm : ConstantInfo.ctorInfo cvC nP nF ∈ added ∨ ConstantInfo.projInfo tbl ∈ added
      · exact hnew.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl hm
      · have hc₁ := old hctor' (fun e => hm (Or.inl e))
        have htbl₁ : cS.env.find? (projTableName (cS.κ (iprjAddr (ixAddr b) (ZMod.val i)))) =
            some (.projInfo tbl) := by
          rcases find?_append_cases_s12 htbl with hm' | ho
          · exact absurd hm' (fun e => hm (Or.inr e))
          · exact ho
        exact hlf.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ htbl₁
    projFire := by
      refine hlf.projFire.step (fun _ _ hf => hext.find hf) (fun k tbl htbl hprop => ?_)
      by_cases hm : ConstantInfo.projInfo tbl ∈ added
      · exact Or.inr (hnew.projFire k tbl hm htbl hprop)
      · rcases find?_append_cases_s12 htbl with hm' | ho
        · exact absurd hm' hm
        · exact Or.inl ho
    canonical := hlf.canonical
    storedRes := fun a _ _ => by dsimp only [liftScopedCtx]; rw [hκtab]; exact Core.Resolved.ne
    findRes := fun a _ _ => by dsimp only [liftScopedCtx]; rw [hκtab]; exact Core.Resolved.ne
    ctorIndRes := fun b i _ _ _ _ _ _ => by dsimp only [liftScopedCtx]; rw [hκtab]; exact Core.Resolved.ne
    ctorIndPerm := fun a _ _ _ _ _ _ _ _ _ _ _ _ _ => cS.projPermitted_of_tableKeyed a
    roleRes := fun r a _ _ _ => by dsimp only [liftScopedCtx]; rw [hκtab]; exact Core.Resolved.ne }

/-- **Combined Stage 1 & Stage 2 residual closure**: given an observed `KernelModeled::check_family`
call with `Route.blockRoute E₀ A = some true` (discharged at top level by
`blockRoute_true_of_famCallsModeled_gate`), discharges all Stage 1 & Stage 2 `NewLoads` residual
obligations:
- `hheld` (`.iPrj` integrity for every hashed block),
- `hheldC` (`.cPrj` integrity for every hashed block),
- `hmodeled` (`block_is_modeled ≠ 0` at `b₀`),
- `hnoProjAllowed` & `hnoProjCtor` under `noBlockProjScopedCtx`,
- narrowed Stage 1 `hnonRec`,
- Stage 2 `hunitLike`, and
- Stage 2 `hetaIota`. -/
theorem ordinaryStage12_residual_closure
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec bFam : ByteAddr} {ptrBlk rcBlk ptrFam locator rFam : SV}
    {hMid hFamEnd : Heap F} {csFam : List (Call F)}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (hobsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrFam, locator] hMid rFam hFamEnd csFam)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerMid : Bytes.RepAddressRef addrTy hMid bFam ptrFam)
    (hownerEq : ixAddr bFam = A)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hmemLt : (m0 :: dataRest).length < UInt64.size)
    (hroute : Route.blockRoute E₀ A = some true)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    let cS : Core.ScopedCtx := noBlockProjScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) b₀
    -- 1. `hheld`
    (∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩) ∧
    -- 2. `hheldC`
    (∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i j : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.cprjAddr b i j) = some cm →
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, b⟩) ∧
    -- 3. `hmodeled`
    (∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False) ∧
    -- 4. `hnoProjAllowed` (for `noBlockProjScopedCtx` and any lifted env)
    (∀ (env' : Env .anon) (bp : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      (liftScopedCtx cS env').allowedTop "KernelModeled::proj_allowed_at" [bp, .field i] h →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False) ∧
    -- 5. Narrowed Stage 1 `hnonRec`
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon) (cvTas : List (ConstantVal .anon)),
      let isRec := blockRawRec p₀
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ →
      p₀.members = (m0 :: dataRest).map Member.shape →
      ∀ (hcvLen : cvTas.length = p₁.members.length)
        (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length)
        (ct : ConstantVal .anon × Nat),
        ixAddr a = Core.iprjAddr (ixAddr b₀) j →
        Core.FewInductives (liftScopedCtx cS env₁).toCtx (ixAddr b₀) →
        (p₁.members[j]'(hcvLen ▸ hj)).nIdx = 0 →
        (p₁.members[j]'(hcvLen ▸ hj)).ctors = [ct] →
        ct.2 = 0 →
        Core.NonrecursiveLoad (liftScopedCtx cS env₁) a →
        isRec = false) ∧
    -- 6. Stage 2 `hunitLike` & `hetaIota`
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
        (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
        (sortsss : List (List (List Level))),
      let isRec := blockRawRec p₀
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      let cS₁ := liftScopedCtx cS env₁
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      p₀.members = (m0 :: dataRest).map Member.shape →
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ →
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
      Core.ScopedLoadFacts cS₁ →
      (∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
        (a : Bytes.Address) (nl ty u blk : SV) (npF i : F) (b : Bytes.Address)
        (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
        ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
        Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs →
        Bytes.RepAddressRef addrTy h a ap →
        loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h' b blk →
        env_ctors.find? (keyOf t (ixAddr a)) = some (.indInfo cvT caps) →
        Core.FewInductives (liftScopedCtx cS₁ env_ctors).toCtx (ixAddr b) →
        env_ctors.find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvC nPc 0) →
        (∃ cs' ∈ ctorsAs, (cvC, 0) ∈ cs') →
        caps.unitlike = true ∧ caps.unitParams = ZMod.val npF ∧
          (reservedBasisNames.contains (keyOf t (ixAddr a)) = false ∨
            (ZMod.val npF = 0 ∧ ∀ us,
              isUnitLikeTy env_ctors (.const (keyOf t (ixAddr a)) us) = true))) ∧
      (∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
        (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
        (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
        ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 →
        Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs1 →
        Bytes.RepAddressRef addrTy h1 pa pp →
        loadValue h2 ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h2 b blk →
        env_ctors.find? (keyOf t (ixAddr pa)) = some (.indInfo cvT caps) →
        env_ctors.find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvc cnP cnF) →
        (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
          ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧
          Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs3 ∧
          Bytes.RepAddressRef addrTy h3 b bq) →
        (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
          ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧
          Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs5 ∧
          Bytes.RepAddressRef addrTy h5 pa sp) →
        Core.piSortAt (ZMod.val m) (Core.posOf cvT.levelParams cvT.type) = some l →
        (Level.subst (List.range us.length) us l).isNeverZero = true →
        (∃ cs' ∈ ctorsAs, (cvc, cnF) ∈ cs') →
        (caps.eta = true ∧
          caps.etaCtor = some (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧
          caps.etaFields = cnF ∧ caps.etaParams = cnP ∧ cnP = ZMod.val m ∧
          cvc.levelParams = cvT.levelParams) ∧
          Core.EtaUseFacts env_ctors (keyOf t (ixAddr pa))
            (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF)) := by
  refine ⟨hheld_of_runStore hS, hheldC_of_runStore hS,
    hmodeled_of_blockRoute_true (hb₀.symm ▸ hroute),
    fun env' bp h h' cs b i ev hall hb hbEq =>
      hnoProjAllowed_noBlockProjScopedCtx ev hall hb hbEq,
    fun p₀ p₁ cvTas hInd hpMembers hcvLen =>
      hnonRec_narrow_discharge rfl rfl rfl rfl hobsFam hsubFam hownerMid hownerEq hrecA hS hbound
        hb₀ hroute hread hInd hpMembers hcvLen,
    fun p₀ p₁ cvTas ctorsAs sortsss hpMembers hInd hCtors hlf₁ =>
      ⟨hunitLike_discharge rfl rfl rfl rfl hobsFam hsubFam hownerMid hownerEq hrecA hS hbound
          htwf hmembersA hb₀ hmemLt hroute hread hpMembers hInd hCtors,
       hetaIota_discharge rfl rfl rfl rfl
          (fun ap h => ⟨trivial, ⟨fun h1 => by simp at h1, fun h2 => by simp at h2⟩⟩)
          hobsFam hsubFam hownerMid hownerEq hrecA hS hbound htwf hmembersA hb₀ hmemLt hroute
          hread hpMembers hInd hCtors hlf₁⟩⟩

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.hheld_of_runStore
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hheldC_of_runStore
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.canonicalHashCoverage_of_hashedRecordsStored
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockRoute_true_of_modeledObs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hmodeled_of_modeledAt
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hmodeled_of_blockRoute_true
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeledAt_of_modeledObs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hmodeled_of_modeledObs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeledObs_of_famCallsModeled_gate
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockRoute_true_of_famCallsModeled_gate
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hmodeled_of_famCallsModeled_gate
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.coreGood_noBlockProjScopedCtx
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFacts_noBlockProjScopedCtx
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedCoreFacts_noBlockProjScopedCtx
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hnoProjAllowed_noBlockProjScopedCtx
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hnoProjCtor_noBlockProjScopedCtx
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oneMember_ctor_return_tree_of_checkFamily
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zeroField_oneMember_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.struct_is_rec_one_of_good
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fewInductives_of_block_is_multi_zero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hnonRec_narrow_discharge
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hunitLike_discharge
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hetaIota_discharge
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedLoadFacts_lift_tableKeyed_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage12_residual_closure
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
