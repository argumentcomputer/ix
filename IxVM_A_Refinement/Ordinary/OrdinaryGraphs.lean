import IxVM_A_Refinement.Ordinary.OrdinaryGroupSteps
import IxVM_A_Refinement.Binding.ReadsLocal
import IxVM_A_Refinement.Ordinary.BridgeRecs
import IxVM_A_Refinement.Ordinary.RecsGeneratorEq
import IxVM_A_Refinement.Decl.LateWrapRel
import IxVM_A_Refinement.Ordinary.OrdinaryTwinStep

/-! # Graph and Twin-Recursor Obligations for Ordinary Refinement (`OrdinaryGraphs`)

Provides the model-free, channel-7-free graph, group-closure-graph, and twin-recursor
infrastructure over `UniformEnvInv`:

1. **`CheckFamilyCallAt` & `ordinaryIsTwinOf`**: twin-recursor pairing directly from observed
   `KernelModeled::check_family` calls (covering both canonical modeled-block calls and standalone
   twin recursor checks), together with `ordinaryFam_spec`, `ordinaryTwin_spec`,
   `ordinary_noColl_of_ordinaryTop`, `ordinary_localCanonical_of_get_ci`, and
   `ordinary_famInj_of_iprj0`.
2. **Minimum-call rank descent (`obsFn_call_observed_lt`, `walkCallIn_owner`, `walkCallIn_usedRef`,
   `walkCallIn_of_check_family_refs`) & unconditional acyclicity**:
   - `ordinaryFamMin`: typing-half family selector choosing from `B`'s minimum-`cs.length`
     `run_check_transitive` call;
   - `ordinaryRankEdge_acyclic_min` & `ordinaryFamGraph_of_ordinaryTop_min`: acyclicity of
     `OrdinaryRankEdge` via strict `minWalkSize` monotonicity;
   - `groupEffSize` & `ordinaryGroupRankEdge_acyclic`: acyclicity of `OrdinaryGroupRankEdge` via
     strict `groupEffSize` monotonicity.
3. **`ordinaryGroupGraph_of_bindingRun`**: constructs `OrdinaryGroupGraph` and
   `OrdinaryGroupStepFacts` for each binding group `6 ≤ g < 80`, threading `opsOwn`,
   `levelsParams`, and `famModeled`.
4. **Scoped wrapper arity & permutation-generalized twin steps**:
   - `wrapperArity_of_observed_scoped`: lifts observed `Ingress::get_ci` +
     `KernelCheck::lam_first_arity` to `Ix.Kernel.Semantics.wrapperArity` under `ScopedLoadFacts`
     and `CoreGood`;
   - `OrdinaryTwinSlotObsPerm` & `ordinaryTwinStep_of_perm`: discharges `UniformTwinStep` via
     `OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots_perm` + `uniformEnvInv_of_twinRun`;
   - `ordinaryTwinStored_of_storedFams`: discharges `UniformUnitStep` for stored twins
     (`fam B = none`) directly from `StoredOrdinaryFamilies`.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx ixAddr)
open IxVM.Refinement.Core (BaseSeams.addr BaseSeams.addr_mono)
open IxVM.Refinement.KernelLevels (RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open IxVM.Refinement.StoreInhabit (basisStore basisRows)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: `CheckFamilyCallAt`, `ordinaryIsTwinOf`, and core ordinary-record helpers -/

/-- An observed `KernelModeled::check_family` call in `calls` at `(t, b, lim)` authenticating
recursor block `rb'` for inductive block `B`, with subcalls `cs ⊆ calls`. -/
def CheckFamilyCallAt (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (B rb' : _root_.Address) : Prop :=
  ∃ (rc block recBlock r : SV) (h h' : Heap F) (cs : List (Call F))
    (owner recAddr : ByteAddr) (c : Ixon.Constant),
    Claim.RCLimRep t b lim h rc ∧
    AddressRef h owner block ∧ ixAddr owner = B ∧
    AddressRef h recAddr recBlock ∧ ixAddr recAddr = rb' ∧
    (⟨"KernelModeled::check_family", [rc, block, recBlock], h⟩ : Call F) ∈ calls ∧
    ObsFn Obs.W "KernelModeled::check_family" [rc, block, recBlock] h r h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧
    recordOf E₀ rb' = some c

/-- Extracts a `CheckFamilyCallAt` directly from an observed `KernelModeled::check_modeled_block`
call in `calls` at `(t, b, lim)` over a run store with `HashedRecordsStored`. -/
theorem checkFamilyCallAt_of_checkModeledBlock {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {rc block out : SV} {h h' : Heap F} {cs_mb : List (Call F)} {owner : ByteAddr}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hrc : Claim.RCLimRep t b lim h rc)
    (hown : AddressRef h owner block)
    (ev_mb : ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out h' cs_mb)
    (hsub_mb : ∀ cl ∈ cs_mb, cl ∈ calls) :
    ∃ rb', CheckFamilyCallAt calls b t E₀ lim (ixAddr owner) rb' := by
  match Obs.«KernelModeled::check_modeled_block».obs ev_mb with
  | .run (v_duavfotk := loc') (m_dndliurh := mid') (cs53 := cs_fam)
      (ev_wnggyske := ev_loc) (ev55 := ev_fam) (hc80 := hcs_mb) .. =>
    obtain ⟨raw, hld_loc⟩ := locator_load ev_loc
    obtain ⟨before, after, recVal, _, hext_ld, ev_ld, hsub_ld⟩ := locator_read ev_fam
    obtain ⟨bytes, _, _, _, _, _, _, _, _, hproj, _⟩ :=
      Ingress.load_verified_constant_spec (Aiur.Generic.Refinement.Stream.loadValue_extend hext_ld hld_loc) ev_ld
    have hrecRef := Ingress.repAddressRef_of_load_digestV (locator_digest ev_loc hld_loc hproj)
    have hsub_fam : ∀ cl ∈ cs_fam, cl ∈ calls :=
      fun cl hcl => hsub_mb cl (by rw [hcs_mb]; simp [hcl])
    obtain ⟨-, bs', c', hsz', hh', hbl', hexact', -, -, -, -, -, -, -⟩ :=
      Ingress.load_verified_constant_decode_bounded
        (Bytes.repAddressRef_heapMono₂ Core.addrTy hext_ld hrecRef) ev_ld
    have hh'Calls : Hashed calls ⟨bs'.toArray⟩ :=
      Core.hashed_mono (fun cl hcl => hsub_fam cl (hsub_ld cl hcl)) hh'
    have hrecE : recordOf E₀ (ixAddr (Blake3.Pure.digest bytes)) = some c' := by
      change recordOf E₀ (Ingress.ixAddr (Blake3.Pure.digest bytes)) = some c'
      rw [← hbl']
      exact Claim.recordOf_of_hashed hH hh'Calls
        (by simpa [ByteArray.size] using hsz') hexact'
    refine ⟨ixAddr (Blake3.Pure.digest bytes), rc, block, loc', out, mid', h', cs_fam, owner,
      Blake3.Pure.digest bytes, c',
      hrc.mono ev_loc.heap_extends,
      Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hown, rfl,
      hrecRef, rfl, hsub_mb _ (by rw [hcs_mb]; simp), ev_fam, hsub_fam, hrecE⟩

/-- Concrete twin-recursor pairing relation: a recursor block `rb'` is a twin of inductive
block `B` when `B` is an inductive block with an observed `KernelModeled::check_family` call
authenticating `(B, rb')`. -/
def ordinaryIsTwinOf (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (_Top : _root_.Address → Prop)
    (_envT : Env .anon) (B rb' : _root_.Address) : Prop :=
  OrdinaryIndBlock E₀ B ∧ CheckFamilyCallAt calls b t E₀ lim B rb'

/-- Unpacks `ordinaryFam calls b t envT E₀ lim Top B = some rb`. -/
theorem ordinaryFam_spec {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop}
    {B rb : _root_.Address}
    (hfb : ordinaryFam calls b t envT E₀ lim Top B = some rb) :
    IsModeledUnit calls b t envT E₀ lim Top B ∧ ModeledCallAt calls b t E₀ lim Top B rb := by
  dsimp only [ordinaryFam] at hfb
  split at hfb
  · next hM =>
    have heq : Classical.choose hM.2.2.2 = rb := Option.some.inj hfb
    rw [← heq]
    exact ⟨hM, Classical.choose_spec hM.2.2.2⟩
  · cases hfb

/-- Unpacks `ordinaryTwin E₀ Top fam (ordinaryIsTwinOf ...) rb' = some B`. -/
theorem ordinaryTwin_spec {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop}
    {fam : _root_.Address → Option _root_.Address} {rb' B : _root_.Address}
    (htw : ordinaryTwin E₀ Top fam (ordinaryIsTwinOf calls b t E₀ lim Top envT) rb' = some B) :
    Top rb' ∧ Unclaimed fam rb' ∧
    (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
    ordinaryIsTwinOf calls b t E₀ lim Top envT B rb' := by
  dsimp only [ordinaryTwin] at htw
  split at htw
  · next hT =>
    have heq : Classical.choose hT.2.2.2 = B := Option.some.inj htw
    rw [← heq]
    exact ⟨hT.1, hT.2.1, hT.2.2.1, Classical.choose_spec hT.2.2.2⟩
  · cases htw

/-- When `twin rb' = some B` and `fam B = none`, if `B` is top-walked with a modeled-block call,
every constant address of `B` (if `B` is in Lean's logic) is already stored in `envT`. -/
theorem ordinaryTwin_stored_of_fam_none {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rb' B : _root_.Address} {cb : Ixon.Constant}
    (htw : ordinaryTwin E₀ Top (ordinaryFam calls b t envT E₀ lim Top)
      (ordinaryIsTwinOf calls b t E₀ lim Top envT) rb' = some B)
    (hnone : ordinaryFam calls b t envT E₀ lim Top B = none)
    (hTopB : Top B)
    (hCall : ∃ rb, ModeledCallAt calls b t E₀ lim Top B rb)
    (hcb : recordOf E₀ B = some cb) (hlog : InLogic cb) :
    ∀ x, ConstAddrOf B cb x → StoredAt t envT x := by
  intro x hx
  by_contra hns
  obtain ⟨_, _, _, hIndB, _⟩ := ordinaryTwin_spec htw
  have hMod : IsModeledUnit calls b t envT E₀ lim Top B :=
    ⟨hTopB, hIndB, ⟨cb, hcb, hlog, x, hx, hns⟩, hCall⟩
  dsimp only [ordinaryFam] at hnone
  rw [dite_eq_left hMod] at hnone
  cases hnone

/-- Every `OrdinaryTop` run is collision-free (`¬ HashConflict calls`). -/
theorem ordinary_noColl_of_ordinaryTop {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank) :
    ¬ HashConflict calls := by
  rintro ⟨x, y, hx, hy, hne, heq⟩
  exact hne (hOrd.1.runStore.hashed_inj hx hy heq)

/-- If two inductive blocks `B` and `B'` share the same 0-th inductive projection hash
`Core.iprjAddr B 0 = Core.iprjAddr B' 0` and both canonical `.iPrj 0` records were hashed in
a collision-free run, then `B = B'`. -/
theorem ordinary_famInj_of_iprj0 {calls : List (Call F)} {B B' : _root_.Address}
    (hnoColl : ¬ HashConflict calls)
    (hB : B.hash.size = 32) (hB' : B'.hash.size = 32)
    (hh1 : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩))
    (hh2 : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, B'⟩, #[], #[], #[], #[]⟩))
    (heq : Core.iprjAddr B 0 = Core.iprjAddr B' 0) :
    B = B' := by
  have hser :
      Ixon.serConstant ⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩ =
      Ixon.serConstant ⟨.iPrj ⟨0, B'⟩, #[], #[], #[], #[]⟩ := by
    by_contra hne
    exact hnoColl ⟨_, _, hh1, hh2, hne, heq⟩
  have hwf : ∀ (X : _root_.Address), X.hash.size = 32 →
      (⟨.iPrj ⟨0, X⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF := by
    intro X hX
    exact ⟨hX, by change 0 < UInt64.size; decide, by simp,
      by change 0 < UInt64.size; decide, by simp,
      by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
  have hde := congrArg Ixon.deConstantExact hser
  rw [Ixon.Verify.deConstantExact_serConstant _ (hwf B hB),
      Ixon.Verify.deConstantExact_serConstant _ (hwf B' hB')] at hde
  have hcEq := Except.ok.inj hde
  have hinfoEq := congrArg Ixon.Constant.info hcEq
  exact congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj hinfoEq)

/-- Any `LocalMember child B` projection record at `x` that was loaded via `Ingress::get_ci`
in a run with `RunStore` and `HashedRecordsStored` is a canonical constant address of `B`. -/
theorem ordinary_localCanonical_of_get_ci {calls : List (Call F)} {E₀ : Ixon.Env}
    {B x : _root_.Address} {child : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hchild : recordOf E₀ x = some child)
    (hloc : LocalMember child B)
    (hgetci : ∃ (ax : ByteAddr) (ptr r : SV) (h h' : Heap F) (cs : List (Call F)),
      AddressRef h ax ptr ∧ ixAddr ax = x ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci" [ptr] h r h' cs) :
    ∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x := by
  obtain ⟨ax, ptr, r, h, h', cs, hax, rfl, hsub, ev⟩ := hgetci
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hax ev
  have hcc : c' = child :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hchild)
      (Core.hashed_mono hsub hh) hba hx
  subst c'
  rcases hloc with ⟨⟨idx, blk⟩, hp, hblk⟩ | ⟨⟨idx, cidx, blk⟩, hp, hblk⟩
  · subst hblk
    have hproj : Assembly.IsProjInfo child.info := by rw [hp]; exact True.intro
    obtain ⟨hcanon, hab_eq⟩ := Claim.proj_canon hba hx htv hproj
    obtain ⟨cb, ms, ind, hbl, hmem, -⟩ := hhead.iPrj idx blk hp
    obtain ⟨hrec, hinfo⟩ := (hbl.mono hsub).stored hcov
    have hcm : child = memberProjection blk idx.toNat (.indc ind) := by
      rw [Claim.memberProjection_indc, ← hp]
      exact hcanon
    rw [hcm] at hab_eq
    exact ⟨cb, hrec, Or.inr ⟨ms, idx.toNat, .indc ind, hinfo,
      by rw [← Array.getElem?_toList]; exact hmem, Or.inl hab_eq⟩⟩
  · subst hblk
    have hproj : Assembly.IsProjInfo child.info := by rw [hp]; exact True.intro
    obtain ⟨hcanon, hab_eq⟩ := Claim.proj_canon hba hx htv hproj
    obtain ⟨cb, ms, ind, hbl, hmem, hlt, -⟩ := hhead.cPrj idx cidx blk hp
    obtain ⟨hrec, hinfo⟩ := (hbl.mono hsub).stored hcov
    have hcm : child = constructorProjection blk idx.toNat cidx.toNat := by
      rw [Claim.constructorProjection_toNat, ← hp]
      exact hcanon
    rw [hcm] at hab_eq
    exact ⟨cb, hrec, Or.inr ⟨ms, idx.toNat, .indc ind, hinfo,
      by rw [← Array.getElem?_toList]; exact hmem,
      Or.inr ⟨ind, cidx.toNat, rfl, by rw [← Array.length_toList]; exact hlt, hab_eq⟩⟩⟩

/-- Any top-walked projection record has empty tables (`refs = #[]`) and therefore has no
`UsedRef` in `E₀`. -/
theorem ordinary_proj_noUsedRef {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    {a : _root_.Address} {c : Ixon.Constant} (hTa : Top a)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) (x : _root_.Address) :
    ¬ UsedRef E₀ a x := by
  rintro ⟨c', i, hc', _, hget⟩
  have heq : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst c'
  obtain ⟨c₂, hc₂, hchk⟩ := hOrd.1.checked a hTa
  have heq₂ : c₂ = c := Option.some.inj (hc₂.symm.trans hc)
  subst c₂
  rcases hchk with ⟨ms, hms, _⟩ | hdirect
  · exact proj_not_block hp ⟨ms, hms⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨ab, hab, rfl⟩, _, ev_ld, _, hsub_ld, _⟩ := hdirect
    obtain ⟨raw, c₃, -, hh, hba, hx, htv, _⟩ := Claim.get_ci_head hab ev_ld
    have heq₃ : c₃ = c :=
      hOrd.1.runStore.record_eq ((hOrd.1.runStore.recordOf_eq_recordAt _).symm.trans hc)
        (Core.hashed_mono hsub_ld hh) hba hx
    subst c₃
    have hprojInfo : Assembly.IsProjInfo c.info := by
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; exact True.intro)
    obtain ⟨hcanon, _⟩ := Claim.proj_canon hba hx htv hprojInfo
    rw [hcanon] at hget
    simp at hget

/-! ## Section 2: Minimum-call rank descent (`WalkCallIn` + `minWalkSize`) & acyclicity -/

/-- Stronger version of `ObsFn.CallsObserved`: every recorded subcall in `calls` has a strictly
smaller child-call list (`children.length < calls.length`). -/
private def CallsObservedLt (calls : List (Call F)) : Prop :=
  ∀ call ∈ calls, ∃ result after children,
    ObsFn Obs.W call.name call.args call.heap result after children ∧
    (∀ child ∈ children, child ∈ calls) ∧
    children.length < calls.length

private theorem CallsObservedLt.append {left right : List (Call F)}
    (hl : CallsObservedLt left) (hr : CallsObservedLt right) :
    CallsObservedLt (left ++ right) := by
  intro call member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨result, after, children, observed, covered, hlt⟩ := hl call member
    exact ⟨result, after, children, observed,
      fun child hc => List.mem_append_left _ (covered child hc),
      by simp only [List.length_append]; omega⟩
  · obtain ⟨result, after, children, observed, covered, hlt⟩ := hr call member
    exact ⟨result, after, children, observed,
      fun child hc => List.mem_append_right _ (covered child hc),
      by simp only [List.length_append]; omega⟩

private theorem obsFn_callsObservedLt {name : String} {args : List (SourceValue F)}
    {before : Heap F} {result : SourceValue F} {after : Heap F} {calls : List (Call F)}
    (observed : ObsFn Obs.W name args before result after calls) :
    CallsObservedLt calls := by
  induction observed using ObsFn.rec
    (motive_1 := fun _ _ _ _ _ _ cs _ => CallsObservedLt cs)
    (motive_2 := fun _ _ _ _ _ _ cs _ => CallsObservedLt cs)
    (motive_4 := fun _ _ _ _ _ _ _ cs _ => CallsObservedLt cs)
    (motive_5 := fun _ _ _ _ _ _ _ cs _ => CallsObservedLt cs) with
    | literal | var | nil => intro call member; cases member
    | block _ ih
    | blockExit _ ih
    | global _ _ _ ih
    | tuple _ ih
    | array _ ih
    | «repeat» _ ih
    | index _ _ ih
    | slice _ _ ih
    | builtin _ _ ih
    | update _ _ ih
    | record _ ih
    | member _ _ ih
    | construct _ ih
    | constructAs _ ih
    | project _ _ ih
    | load _ _ ih
    | hint _ _ ih
    | neg _ _ ih
    | intro _ _ ih
    | returned _ _ ih
    | exit _ ih
    | exitPayload _ ih
    | fromBlock _ _ ih
    | fromGlobal _ _ _ ih
    | fromTuple _ ih
    | fromArray _ ih
    | fromRepeat _ ih
    | fromIndex _ ih
    | fromSlice _ ih
    | fromBuiltin _ ih
    | fromUpdate _ ih
    | fromRecord _ ih
    | fromMember _ ih
    | fromConstruct _ ih
    | fromConstructAs _ ih
    | fromProject _ ih
    | fromLetValue _ ih
    | fromStore _ ih
    | fromLoad _ ih
    | fromHint _ ih
    | fromNeg _ ih
    | binaryLeft _ ih
    | fromCall _ ih
    | fromMatchValue _ ih
    | head _ ih
    | store _ ih => exact ih
    | letValue _ _ _ ih₁ ih₂
    | binary _ _ _ ih₁ ih₂
    | matchValue _ _ _ ih₁ ih₂
    | cons _ _ ih₁ ih₂
    | letBody _ _ _ ih₁ ih₂
    | binaryRight _ _ ih₁ ih₂
    | matchBody _ _ _ ih₁ ih₂
    | tail _ _ ih₁ ih₂ => exact ih₁.append ih₂
    | call _ callee ih₁ ih₂ =>
      apply ih₁.append
      intro call member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, _, _, callee, fun child hc => List.mem_cons_of_mem _ hc,
          by simp only [List.length_cons]; omega⟩
      · obtain ⟨result, after, children, observed, covered, hlt⟩ := ih₂ call member
        exact ⟨result, after, children, observed,
          fun child hc => List.mem_cons_of_mem _ (covered child hc),
          by simp only [List.length_cons]; omega⟩

/-- Every recorded call inside an observed derivation `ObsFn Obs.W ... calls` has a sub-observation
whose own child-call list is contained in `calls` and strictly shorter than `calls`. -/
theorem obsFn_call_observed_lt {name : String} {args : List (SourceValue F)}
    {before : Heap F} {result : SourceValue F} {after : Heap F} {calls : List (Call F)}
    (observed : ObsFn Obs.W name args before result after calls) {call : Call F}
    (member : call ∈ calls) :
    ∃ value heap children, ObsFn Obs.W call.name call.args call.heap value heap children ∧
      (∀ child ∈ children, child ∈ calls) ∧ children.length < calls.length :=
  obsFn_callsObservedLt observed call member

/-- Strict call-size descent for projection owners inside `KernelClaim::run_check_transitive`. -/
theorem walkCallIn_owner {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {E₀ : Ixon.Env} {lim : Option Nat} {a : _root_.Address} {c : Ixon.Constant}
    {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hw : WalkCallIn calls b t lim a cs)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) :
    ∃ cs_b, cs_b.length < cs.length ∧ WalkCallIn calls b t lim (Ix.Cert.ownerOf a c) cs_b := by
  obtain ⟨rc, xa, r, h, h', hrc, ha, ev, hsub⟩ := hw
  obtain ⟨m2, cs12, x_info, w39, x_refs, w40, w41, v539, m540, cs542, v548, m549, cs559, v_quot,
    m_quot, cs_quot, cs589, v594, m611, cs619, ev14, sg547, _, _, _, _, hc636⟩ :=
    Obs.«KernelClaim::run_check_transitive».obs ev
  obtain ⟨ext1, rawBytes, c', hsz, hh_load, hblk, _, hdeExact, hrep, _⟩ :=
    Claim.load_verified_constant_de ha ev14
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt a).symm.trans hc)
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc636]; simp [hcl])) hh_load) hblk hdeExact
  subst c'
  obtain ⟨infoVal, _, _, _, _, hv_c, hinfo, _, _, _, _⟩ := hrep
  injection hv_c with _ _ hargs_c
  simp only [List.cons.injEq] at hargs_c
  rw [← hargs_c.1] at hinfo
  rcases sg547 with
    ⟨_, _, hv81, _, _⟩ |
    ⟨_, _, _, _, _, cs206, _, hv139, ev186, ev208, hc225⟩ |
    ⟨_, _, _, _, _, cs299, _, _, hv232, ev279, ev301, hc318⟩ |
    ⟨_, _, _, _, _, _, cs398, _, _, _, hv325, ev378, ev400, hc417⟩ |
    ⟨_, _, _, _, _, cs491, _, _, _, _, hv424, ev471, ev493, hc510⟩ |
    ⟨_, hne134, hne227, hne320, hne419, hne512, _, _⟩
  · rw [hv81] at hinfo
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      (rw [h] at hinfo; obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  · rw [hv139] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case dPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev186.heap_extends
      refine ⟨cs206, by rw [hc636, hc225]; simp only [List.length_cons, List.length_append]; omega,
        rc, _, _, _, _, hrc.mono (ext1.trans ext_rc),
        by simpa [Ix.Cert.ownerOf, hc_i] using BaseSeams.addr_mono ext_rc hblk_addr,
        ev208, fun cl hcl => hsub cl (by rw [hc636, hc225]; simp [hcl])⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  · rw [hv232] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case iPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev279.heap_extends
      refine ⟨cs299, by rw [hc636, hc318]; simp only [List.length_cons, List.length_append]; omega,
        rc, _, _, _, _, hrc.mono (ext1.trans ext_rc),
        by simpa [Ix.Cert.ownerOf, hc_i] using BaseSeams.addr_mono ext_rc hblk_addr,
        ev301, fun cl hcl => hsub cl (by rw [hc636, hc318]; simp [hcl])⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  · rw [hv325] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case cPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2.2] at hblk_addr
      have ext_rc := ev378.heap_extends
      refine ⟨cs398, by rw [hc636, hc417]; simp only [List.length_cons, List.length_append]; omega,
        rc, _, _, _, _, hrc.mono (ext1.trans ext_rc),
        by simpa [Ix.Cert.ownerOf, hc_i] using BaseSeams.addr_mono ext_rc hblk_addr,
        ev400, fun cl hcl => hsub cl (by rw [hc636, hc417]; simp [hcl])⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  · rw [hv424] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case rPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev471.heap_extends
      refine ⟨cs491, by rw [hc636, hc510]; simp only [List.length_cons, List.length_append]; omega,
        rc, _, _, _, _, hrc.mono (ext1.trans ext_rc),
        by simpa [Ix.Cert.ownerOf, hc_i] using BaseSeams.addr_mono ext_rc hblk_addr,
        ev493, fun cl hcl => hsub cl (by rw [hc636, hc510]; simp [hcl])⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  · exfalso
    rcases hp with ⟨_, hc_i⟩ | ⟨_, hc_i⟩ | ⟨_, hc_i⟩ | ⟨_, hc_i⟩ <;> rw [hc_i] at hinfo
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne227 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne320 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne419 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne512 [_] rfl)

theorem minWalkSize_owner_lt {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {E₀ : Ixon.Env} {lim : Option Nat} {a : _root_.Address} {c : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hex : ∃ cs, WalkCallIn calls b t lim a cs)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) :
    minWalkSize calls b t lim (Ix.Cert.ownerOf a c) < minWalkSize calls b t lim a := by
  obtain ⟨cs, hlen, hw⟩ := minWalkSize_spec hex
  obtain ⟨cs_b, hlt, hw_b⟩ := walkCallIn_owner hS hw hc hp
  have hle := minWalkSize_le hw_b
  omega

private theorem walk_refs_transitive_walkCallIn {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {lim : Option Nat} :
    ∀ (refs : List _root_.Address) (i : Nat) {idxs : List Nat}
      {x_rc x_refs x_consts r : SV} {h h' : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      Claim.RCLimRep t b lim h x_rc →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
      Claim.RepSortedIdxFrom h idxs i x_consts →
      ObsFn Obs.W "KernelClaim::walk_refs_transitive"
        [x_rc, x_refs, x_consts, .field (i : F)] h r h' cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → ¬ Claim.CoveredAt t lim refs[j] →
        ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim refs[j] cs_x := by
  intro refs
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; cases hj
  | cons a rest ih =>
    intro i idxs x_rc x_refs x_consts r h h' cs hbound hrc hrefs hidxs ev hsub
    match Obs.«KernelClaim::walk_refs_transitive».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hrefs ld12
    | .Cons (x_a := x_a) (x_rest := x_rest) (m_sszfdvej := m227) (cs_bixmeype := cs229)
        (cs238 := cs238) (ld12 := ld12) (ev_fibarwuo := evPop) (sg_opqpxwys := sg234)
        (op279 := op279) (ev240 := ev240) (hc281 := hc281) .. =>
      obtain ⟨a', rest', he, ha_head, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
      injection he with h1 h2; subst h1 h2
      have hi_lt56 : i < 72057594037927936 := by simp at hbound; omega
      obtain ⟨rfl, hiff_pop, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi_lt56 hidxs evPop
      have hseg : Heap.Extends h m227 ∧
          (i ∈ idxs → ¬ Claim.CoveredAt t lim a →
            ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim a cs_x) := by
        match sg234 with
        | .n1_n0 (cs_aflnesla := cs167) (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (ev_uzqslaue := ev155) (ev_zvmflyhp := ev183) (ev_fjnopckc := ev169)
            (hc_ywmagcss := hc207) .. =>
          have ext_pre := ev90.heap_extends.trans (ev121.heap_extends.trans ev155.heap_extends)
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono ext_pre) (BaseSeams.addr_mono ext_pre ha_head) ev183
          refine ⟨ext_pre.trans (ext_wc.trans ev169.heap_extends), fun _ hnc => ?_⟩
          rcases hwc with rfl | ⟨hcov, -⟩
          · exact ⟨cs167, by rw [hc281, hc207]; simp only [List.length_cons, List.length_append]; omega,
              _, x_a, _, _, _, hrc.mono (ext_pre.trans ext_wc),
              BaseSeams.addr_mono (ext_pre.trans ext_wc) ha_head, ev169,
              fun cl hcl => hsub cl (by rw [hc281, hc207]; simp [hcl])⟩
          · exact (hnc hcov).elim
        | .n1_other (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (hne_kcxluxmw := hne208) (he_vvdjdbjt := he215) .. =>
          have ext_ra := ev90.heap_extends
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono ext_ra) (BaseSeams.addr_mono ext_ra ha_head) ev121
          refine ⟨by rw [he215]; exact ext_ra.trans ev121.heap_extends, fun _ hnc => ?_⟩
          rcases hv with hv0 | hcov
          · exact absurd hv0 hne208
          · exact (hnc hcov).elim
        | .other (hne_yeueqpng := hne217) (he_eemargwo := he224) .. =>
          exact ⟨by subst he224; exact Heap.Extends.refl _, fun hin => absurd (hiff_pop.mpr hin) hne217⟩
      obtain ⟨ext1, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at op279
      subst op279
      have hv_inc : ((i : F) + 1) = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [hv_inc] at ev240
      intro j hj hij hnc
      cases j with
      | zero => exact hhead (by simpa using hij) (by simpa using hnc)
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hij' : i + 1 + j' ∈ idxs := by
          have : i + 1 + j' = i + (j' + 1) := by omega
          rwa [this]
        have hlt_tail : cs238.length < cs.length := by
          rw [hc281]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨cs_x, hlt_x, hw_x⟩ :=
          ih (i + 1) (by simp at hbound; omega) (hrc.mono ext1)
            (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
            (hidxs_next.mono ext1) ev240
            (fun cl hcl => hsub cl (by rw [hc281]; simp [hcl])) j' hj' hij' (by simpa using hnc)
        exact ⟨cs_x, Nat.lt_trans hlt_x hlt_tail, hw_x⟩

/-- Strict call-size descent for uncovered used references inside `KernelClaim::run_check_transitive`. -/
theorem walkCallIn_usedRef {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {E₀ : Ixon.Env} {lim : Option Nat} {a x : _root_.Address} {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hw : WalkCallIn calls b t lim a cs)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t lim x) :
    ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim x cs_x := by
  obtain ⟨rc, xa, r, h, h', hrc, ha, ev, hsub⟩ := hw
  obtain ⟨m2, cs12, x_info, w39, x_refs, w40, w41, v539, m540, cs542, v548, m549, cs559, v_quot,
    m_quot, cs_quot, cs589, v594, m611, cs619, ev14, sg547, ev561, ev_quot, ev621, ev591, hc636⟩ :=
    Obs.«KernelClaim::run_check_transitive».obs ev
  obtain ⟨ext1, rawBytes, c, hsz, hh_load, hblk, _, hdeExact, hrep, _⟩ :=
    Claim.load_verified_constant_de ha ev14
  obtain ⟨c', idx, hc', hused, hget⟩ := hu
  have hcc : c = c' :=
    hS.record_eq ((hS.recordOf_eq_recordAt a).symm.trans hc')
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc636]; simp [hcl])) hh_load) hblk hdeExact
  subst c'
  have ext_seg : Heap.Extends m2 m540 := by
    rcases sg547 with
      ⟨_, _, _, ev93, _⟩ |
      ⟨_, _, _, _, _, _, _, _, ev186, ev208, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ev279, ev301, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ev378, ev400, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ev471, ev493, _⟩ |
      ⟨_, _, _, _, _, _, ev521, _⟩
    · exact ev93.heap_extends
    · exact ev186.heap_extends.trans ev208.heap_extends
    · exact ev279.heap_extends.trans ev301.heap_extends
    · exact ev378.heap_extends.trans ev400.heap_extends
    · exact ev471.heap_extends.trans ev493.heap_extends
    · exact ev521.heap_extends
  have ext_guard : Heap.Extends m540 m_quot := ev561.heap_extends.trans ev_quot.heap_extends
  obtain ⟨ext_idx, hidxs⟩ := Claim.const_idxs_of_spec (hrep.mono (ext_seg.trans ext_guard)) ev621
  have hrefs_rep :
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem m611 c.refs.toList x_refs := by
    obtain ⟨_, _, refsPtr, _, _, hv_c, _, _, hr_list, _, _⟩ := hrep
    injection hv_c with _ _ hargs_c
    simp only [List.cons.injEq] at hargs_c
    rw [← hargs_c.2.2.1] at hr_list
    exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ (ext_seg.trans (ext_guard.trans ext_idx)) hr_list
  have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hdeExact
  have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
    have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
    rw [Nat.zero_add, Array.length_toList]; omega
  obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp hget
  have hi' : idx < c.refs.toList.length := by simpa using hi
  have hgetL : c.refs.toList[idx]'hi' = x := by simpa using hx
  have hsub589 : ∀ cl ∈ cs589, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc636]; simp [hcl])
  have hlt589 : cs589.length < cs.length := by
    rw [hc636]; simp only [List.length_cons, List.length_append]; omega
  obtain ⟨cs_x, hlt_x, hw_x⟩ :=
    walk_refs_transitive_walkCallIn c.refs.toList 0 hrefs_bound
      (hrc.mono (ext1.trans (ext_seg.trans (ext_guard.trans ext_idx)))) hrefs_rep hidxs ev591
      hsub589 idx hi' (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hused)
      (by rwa [hgetL])
  rw [hgetL] at hw_x
  exact ⟨cs_x, Nat.lt_trans hlt_x hlt589, hw_x⟩

theorem minWalkSize_usedRef_lt {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {E₀ : Ixon.Env} {lim : Option Nat} {a x : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hex : ∃ cs, WalkCallIn calls b t lim a cs)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t lim x) :
    minWalkSize calls b t lim x < minWalkSize calls b t lim a := by
  obtain ⟨cs, hlen, hw⟩ := minWalkSize_spec hex
  obtain ⟨cs_x, hlt, hw_x⟩ := walkCallIn_usedRef hS hw hu hnc
  have hle := minWalkSize_le hw_x
  omega

private theorem not_localMember_elim_og {calls : List (Call F)} {E₀ : Ixon.Env}
    {B a : _root_.Address} {rc block : SV} {h : Heap F}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hB : BaseSeams.addr h block B)
    (hnl : ∀ child, recordOf E₀ a = some child → ¬ LocalMember child B)
    (hvis : VisitedIn calls rc block h a)
    (hact : ∀ (h' : Heap F) (ptr' : SV) (c' : Ixon.Constant),
      HandledIn calls rc block ptr' h' B a c' → LocalMember c' B) : False := by
  obtain ⟨_, _, _, _, raw', c', _, _, _, hh', hbl', hsz', _, hexact', hhand⟩ :=
    VisitedIn.checked hB hvis
  have hcE : recordOf E₀ a = some c' := by
    rw [← hbl']; exact Claim.recordOf_of_hashed hH hh' hsz' hexact'
  exact hnl c' hcE (hact _ _ _ hhand)

private theorem localMember_og {h h' : Heap F} {c : Ixon.Constant} {x_c r : SourceValue F}
    {cs : List (Call F)}
    (hrep : Claim.RepConstant h c x_c) (shape : LocalKind x_c)
    (ev : ObsFn Obs.W "KernelModeled::projection_block" [x_c] h r h' cs) :
    h' = h ∧ ∃ b : ByteAddr, AddressRef h b r ∧ LocalMember c (Core.ixAddr b) := by
  obtain ⟨infoVal, _, _, _, _, rfl, hinfo, -, -, -, -⟩ := hrep
  match Obs.«KernelModeled::projection_block».obs ev with
  | .IPrj (hv15 := hv) (he95 := hr) (he96 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | iPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inl ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .CPrj (hv15 := hv) (he145 := hr) (he146 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | cPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inr ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | iPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .RPrj (hv15 := hv) .. | .DPrj (hv15 := hv) .. =>
    rw [hv] at shape
    obtain ⟨_, _, _, _, _, eq | eq⟩ := shape <;> simp at eq

private theorem check_family_refs_from_walkCallIn {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B : _root_.Address}
    {rc block : SV}
    (hH : LoadedReads.HashedRecordsStored calls E₀) :
    ∀ (refs : List _root_.Address) (i : Nat) {idxs : List Nat}
      {rp used r : SV} {h m : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      Claim.RCLimRep t b lim h rc →
      BaseSeams.addr h block B →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp →
      Claim.RepSortedIdxFrom h idxs i used →
      ObsFn Obs.W "KernelModeled::check_family_refs_from"
        [rc, block, rp, used, .field (i : F)] h r m cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → ¬ Claim.CoveredAt t lim refs[j] →
        (∀ child, recordOf E₀ refs[j] = some child → ¬ LocalMember child B) →
        ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim refs[j] cs_x := by
  intro refs
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; cases hj
  | cons a rest ih =>
    intro i idxs rp used r h m cs hbound hrc hB hrefs hidxs ev hsub
    match Obs.«KernelModeled::check_family_refs_from».obs ev with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load hrefs nil
    | .Cons (x_a := x_a) (m_sszfdvej := m_seg) (cs_tlqgjtrw := cs_later) (ld_bolbylmd := cons)
        (ev_wwwxraaz := pop) (sg_opqpxwys := seg) (op_sfthdhtg := inc) (ev_auidqgnf := later)
        (hc_gtnunfxa := parts) .. =>
      obtain ⟨_, _, he, ha, tail⟩ := Lib.rep_cons_of_load hrefs cons
      injection he with h1 h2; subst h1 h2
      obtain ⟨rfl, hit, pending⟩ := Claim.sorted_pop_spec idxs (by simp at hbound; omega) hidxs pop
      have hseg : Heap.Extends h m_seg ∧
          (i ∈ idxs → ¬ Claim.CoveredAt t lim a →
            (∀ child, recordOf E₀ a = some child → ¬ LocalMember child B) →
            ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim a cs_x) := by
        match seg with
        | .n1_IPrj_n1 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_pdwwvmqu := get) (he_tdidpmgr := endHeap)
            (hc_vbttvlrf := hcs_seg) .. =>
          rw [endHeap]
          have ext := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans get.heap_extends
          refine ⟨ext, fun _ _ hnl => ?_⟩
          exfalso
          obtain ⟨step, raw, c, hsz, hh, hbl, _, hexact, rep, _⟩ :=
            Claim.load_verified_constant_de (BaseSeams.addr_mono allow.heap_extends ha) load
          have hcE : recordOf E₀ a = some c := by
            rw [← hbl]
            exact Claim.recordOf_of_hashed hH
              (Core.hashed_mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])) hh)
              hsz hexact
          obtain ⟨rfl, b_blk, held, member⟩ := localMember_og rep ⟨_, _, _, _, _, .inl rfl⟩ proj
          obtain ⟨a_blk, actual, hBeq⟩ := BaseSeams.addr_mono (allow.heap_extends.trans step) hB
          have hcmp := (Lib.address_eq_spec eq held actual).1
          have heqB : b_blk = a_blk := by
            by_cases test : b_blk = a_blk
            · exact test
            · rw [ite_eq_right test] at hcmp
              exact (one_ne_zero (Aiur.Value.field.inj hcmp)).elim
          subst heqB
          rw [hBeq] at member
          exact hnl c hcE member
        | .n1_IPrj_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_asuqxcfl := cov) (ev_niyocvrr := ctx)
            (ev_rvyzaitg := recursed) (hc_lzfhsbsa := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc _ => ?_⟩
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · exact ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
              _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
              BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
              fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          · exact (hnc hcov).elim
        | .n1_IPrj_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_asuqxcfl := cov) (hne_isbppksl := nonzero)
            (he_wgnnyyvb := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans eq.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc _ => ?_⟩
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .n1_CPrj_n1 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_wrapoprg := get) (he_hysqhcqs := endHeap)
            (hc_tolrqqxc := hcs_seg) .. =>
          rw [endHeap]
          have ext := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans get.heap_extends
          refine ⟨ext, fun _ _ hnl => ?_⟩
          exfalso
          obtain ⟨step, raw, c, hsz, hh, hbl, _, hexact, rep, _⟩ :=
            Claim.load_verified_constant_de (BaseSeams.addr_mono allow.heap_extends ha) load
          have hcE : recordOf E₀ a = some c := by
            rw [← hbl]
            exact Claim.recordOf_of_hashed hH
              (Core.hashed_mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])) hh)
              hsz hexact
          obtain ⟨rfl, b_blk, held, member⟩ := localMember_og rep ⟨_, _, _, _, _, .inr rfl⟩ proj
          obtain ⟨a_blk, actual, hBeq⟩ := BaseSeams.addr_mono (allow.heap_extends.trans step) hB
          have hcmp := (Lib.address_eq_spec eq held actual).1
          have heqB : b_blk = a_blk := by
            by_cases test : b_blk = a_blk
            · exact test
            · rw [ite_eq_right test] at hcmp
              exact (one_ne_zero (Aiur.Value.field.inj hcmp)).elim
          subst heqB
          rw [hBeq] at member
          exact hnl c hcE member
        | .n1_CPrj_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (ev_qhivnsqn := ctx)
            (ev_bayujvru := recursed) (hc_mdogjxmx := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc _ => ?_⟩
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · exact ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
              _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
              BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
              fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          · exact (hnc hcov).elim
        | .n1_CPrj_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (hne_ifuijhli := nonzero)
            (he_qqsilipx := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans eq.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc _ => ?_⟩
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .n1_other_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
            (ev_lgopuymf := ctx) (ev_eefiocap := recursed) (hc_ukzoqrpk := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc _ => ?_⟩
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · exact ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
              _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
              BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
              fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          · exact (hnc hcov).elim
        | .n1_other_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
            (hne_icgudccs := nonzero) (he_rykqoiox := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans load.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc _ => ?_⟩
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .other (hne_yeueqpng := miss) (he_eemargwo := endHeap) .. =>
          rw [endHeap]
          exact ⟨Heap.Extends.refl _, fun hin => absurd (hit.mpr hin) miss⟩
      obtain ⟨ext1, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at inc
      subst inc
      have plus : (i : F) + 1 = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [plus] at later
      intro j hj hij hnc hnl
      cases j with
      | zero => exact hhead (by simpa using hij) (by simpa using hnc) (by simpa using hnl)
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hij' : i + 1 + j' ∈ idxs := by
          have : i + 1 + j' = i + (j' + 1) := by omega
          rwa [this]
        have hlt_tail : cs_later.length < cs.length := by
          rw [parts]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨cs_x, hlt_x, hw_x⟩ :=
          ih (i + 1) (by simp at hbound; omega) (hrc.mono ext1) (BaseSeams.addr_mono ext1 hB)
            (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 tail)
            (pending.mono ext1) later
            (fun cl hcl => hsub cl (by rw [parts]; simp [hcl])) j' hj' hij'
            (by simpa using hnc) (by simpa using hnl)
        exact ⟨cs_x, Nat.lt_trans hlt_x hlt_tail, hw_x⟩

private theorem clearLim_og {t : RoleTable} {binding : _root_.Address} {lim : Option Nat}
    {rc clean : SV} {h m : Heap F}
    (context : Claim.RCLimRep t binding lim h rc)
    (strip : Observed "KernelRoles::role_ctx_without_axioms" [rc] h clean m) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    obtain ⟨_, seen⟩ := strip
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs seen <;> first
      | assumption
      | rename_i last; simp_all

/-- Strict call-size descent for non-local, uncovered used references of a recursor block `rb`
checked by `KernelModeled::check_family`. -/
theorem walkCallIn_of_check_family_refs {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B rb x : _root_.Address}
    {rc block recBlock out : SV} {h h' : Heap F} {cs_fam : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hrc : Claim.RCLimRep t b lim h rc)
    (hB : BaseSeams.addr h block B) (hrb : BaseSeams.addr h recBlock rb)
    (ev : ObsFn Obs.W "KernelModeled::check_family" [rc, block, recBlock] h out h' cs_fam)
    (hsub : ∀ cl ∈ cs_fam, cl ∈ calls)
    (hu : UsedRef E₀ rb x) (hnc : ¬ Claim.CoveredAt t lim x)
    (hnl : ∀ child, recordOf E₀ x = some child → ¬ LocalMember child B) :
    ∃ cs_x, cs_x.length < cs_fam.length ∧ WalkCallIn calls b t lim x cs_x := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (cs_ssgrvicb := cs_rw)
      (ev_spdgszmw := strip) (ev_txlftlfq := refWalk) (hc1474 := hcs_fam) .. =>
    have hcleanEq : clean = rc := clearLim_og hrc ⟨_, strip⟩
    subst clean
    have extPre : Heap.Extends h start :=
      (ev.call_heap_bounds
        (cl := ⟨"KernelModeled::check_family_refs", [rc, block, recBlock], start⟩)
        (by rw [hcs_fam]; simp)).1
    have hrcClean : Claim.RCLimRep t b lim start rc := hrc.mono extPre
    have hsub_rw : ∀ cl ∈ cs_rw, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hcs_fam]; simp [hcl])
    have hlt_rw : cs_rw.length < cs_fam.length := by
      rw [hcs_fam]; simp only [List.length_cons, List.length_append]; omega
    match Obs.«KernelModeled::check_family_refs».obs refWalk with
    | .run (m_ykagbojo := hm) (x_refs := rp) (cs_fqztgrhh := cs_w) (ev_crkizsgj := rd)
        (ev_hrjqjhbj := idxs) (ev_cibsergi := safe) (ev_gpjwpkhv := walk)
        (hc_sgljalbe := hcs_rw) .. =>
      obtain ⟨ext_rd, rawBytes, c, hsz, hh_rd, hbl_rd, _, hexact_rd, rep_rd, _⟩ :=
        Claim.load_verified_constant_de (BaseSeams.addr_mono extPre hrb) rd
      obtain ⟨c', idx, hc', hused, hget⟩ := hu
      have hcc : c = c' :=
        hS.record_eq ((hS.recordOf_eq_recordAt rb).symm.trans hc')
          (Core.hashed_mono (fun cl hcl => hsub_rw cl (by rw [hcs_rw]; simp [hcl])) hh_rd)
          hbl_rd hexact_rd
      subst c'
      obtain ⟨ext_idx, hsorted⟩ := Claim.const_idxs_of_spec rep_rd idxs
      have ext_ord := ext_idx.trans safe.heap_extends
      have hrefs_rep : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem hm
          c.refs.toList rp := by
        obtain ⟨_, _, _, _, _, eq, _, _, hrefs, _, _⟩ := rep_rd
        simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true, true_and] at eq
        rcases eq with ⟨_, _, e, _, _⟩
        rw [← e] at hrefs
        exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext_idx hrefs
      have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hexact_rd
      have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
        have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
        rw [Nat.zero_add, Array.length_toList]; omega
      obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp hget
      have hi' : idx < c.refs.toList.length := by simpa using hi
      have hgetL : c.refs.toList[idx]'hi' = x := by simpa using hx
      have hlt_w : cs_w.length < cs_rw.length := by
        rw [hcs_rw]; simp only [List.length_cons, List.length_append]; omega
      obtain ⟨cs_x, hlt_x, hw_x⟩ :=
        check_family_refs_from_walkCallIn hH c.refs.toList 0 hrefs_bound
          (hrcClean.mono (ext_rd.trans ext_ord))
          (BaseSeams.addr_mono (extPre.trans (ext_rd.trans ext_ord)) hB)
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ safe.heap_extends hrefs_rep)
          (hsorted.mono safe.heap_extends) walk
          (fun cl hcl => hsub_rw cl (by rw [hcs_rw]; simp [hcl]))
          idx hi' (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hused)
          (by rwa [hgetL]) (by rwa [hgetL])
      rw [hgetL] at hw_x
      exact ⟨cs_x, Nat.lt_trans hlt_x (Nat.lt_trans hlt_w hlt_rw), hw_x⟩

/-- Strict `minWalkSize` descent from a modeled block `B` to any non-local, uncovered used
reference `x` of the recursor block `rb` checked inside `B`'s minimum-size `run_check_transitive`
call `cs_min`. -/
theorem minWalkSize_modeled_usedRef_lt {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B rb x : _root_.Address}
    {rc block : SV} {h : Heap F} {owner : ByteAddr} {cs_min : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hlen : cs_min.length = minWalkSize calls b t lim B)
    (hwB : WalkCallIn calls b t lim B cs_min)
    (hmem : (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs_min)
    (hrc : Claim.RCLimRep t b lim h rc)
    (hown : AddressRef h owner block) (hB : ixAddr owner = B)
    (hrbMatch : ∀ (out : SV) (after : Heap F) (cs_mb : List (Call F)) (loc : SV) (mid : Heap F),
      ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs_mb →
      Observed "KernelModeled::family_locator" [block] h loc mid →
      BaseSeams.addr mid loc rb)
    (hu : UsedRef E₀ rb x) (hnc : ¬ Claim.CoveredAt t lim x)
    (hnl : ∀ child, recordOf E₀ x = some child → ¬ LocalMember child B) :
    minWalkSize calls b t lim x < minWalkSize calls b t lim B := by
  obtain ⟨_, _, _, _, _, _, _, evB, hsubB⟩ := hwB
  obtain ⟨out, after, cs_mb, ev_mb, hsub_mb, hlt_mb⟩ := obsFn_call_observed_lt evB hmem
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs_mb at ev_mb
  match Obs.«KernelModeled::check_modeled_block».obs ev_mb with
  | .run (v_duavfotk := loc) (m_dndliurh := mid) (cs53 := cs_fam)
      (ev_wnggyske := ev_loc) (ev55 := ev_fam) (hc80 := hcs_mb) .. =>
    have hlt_fam : cs_fam.length < cs_mb.length := by
      rw [hcs_mb]; simp only [List.length_cons, List.length_append]; omega
    have hsub_fam : ∀ cl ∈ cs_fam, cl ∈ calls :=
      fun cl hcl => hsubB cl (hsub_mb cl (by rw [hcs_mb]; simp [hcl]))
    have hrbAddr : BaseSeams.addr mid loc rb := hrbMatch out after cs_mb loc mid ev_mb ⟨_, ev_loc⟩
    have hBAddr : BaseSeams.addr mid block B :=
      ⟨owner, Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hown, hB⟩
    obtain ⟨cs_x, hlt_x, hw_x⟩ :=
      walkCallIn_of_check_family_refs hS hH (hrc.mono ev_loc.heap_extends) hBAddr hrbAddr
        ev_fam hsub_fam hu hnc hnl
    have hle := minWalkSize_le hw_x
    omega

/-- Pure `Nat`-measure acyclicity helper: any relation strictly increasing a `Nat` measure is
acyclic. -/
theorem acyclic_of_natMeasure {α : Type _} {E : α → α → Prop} {μ : α → Nat}
    (hstep : ∀ u v, E u v → μ u < μ v) : ∀ u, ¬ Relation.TransGen E u u := by
  have htrans : ∀ {u v}, Relation.TransGen E u v → μ u < μ v := by
    intro u v h
    induction h with
    | single he => exact hstep _ _ he
    | tail _ he ih => exact Nat.lt_trans ih (hstep _ _ he)
  intro u h
  exact Nat.lt_irrefl (μ u) (htrans h)

/-- Typing-half minimum-call family selector: picks an authenticated recursor block `rb` from
`B`'s minimum-size `run_check_transitive` call `cs_min`. -/
def ModeledCallAtMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop) (B rb : _root_.Address) : Prop :=
  ∃ (rc block locator : SV) (h mid after : Heap F) (recAddr owner : ByteAddr) (c : Ixon.Constant)
    (cs_min : List (Call F)),
    cs_min.length = minWalkSize calls b t lim B ∧
    WalkCallIn calls b t lim B cs_min ∧
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs_min ∧
    Claim.RCLimRep t b lim h rc ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef mid recAddr locator ∧
    AddressRef h owner block ∧
    ixAddr owner = B ∧
    ixAddr recAddr = rb ∧
    CheckedRecord calls block locator recAddr owner after ∧
    recordOf E₀ rb = some c ∧
    ∀ x, UsedRef E₀ rb x →
      Claim.RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
      (Covered t x ∨ NeedOk E₀ x) ∧
      ∃ child, recordOf E₀ x = some child ∧
        (LocalMember child B ∨ Covered t x ∨ Top x)

/-- Whether `B` is a first-time modeled inductive block with a minimum-call family check. -/
def IsModeledUnitMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (B : _root_.Address) : Prop :=
  Top B ∧ OrdinaryIndBlock E₀ B ∧
  (∃ cb, recordOf E₀ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t envT x) ∧
  (∃ rb, ModeledCallAtMin calls b t E₀ lim Top B rb)

/-- Minimum-call family selector for the typing half. -/
noncomputable def ordinaryFamMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (B : _root_.Address) : Option _root_.Address := by
  classical
  exact if h : IsModeledUnitMin calls b t envT E₀ lim Top B
    then some (Classical.choose h.2.2.2)
    else none

/-- **Unconditional acyclicity of `OrdinaryRankEdge` via strict `minWalkSize` monotonicity**
(replaces `Pot3Lt` / `recUsedBelow` / `famOwnBelow`). -/
theorem ordinaryRankEdge_acyclic_min {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop}
    {fam twin : _root_.Address → Option _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (_hlim : lim = some 80 ∨ lim = none)
    (hWalkTop : ∀ a, Top a → ∃ cs, WalkCallIn calls b t lim a cs)
    (_hCovStored : ∀ x, Covered t x → StoredAt t envT x)
    (hFamInd0 : ∀ B rb, fam B = some rb →
      ∃ ind₀, recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) ∧
        UsedRef E₀ rb (Core.iprjAddr B 0) ∧ ¬ Covered t (Core.iprjAddr B 0))
    (hTwinInd0 : ∀ rb' B, twin rb' = some B →
      (∃ rb, fam B = some rb) →
      Top rb' ∧ ∃ ind₀, recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) ∧
        UsedRef E₀ rb' (Core.iprjAddr B 0) ∧ ¬ Covered t (Core.iprjAddr B 0))
    (hFamUsedLt : ∀ B rb x, fam B = some rb → UsedRef E₀ rb x → NeedOk E₀ x →
      ¬ StoredAt t envT x → ¬ Covered t x →
      (∀ cb, recordOf E₀ B = some cb → ¬ ConstAddrOf B cb x) →
      (∃ cs_x, WalkCallIn calls b t lim x cs_x) ∧
      minWalkSize calls b t lim x < minWalkSize calls b t lim B)
    (hOwnNotSelf : ∀ u v rb x, fam v = some rb → u ≠ v → Unclaimed fam u →
      OrdinaryOwns E₀ fam u x → ∀ cb, recordOf E₀ v = some cb → ¬ ConstAddrOf v cb x)
    (hOwnStored : ∀ u x, Top u → Unclaimed fam u → OrdinaryOwns E₀ fam u x →
      (∃ cs_x, WalkCallIn calls b t lim x cs_x) →
      minWalkSize calls b t lim u ≤ minWalkSize calls b t lim x) :
    ∀ u, ¬ Relation.TransGen (OrdinaryRankEdge t envT E₀ Top fam twin) u u := by
  have hncAt : ∀ x, ¬ Covered t x → ¬ Claim.CoveredAt t lim x := by
    intro x hnc hc
    apply hnc
    rcases hc with ⟨ro, had, ⟨hw, hlt⟩ | ⟨hnone, hw⟩⟩
    · exact ⟨ro, had, Or.inl hw⟩
    · exact ⟨ro, had, Or.inr ((Claim.anchorCoveredRole_mem_coveredAnchors ro).mp hw)⟩
  refine acyclic_of_natMeasure (μ := minWalkSize calls b t lim) ?_
  intro u v hedge
  rcases hedge with ⟨hv, hu, hused, hncov⟩ | ⟨hv, c, hc, hp, rfl⟩ | ⟨hfu, hv⟩ |
      ⟨htw, rb, hfu⟩ | ⟨rb, x, hfv, hused, hok, hns, hncov, hu, hUu, hown, hne⟩
  · exact minWalkSize_usedRef_lt hS (hWalkTop v hv) hused (hncAt u hncov)
  · exact minWalkSize_owner_lt hS (hWalkTop v hv) hc hp
  · obtain ⟨ind₀, hrec0, hu0, hnc0⟩ := hFamInd0 u v hfu
    have hlt1 := minWalkSize_usedRef_lt hS (hWalkTop v hv) hu0 (hncAt _ hnc0)
    have hex0 : ∃ cs, WalkCallIn calls b t lim (Core.iprjAddr u 0) cs := by
      obtain ⟨cs_v, _, hw_v⟩ := minWalkSize_spec (hWalkTop v hv)
      obtain ⟨cs_0, _, hw_0⟩ := walkCallIn_usedRef hS hw_v hu0 (hncAt _ hnc0)
      exact ⟨cs_0, hw_0⟩
    have hlt2 := minWalkSize_owner_lt hS hex0 hrec0 (memberProjection_isProj u 0 (.indc ind₀))
    rw [ownerOf_memberProjection] at hlt2
    exact Nat.lt_trans hlt2 hlt1
  · obtain ⟨hvTop, ind₀, hrec0, hu0, hnc0⟩ := hTwinInd0 v u htw ⟨rb, hfu⟩
    have hlt1 := minWalkSize_usedRef_lt hS (hWalkTop v hvTop) hu0 (hncAt _ hnc0)
    have hex0 : ∃ cs, WalkCallIn calls b t lim (Core.iprjAddr u 0) cs := by
      obtain ⟨cs_v, _, hw_v⟩ := minWalkSize_spec (hWalkTop v hvTop)
      obtain ⟨cs_0, _, hw_0⟩ := walkCallIn_usedRef hS hw_v hu0 (hncAt _ hnc0)
      exact ⟨cs_0, hw_0⟩
    have hlt2 := minWalkSize_owner_lt hS hex0 hrec0 (memberProjection_isProj u 0 (.indc ind₀))
    rw [ownerOf_memberProjection] at hlt2
    exact Nat.lt_trans hlt2 hlt1
  · obtain ⟨hex_x, hlt_x⟩ :=
      hFamUsedLt v rb x hfv hused hok hns hncov (hOwnNotSelf u v rb x hfv hne hUu hown)
    exact Nat.lt_of_le_of_lt (hOwnStored u x hu hUu hown hex_x) hlt_x

/-! ## Section 3: Binding-group closure graph (`ordinaryGroupGraph_of_bindingRun`) -/

/-- Effective call-size measure for a binding group `g`: minimum `run_check_transitive` call size
either directly on `a` or on a block `B` whose ordinary family record is `a`. -/
noncomputable def groupEffSize (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (g : Nat) (a : _root_.Address) : Nat := by
  classical
  exact if h : ∃ n, ∃ cs, cs.length = n ∧
      (WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs ∨
        ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs)
    then Nat.find h
    else 0

theorem groupEffSize_le_walk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {a : _root_.Address} {cs : List (Call F)}
    (h : WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs) :
    groupEffSize calls bAddr t g a ≤ cs.length := by
  classical
  have hex : ∃ n, ∃ cs', cs'.length = n ∧
      (WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs' ∨
        ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs') :=
    ⟨cs.length, cs, rfl, Or.inl h⟩
  unfold groupEffSize
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨cs, rfl, Or.inl h⟩

theorem groupEffSize_le_minWalk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {a : _root_.Address}
    (hex : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs) :
    groupEffSize calls bAddr t g a ≤ minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) a := by
  obtain ⟨cs, hlen, hw⟩ := minWalkSize_spec hex
  rw [← hlen]
  exact groupEffSize_le_walk hw

theorem groupEffSize_spec {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {a : _root_.Address}
    (hex : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs ∨
      ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
        WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) :
    ∃ cs, cs.length = groupEffSize calls bAddr t g a ∧
      (WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs ∨
        ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) := by
  classical
  obtain ⟨cs₀, h₀⟩ := hex
  have hex' : ∃ n, ∃ cs, cs.length = n ∧
      (WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs ∨
        ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) :=
    ⟨cs₀.length, cs₀, rfl, h₀⟩
  unfold groupEffSize
  rw [dite_eq_left hex']
  exact Nat.find_spec hex'

/-- Dependency edge relation over `GroupNew R R₁` whose topological sort satisfies `rankUsed`,
`famClosed`, and `twinBlock` of `OrdinaryGroupGraph` simultaneously. -/
def OrdinaryGroupRankEdge (t : RoleTable) (env : Env .anon) (E₀ R R₁ : Ixon.Env)
    (fam twin : _root_.Address → Option _root_.Address) (u v : _root_.Address) : Prop :=
  (GroupNew R R₁ v ∧ Unclaimed fam v ∧ GroupNew R R₁ u ∧ Unclaimed fam u ∧
    ∃ x, UsedRef E₀ v x ∧ NeedOk E₀ x ∧ ¬ StoredAt t env x ∧ OrdinaryOwns E₀ fam u x ∧ u ≠ v) ∨
  (∃ rb x, fam v = some rb ∧ UsedRef E₀ rb x ∧ NeedOk E₀ x ∧ ¬ StoredAt t env x ∧
    GroupNew R R₁ u ∧ Unclaimed fam u ∧ OrdinaryOwns E₀ fam u x ∧ u ≠ v) ∨
  (twin v = some u ∧ ∃ rb, fam u = some rb)

/-- **Unconditional acyclicity of `OrdinaryGroupRankEdge` via strict `groupEffSize` monotonicity**. -/
theorem ordinaryGroupRankEdge_acyclic {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {env : Env .anon} {E₀ R R₁ : Ixon.Env} {g : Nat}
    {fam twin : _root_.Address → Option _root_.Address}
    (_hS : LoadedReads.RunStore calls E₀)
    (hUsedLt : ∀ v u x, GroupNew R R₁ v → Unclaimed fam v → GroupNew R R₁ u → Unclaimed fam u →
      UsedRef E₀ v x → NeedOk E₀ x → ¬ StoredAt t env x → OrdinaryOwns E₀ fam u x → u ≠ v →
      (∃ cs_x, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) x cs_x) ∧
      minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x < groupEffSize calls bAddr t g v)
    (hFamUsedLt : ∀ v rb u x, fam v = some rb → UsedRef E₀ rb x → NeedOk E₀ x →
      ¬ StoredAt t env x → GroupNew R R₁ u → Unclaimed fam u → OrdinaryOwns E₀ fam u x → u ≠ v →
      (∃ cs_x, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) x cs_x) ∧
      minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x < groupEffSize calls bAddr t g v)
    (hTwinLt : ∀ v u rb, twin v = some u → fam u = some rb →
      groupEffSize calls bAddr t g u < groupEffSize calls bAddr t g v)
    (hOwnLe : ∀ u x, GroupNew R R₁ u → Unclaimed fam u → OrdinaryOwns E₀ fam u x →
      (∃ cs_x, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) x cs_x) →
      groupEffSize calls bAddr t g u ≤ minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x) :
    ∀ u, ¬ Relation.TransGen (OrdinaryGroupRankEdge t env E₀ R R₁ fam twin) u u := by
  refine acyclic_of_natMeasure (μ := groupEffSize calls bAddr t g) ?_
  intro u v hedge
  rcases hedge with ⟨hv, hUv, hu, hUu, x, hused, hok, hns, hown, hne⟩ |
      ⟨rb, x, hfv, hused, hok, hns, hu, hUu, hown, hne⟩ | ⟨htw, rb, hfu⟩
  · obtain ⟨hex_x, hlt_x⟩ := hUsedLt v u x hv hUv hu hUu hused hok hns hown hne
    exact Nat.lt_of_le_of_lt (hOwnLe u x hu hUu hown hex_x) hlt_x
  · obtain ⟨hex_x, hlt_x⟩ := hFamUsedLt v rb u x hfv hused hok hns hu hUu hown hne
    exact Nat.lt_of_le_of_lt (hOwnLe u x hu hUu hown hex_x) hlt_x
  · exact hTwinLt v u rb htw hfu

/-- Whether `B` is a first-time modeled inductive block unit in group `g`'s closure store `R₁`. -/
def IsGroupModeledUnit (calls : List (Call F)) (bAddr : _root_.Address) (t : RoleTable)
    (env : Env .anon) (E₀ R R₁ : Ixon.Env) (g : Nat) (B : _root_.Address) : Prop :=
  GroupNew R R₁ B ∧ OrdinaryIndBlock E₀ B ∧
  (∃ cb, recordOf R₁ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t env x) ∧
  (∃ rb, ordinaryFamOf calls bAddr t g B = some rb ∧ GroupNew R R₁ rb)

/-- Canonical `fam` assignment for group `g`'s closure fold. -/
noncomputable def ordinaryGroupFam (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (env : Env .anon) (E₀ R R₁ : Ixon.Env) (g : Nat)
    (B : _root_.Address) : Option _root_.Address := by
  classical
  exact if IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B
    then ordinaryFamOf calls bAddr t g B
    else none

/-- Twin pairing for group `g`'s closure fold: `rb'` is an authenticated recursor block for
inductive block `B` at group `g`'s limit (`KernelModeled::check_family`). -/
def IsGroupTwinOf (calls : List (Call F)) (bAddr : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (g : Nat) (B rb' : _root_.Address) : Prop :=
  OrdinaryIndBlock E₀ B ∧ CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb'

/-- Canonical `twin` assignment for group `g`'s closure fold. -/
noncomputable def ordinaryGroupTwin (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ R R₁ : Ixon.Env) (g : Nat)
    (fam : _root_.Address → Option _root_.Address)
    (rb' : _root_.Address) : Option _root_.Address := by
  classical
  exact if h : GroupNew R R₁ rb' ∧ Unclaimed fam rb' ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      (∃ B, IsGroupTwinOf calls bAddr t E₀ g B rb')
    then some (Classical.choose h.2.2.2)
    else none

/-- Group-level closure facts feeding `ordinaryGroupGraph_of_bindingRun`. `readsDownE`,
`readsDownR`, `famNew`, `famRecord`, `twinNew`, `twinRecord`, and the topological rank for
`rankUsed`/`famClosed`/`twinBlock` are discharged inside `ordinaryGroupGraph_of_bindingRun`. -/
structure OrdinaryGroupBridgeFacts (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (env : Env .anon) (E₀ R R' R₁ : Ixon.Env) (g : Nat) : Prop where
  usedClosed : UsedClosed R'
  usedClosed₁ : UsedClosed R₁
  newInLogic : ∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c
  newNotAxiom : ∀ A c ax, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .axio ax → False
  newNotQuot : ∀ A c q, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .quot q → False
  newProjMember : ∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → IsProj c →
    ∃ cb, recordOf R₁ (Ix.Cert.ownerOf A c) = some cb ∧ ConstAddrOf (Ix.Cert.ownerOf A c) cb A
  usedOwner : ∀ A x, GroupNew R R₁ A → Unclaimed (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) A →
    UsedRef E₀ A x → NeedOk E₀ x →
    StoredAt t env x ∨
      (∃ cA, recordOf R₁ A = some cA ∧ ConstAddrOf A cA x) ∨
      ∃ D, GroupNew R R₁ D ∧ Unclaimed (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) D ∧
        OrdinaryOwns E₀ (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) D x ∧ D ≠ A
  famInj : ∀ B B' rb x crb,
    ordinaryGroupFam calls bAddr t env E₀ R R₁ g B = some rb →
    ordinaryGroupFam calls bAddr t env E₀ R R₁ g B' = some rb →
    recordOf E₀ rb = some crb → ConstAddrOf rb crb x → B = B'
  famFresh : ∀ B rb crb x,
    ordinaryGroupFam calls bAddr t env E₀ R R₁ g B = some rb →
    recordOf E₀ rb = some crb → ConstAddrOf rb crb x → ¬ StoredAt t env x
  famUsedOwner : ∀ B rb x,
    ordinaryGroupFam calls bAddr t env E₀ R R₁ g B = some rb →
    UsedRef E₀ rb x → NeedOk E₀ x →
    StoredAt t env x ∨
      (∃ cb, recordOf R₁ B = some cb ∧ ConstAddrOf B cb x) ∨
      (∃ crb, recordOf R₁ rb = some crb ∧ ConstAddrOf rb crb x) ∨
      ∃ D, GroupNew R R₁ D ∧ Unclaimed (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) D ∧
        OrdinaryOwns E₀ (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) D x ∧ D ≠ B
  acyclic : ∀ u, ¬ Relation.TransGen
    (OrdinaryGroupRankEdge t env E₀ R R₁
      (ordinaryGroupFam calls bAddr t env E₀ R R₁ g)
      (ordinaryGroupTwin calls bAddr t E₀ R R₁ g
        (ordinaryGroupFam calls bAddr t env E₀ R R₁ g))) u u
  keptInClosure : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) →
    ¬ (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
    ∃ c, recordOf R₁ a = some c ∧ (∀ ms, c.info ≠ .muts ms) ∧ InLogic c ∧
      ((recordOf R a).isSome = true → StoredAt t env a)
  roleUnitOldStored : ∀ r ∈ roleGroup g, (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) →
    ∀ a, t.addressOf? r = some a → ¬ GroupNew R R' a → StoredAt t env a
  opsOwn : ∀ x r, GroupNew R R' x → t.addressOf? r = some x → r ∈ RoleOps.opRoles →
    r ∈ roleGroup g
  levelsParams : OrdinaryLevelsParams t R'
  famModeled : ∀ B cb, GroupNew R R₁ B →
    Unclaimed (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) B →
    recordOf R₁ B = some cb → Route.blockRoute R₁ B = some true →
    ordinaryGroupFam calls bAddr t env E₀ R R₁ g B ≠ none

/-- Step-dispatch facts on `GroupNew (Rs g) R₁` accompanying `OrdinaryGroupGraph`:
every modeled family `(B, rb)` carries its `OrdinaryGateAt`, every twin `(rb', B)` carries
its `CheckFamilyCallAt`, and every modeled family carries its `OrdinaryFamCallAt`. -/
structure OrdinaryGroupStepFacts (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (env : Env .anon) (E₀ R R₁ : Ixon.Env) (g : Nat)
    (fam twin : _root_.Address → Option _root_.Address) : Prop where
  famGate : ∀ B rb, fam B = some rb → OrdinaryGateAt calls t E₀ B rb
  famCall : ∀ B rb, fam B = some rb → OrdinaryFamCallAt calls bAddr t g B rb
  twinCall : ∀ rb' B, twin rb' = some B →
    OrdinaryIndBlock E₀ B ∧ CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb'

private theorem ordinaryRecordsAt_consts_og {E : Ixon.Env} {S : _root_.Address → Prop}
    {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryRecordsAt E S).consts.get? a = some lc ↔ S a ∧ E.consts.get? a = some lc := by
  show (E.consts.filter fun x _ => @decide (S x) (Classical.propDecidable (S x))).get? a =
    some lc ↔ _
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter', Std.HashMap.get?_eq_getElem?]
  cases hE : E.consts[a]? with
  | none => simp
  | some v =>
    by_cases hs : S a
    · simp [Option.filter, hs]
    · simp [Option.filter, hs]

private theorem recordOf_of_storeLe_og {R₁ R₂ : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R₂ a = some c := by
  unfold recordOf at h ⊢
  cases hg : R₁.consts.get? a with
  | none => rw [hg] at h; cases h
  | some lc => rw [hg] at h; rw [hle.1 a lc hg]; exact h

private theorem recordOf_mem_keys_og {E₀ : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf E₀ a = some c) : a ∈ E₀.consts.toList.map (·.1) := by
  unfold recordOf at h
  cases hl : E₀.consts.get? a with
  | none => rw [hl] at h; cases h
  | some lc =>
    have hmem : (a, lc) ∈ E₀.consts.toList := by
      refine Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_
      rw [← Std.HashMap.get?_eq_getElem?]
      exact hl
    exact List.mem_map.mpr ⟨(a, lc), hmem, rfl⟩

private theorem groupStore'_six_og (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) :
    ordinaryGroupStore' calls bAddr t E₀ 6 = basisStore := by
  unfold ordinaryGroupStore'
  exact ite_eq_left (Nat.le_refl 6)

private theorem groupStore'_above_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} (hg : 6 < g) :
    ordinaryGroupStore' calls bAddr t E₀ g =
      ordinaryRecordsAt E₀ (OrdinaryStoredBelow calls bAddr t E₀ g) := by
  unfold ordinaryGroupStore'
  exact ite_eq_right (Nat.not_le_of_lt hg)

private theorem groupStore'_consts_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? a = some lc ↔
      OrdinaryStoredBelow calls bAddr t E₀ g a ∧ E₀.consts.get? a = some lc := by
  by_cases h6 : g = 6
  · subst h6
    rw [groupStore'_six_og]
    constructor
    · intro h; exact ⟨Or.inl (by rw [h]; rfl), hb a lc h⟩
    · rintro ⟨hs, hE⟩
      rcases hs with hs | ⟨k, hk6, hk, -⟩
      · obtain ⟨lc', hlc'⟩ := Option.isSome_iff_exists.mp hs
        have hE' := hb a lc' hlc'
        rw [hE] at hE'
        rw [hlc']
        exact hE'.symm
      · omega
  · rw [groupStore'_above_og (by omega)]
    exact ordinaryRecordsAt_consts_og

private theorem groupStore'_mono_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) := by
  constructor
  · intro a lc h
    obtain ⟨hs, hE⟩ := (groupStore'_consts_og hb hg).mp h
    refine (groupStore'_consts_og hb (Nat.le_succ_of_le hg)).mpr ⟨?_, hE⟩
    rcases hs with h1 | ⟨k, hk6, hk, hadd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, hk6, by omega, hadd⟩
  · intro a b h
    by_cases h6 : g = 6
    · subst h6
      rw [groupStore'_six_og] at h
      have h' : basisStore.blobs.get? a = none := TableInhabit.emptyStore_blobs a
      rw [h'] at h
      cases h
    · rw [groupStore'_above_og (by omega)] at h
      rw [groupStore'_above_og (by omega)]
      exact h

private theorem groupStore'_loaded_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g) E₀ := by
  refine ⟨fun a lc h => ((groupStore'_consts_og hb (Nat.le_of_lt hg)).mp h).2, fun a b h => ?_⟩
  rw [groupStore'_above_og hg] at h
  exact h

private theorem closureStoreOf_le_left_og {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    (hle : GroupStoreLe R R') : GroupStoreLe R (closureStoreOf t g R R') := by
  constructor
  · intro a lc h
    refine ordinaryRecordsAt_consts_og.mpr ⟨?_, hle.1 a lc h⟩
    rintro ⟨-, hsome, hnone⟩
    have h1 : recordOf R' a = none := by
      unfold recordOf at hnone ⊢
      rw [hle.1 a lc h]
      rw [h] at hnone
      exact hnone
    rw [h1] at hsome
    cases hsome
  · intro a b h
    exact hle.2 a b h

private def exprLitFreeOg : Ixon.Expr → Bool
  | .sort _ => true
  | .var _ => true
  | .ref _ _ => true
  | .recur _ _ => true
  | .prj _ _ v => exprLitFreeOg v
  | .str _ => false
  | .nat _ => false
  | .app f a => exprLitFreeOg f && exprLitFreeOg a
  | .lam t b => exprLitFreeOg t && exprLitFreeOg b
  | .all t b => exprLitFreeOg t && exprLitFreeOg b
  | .letE _ _ t v b => exprLitFreeOg t && exprLitFreeOg v && exprLitFreeOg b
  | .share _ => true

private def mutLitFreeOg : Ixon.MutConst → Bool
  | .defn d => exprLitFreeOg d.typ && exprLitFreeOg d.value
  | .indc ind => exprLitFreeOg ind.typ && ind.ctors.toList.all fun ct => exprLitFreeOg ct.typ
  | .recr rc => exprLitFreeOg rc.typ && rc.rules.toList.all fun ru => exprLitFreeOg ru.rhs

private def infoLitFreeOg : Ixon.ConstantInfo → Bool
  | .defn d => exprLitFreeOg d.typ && exprLitFreeOg d.value
  | .recr rc => exprLitFreeOg rc.typ && rc.rules.toList.all fun ru => exprLitFreeOg ru.rhs
  | .axio ax => exprLitFreeOg ax.typ
  | .quot q => exprLitFreeOg q.typ
  | .cPrj _ => true
  | .rPrj _ => true
  | .iPrj _ => true
  | .dPrj _ => true
  | .muts ms => ms.toList.all mutLitFreeOg

private def recordLitFreeOg (c : Ixon.Constant) : Bool :=
  c.sharing.toList.all exprLitFreeOg && infoLitFreeOg c.info

private theorem convExpr_litFree_og {cx₁ cx₂ : Ix.Kernel.Reader.Ctx .anon} {src : Ixon.Constant}
    {univs : Array Ix.Kernel.Reader.CLevel}
    {self₁ self₂ : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    (hkey : ∀ a k, cx₁.keyAt a = .ok k → cx₂.keyAt a = .ok k)
    (hself : ∀ (i : Nat) (k : Ix.Kernel.Reader.CName .anon), self₁ i = some (Except.ok k) →
      self₂ i = some (Except.ok k))
    {tbl₁ tbl₂ : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))}
    (htbl : ∀ (i : Nat) (v : Ix.Kernel.Reader.CExpr .anon), tbl₁[i]? = some (Except.ok v) →
      tbl₂[i]? = some (Except.ok v)) :
    ∀ (e : Ixon.Expr), exprLitFreeOg e = true → ∀ (v : Ix.Kernel.Reader.CExpr .anon),
      Ix.Kernel.Reader.convExpr (⟨cx₁, src, univs, self₁⟩ : Ix.Kernel.Reader.ECx .anon) tbl₁ e = .ok v →
      Ix.Kernel.Reader.convExpr (⟨cx₂, src, univs, self₂⟩ : Ix.Kernel.Reader.ECx .anon) tbl₂ e = .ok v := by
  have hka : ∀ {i : UInt64} {k : Ix.Kernel.Reader.CName .anon},
      (⟨cx₁, src, univs, self₁⟩ : Ix.Kernel.Reader.ECx .anon).keyAt i = .ok k →
      (⟨cx₂, src, univs, self₂⟩ : Ix.Kernel.Reader.ECx .anon).keyAt i = .ok k := by
    intro i k h
    simp only [Ix.Kernel.Reader.ECx.keyAt] at h ⊢
    cases hr : src.refs[i.toNat]? with
    | none => simp only [hr] at h; exact (Ix.Cert.ReaderUnits.throw_ok h).elim
    | some a => simp only [hr] at h ⊢; exact hkey a k h
  intro e
  induction e with
  | sort _ => intro _ _ h; exact h
  | var _ => intro _ _ h; exact h
  | ref _ _ =>
    intro _ _ h
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨k, hk, hrest⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [hka hk]; exact hrest
  | recur i _ =>
    intro _ _ h
    cases hs : self₁ i.toNat with
    | none => simp only [Ix.Kernel.Reader.convExpr, hs] at h; exact (Ix.Cert.ReaderUnits.throw_ok h).elim
    | some m =>
      cases m with
      | error _ => simp [Ix.Kernel.Reader.convExpr, hs, bind, Except.bind] at h
      | ok k => simp only [Ix.Kernel.Reader.convExpr, hs] at h; simp only [Ix.Kernel.Reader.convExpr, hself _ _ hs]; exact h
  | prj _ _ _ ih =>
    intro hl _ h
    simp only [exprLitFreeOg] at hl
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨k, hk, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨x, hx, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [hka hk, ih hl x hx]; exact h
  | str _ => intro hl; simp [exprLitFreeOg] at hl
  | nat _ => intro hl; simp [exprLitFreeOg] at hl
  | app _ _ ihf iha =>
    intro hl _ h
    simp only [exprLitFreeOg, Bool.and_eq_true] at hl
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨x, hx, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨y, hy, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [ihf hl.1 x hx, iha hl.2 y hy]; exact h
  | lam _ _ iht ihb =>
    intro hl _ h
    simp only [exprLitFreeOg, Bool.and_eq_true] at hl
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨x, hx, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨y, hy, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [iht hl.1 x hx, ihb hl.2 y hy]; exact h
  | all _ _ iht ihb =>
    intro hl _ h
    simp only [exprLitFreeOg, Bool.and_eq_true] at hl
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨x, hx, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨y, hy, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [iht hl.1 x hx, ihb hl.2 y hy]; exact h
  | letE _ _ _ _ _ iht ihv ihb =>
    intro hl _ h
    simp only [exprLitFreeOg, Bool.and_eq_true] at hl
    obtain ⟨⟨hlt, hlv⟩, hlb⟩ := hl
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    obtain ⟨x, hx, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨y, hy, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    obtain ⟨z, hz, h⟩ := Ix.CompileCert.Loop.except_bind_ok.mp h
    rw [iht hlt x hx, ihv hlv y hy, ihb hlb z hz]; exact h
  | share i =>
    intro _ _ h
    cases ht : tbl₁[i.toNat]? with
    | none => simp only [Ix.Kernel.Reader.convExpr, ht] at h; exact (Ix.Cert.ReaderUnits.throw_ok h).elim
    | some _ => simp only [Ix.Kernel.Reader.convExpr, ht] at h; subst h; simp only [Ix.Kernel.Reader.convExpr, htbl _ _ ht]

private theorem buildShareTblGo_litFree_og {cx₁ cx₂ : Ix.Kernel.Reader.Ctx .anon} {src : Ixon.Constant}
    {univs : Array Ix.Kernel.Reader.CLevel}
    {self₁ self₂ : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    (hkey : ∀ a k, cx₁.keyAt a = .ok k → cx₂.keyAt a = .ok k)
    (hself : ∀ (i : Nat) (k : Ix.Kernel.Reader.CName .anon), self₁ i = some (Except.ok k) →
      self₂ i = some (Except.ok k)) :
    ∀ (es : List Ixon.Expr), (∀ e ∈ es, exprLitFreeOg e = true) →
      ∀ (acc₁ acc₂ : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      acc₁.size = acc₂.size →
      (∀ (i : Nat) (v : Ix.Kernel.Reader.CExpr .anon), acc₁[i]? = some (Except.ok v) →
        acc₂[i]? = some (Except.ok v)) →
      ∀ (i : Nat) (v : Ix.Kernel.Reader.CExpr .anon),
        (Ingress.buildShareTblGo (⟨cx₁, src, univs, self₁⟩ : Ix.Kernel.Reader.ECx .anon) acc₁ es)[i]? =
          some (Except.ok v) →
        (Ingress.buildShareTblGo (⟨cx₂, src, univs, self₂⟩ : Ix.Kernel.Reader.ECx .anon) acc₂ es)[i]? =
          some (Except.ok v) := by
  intro es
  induction es with
  | nil => intro _ _ _ _ hacc; exact hacc
  | cons e es ih =>
    intro hes acc₁ acc₂ hsz hacc
    simp only [Ingress.buildShareTblGo]
    apply ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) _ _ (by simp [hsz])
    intro i v hi
    rw [Array.getElem?_push] at hi ⊢
    by_cases hsize : i = acc₁.size
    · rw [ite_eq_left hsize] at hi
      rw [ite_eq_left (hsize.trans hsz),
        convExpr_litFree_og hkey hself hacc e (hes e List.mem_cons_self) v (Option.some.inj hi)]
    · rw [ite_eq_right hsize] at hi
      rw [ite_eq_right (fun h => hsize (h.trans hsz.symm))]
      exact hacc i v hi

private theorem exprReader_litFree_og {t : RoleTable} {blob blob' : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    (hsh : src.sharing.toList.all exprLitFreeOg = true) {e : Ixon.Expr}
    (he : exprLitFreeOg e = true) {v : Ix.Kernel.Reader.CExpr .anon}
    (h : (exprReader t blob src param self).read e = .ok v) :
    (exprReader t blob' src param self).read e = .ok v := by
  obtain ⟨hecx₁, htbl₁⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src param self
  obtain ⟨hecx₂, htbl₂⟩ := Ingress.memberReader_mk'_eq (readCtx t blob') src param self
  unfold exprReader Ix.Kernel.Reader.MemberReader.read at h ⊢
  rw [hecx₁, htbl₁] at h
  rw [hecx₂, htbl₂]
  exact convExpr_litFree_og
    (fun a _ hk => (ReaderReads.readCtx_keyAt_blob t blob blob' a).symm.trans hk)
    (fun _ _ hs => hs)
    (buildShareTblGo_litFree_og
      (fun a _ hk => (ReaderReads.readCtx_keyAt_blob t blob blob' a).symm.trans hk)
      (fun _ _ hs => hs)
      src.sharing.toList (List.all_eq_true.mp hsh) #[] #[] rfl (fun _ _ hi => by simp at hi))
    e he v h

private theorem readsIn_litFree_og {t : RoleTable} {store : Ix.Kernel.Reader.Store}
    {blob blob' : _root_.Address → Option ByteArray}
    (hlf : ∀ y c, store y = some c → recordLitFreeOg c = true) {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : ReadsIn t store blob a ci₀) : ReadsIn t store blob' a ci₀ := by
  have hmemLF : ∀ {B cb ms} {i : Nat} {m}, store B = some cb → cb.info = .muts ms → ms[i]? = some m →
      cb.sharing.toList.all exprLitFreeOg = true ∧ mutLitFreeOg m = true := by
    intro B cb ms i m hB hms hmi
    have hr := hlf B cb hB
    unfold recordLitFreeOg at hr
    simp only [Bool.and_eq_true, hms, infoLitFreeOg] at hr
    exact ⟨hr.1, List.all_eq_true.mp hr.2 m (Array.mem_def.mp (Array.mem_of_getElem? hmi))⟩
  have hrecLF : ∀ {src self name rc ci₀},
      src.sharing.toList.all exprLitFreeOg = true → exprLitFreeOg rc.typ = true →
      rc.rules.toList.all (fun ru => exprLitFreeOg ru.rhs) = true →
      RecReads t store blob src self name rc ci₀ →
      RecReads t store blob' src self name rc ci₀ := by
    intro src self name rc ci₀ hsh hty hrus hrr
    obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
    refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      exprReader_litFree_og hsh hty h1, h2, h3, h4, h5, h6,
      exprReader_litFree_og hsh hty h7, h8, ?_, h10⟩
    have himp : ∀ {l₁ : List (Ixon.RecursorRule × Nat)} {l₂ : List (RecRule .anon)},
        (∀ p ∈ l₁, exprLitFreeOg p.1.rhs = true) →
        List.Forall₂ (RuleReads t (exprReader t blob src (Ix.Kernel.Reader.recParam ps) self) Bm im) l₁ l₂ →
        List.Forall₂ (RuleReads t (exprReader t blob' src (Ix.Kernel.Reader.recParam ps) self) Bm im) l₁ l₂ := by
      intro l₁ l₂ hall hf
      induction hf with
      | nil => exact .nil
      | cons hr _ ih =>
        obtain ⟨rhs, r1, r2⟩ := hr
        exact .cons ⟨rhs, exprReader_litFree_og hsh (hall _ List.mem_cons_self) r1, r2⟩
          (ih (fun p hp => hall p (List.mem_cons_of_mem _ hp)))
    exact himp (fun p hp => List.all_eq_true.mp hrus p.1 (List.fst_mem_of_mem_zipIdx hp)) h9
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  have hrec := hlf a c hc
  unfold recordLitFreeOg at hrec
  simp only [Bool.and_eq_true] at hrec
  obtain ⟨hsh, hinfo⟩ := hrec
  generalize c.info = info at h hinfo ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := h
    simp only [infoLitFreeOg, Bool.and_eq_true] at hinfo
    exact ⟨h1, ty, val, exprReader_litFree_og hsh hinfo.1 r1, exprReader_litFree_og hsh hinfo.2 r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := h
    simp only [infoLitFreeOg] at hinfo
    exact ⟨h1, h0, ty, exprReader_litFree_og hsh hinfo r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := h
    simp only [infoLitFreeOg] at hinfo
    exact ⟨ty, exprReader_litFree_og hsh hinfo r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := h
    simp only [infoLitFreeOg, Bool.and_eq_true] at hinfo
    exact ⟨h1, hrecLF hsh hinfo.1 hinfo.2 h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := h
    obtain ⟨hsh', hmf⟩ := hmemLF hm.1 hm.2.1 hm.2.2.1
    simp only [mutLitFreeOg, Bool.and_eq_true] at hmf
    exact ⟨cb, ms, d, hm, ty, val, exprReader_litFree_og hsh' hmf.1 r1, exprReader_litFree_og hsh' hmf.2 r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := h
    obtain ⟨hsh', hmf⟩ := hmemLF hm.1 hm.2.1 hm.2.2.1
    simp only [mutLitFreeOg, Bool.and_eq_true] at hmf
    exact ⟨cb, ms, ind, hm, ty, caps, exprReader_litFree_og hsh' hmf.1 r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, h1, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := h
    obtain ⟨hsh', hmf⟩ := hmemLF h1 h2 h3
    simp only [mutLitFreeOg, Bool.and_eq_true] at hmf
    have hct : exprLitFreeOg ct.typ = true :=
      List.all_eq_true.mp hmf.2 ct (Array.mem_def.mp (Array.mem_of_getElem? h4))
    exact ⟨cb, ms, ind, ct, h1, h2, h3, h4, h5, h6, h7, h8, ty, exprReader_litFree_og hsh' hct r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := h
    obtain ⟨hsh', hmf⟩ := hmemLF hm.1 hm.2.1 hm.2.2.1
    simp only [mutLitFreeOg, Bool.and_eq_true] at hmf
    exact ⟨cb, ms, rc, hm, hrecLF hsh' hmf.1 hmf.2 hr⟩
  | muts ms => exact False.elim h

set_option maxRecDepth 100000 in
private theorem basisRows_litFree_og : basisRows.all (fun e => recordLitFreeOg e.2) = true := by
  decide +kernel

private theorem basisStore_litFree_og {y : _root_.Address} {c : Ixon.Constant}
    (h : recordOf basisStore y = some c) : recordLitFreeOg c = true :=
  List.all_eq_true.mp basisRows_litFree_og (y, c) (StoreInhabit.store_record_inv h)

private theorem closureStoreOf_le_right_og {t : RoleTable} {g : Nat} {R R' : Ixon.Env} :
    GroupStoreLe (closureStoreOf t g R R') R' :=
  ⟨fun _ _ h => (ordinaryRecordsAt_consts_og.mp h).2, fun _ _ h => h⟩

/-- **Constructs `OrdinaryGroupGraph` and `OrdinaryGroupStepFacts` for group `g` (`6 ≤ g < 80`)**
of `OrdinaryBindingRun'`:
- discharges `readsDownE` via `Binding.reads_of_closed_sub`;
- discharges `readsDownR` via `Binding.reads_of_closed_sub` (and `Binding.readsIn_litFree
  basisStore_litFree` at `g = 6`);
- discharges `famNew`, `famRecord`, `twinNew`, `twinRecord` from `ordinaryFamOf_spec` and
  `ordinaryFamRecRecord_of_checkedRecord`;
- discharges `rankUsed`, `famClosed`, and `twinBlock` via `exists_rank_of_acyclic`. -/
theorem ordinaryGroupGraph_of_bindingRun
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (_hall : AllBound t)
    (hg6 : 6 ≤ g) (_hg : g < 80)
    (_hcl : OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    (hF : OrdinaryGroupBridgeFacts calls bAddr t env E₀ (Rs g) (Rs (g + 1))
      (closureStoreOf t g (Rs g) (Rs (g + 1))) g) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    ∃ (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address),
      OrdinaryGroupGraph t env E₀ R R' R₁ g rank fam twin ∧
      OrdinaryGroupStepFacts calls bAddr t env E₀ R R₁ g fam twin := by
  classical
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
  let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, hne, heq⟩
    exact hne (hrun.collisionFree.runStore.hashed_inj hx hy heq)
  have hleR : GroupStoreLe R R' := by
    show GroupStoreLe (Rs g) (Rs (g + 1))
    rw [hrun.rsDef g, hrun.rsDef (g + 1)]
    exact groupStore'_mono_og hrun.basisLoaded hg6
  have hleE' : GroupStoreLe R' E₀ := by
    show GroupStoreLe (Rs (g + 1)) E₀
    rw [hrun.rsDef (g + 1)]
    exact groupStore'_loaded_og hrun.basisLoaded (by omega)
  have hle1 : GroupStoreLe R R₁ := closureStoreOf_le_left_og hleR
  have hle1E : GroupStoreLe R₁ E₀ :=
    ⟨fun x lc h => hleE'.1 x lc (closureStoreOf_le_right_og.1 x lc h),
     fun x b h => hleE'.2 x b (closureStoreOf_le_right_og.2 x b h)⟩
  have hblobs1E : ∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b := by
    intro x b hbE
    show (Rs (g + 1)).blobs.get? x = some b
    rw [hrun.rsDef (g + 1), groupStore'_above_og (by omega)]
    exact hbE
  have hreadsDownE : ∀ x ci₀, (recordOf R₁ x).isSome = true → Reads t E₀ x ci₀ → Reads t R₁ x ci₀ :=
    fun x ci₀ hx hr =>
      Binding.reads_of_closed_sub ht htwf (fun _ _ => recordOf_of_storeLe_og hle1E)
        hF.usedClosed₁ hblobs1E hx hr
  have hreadsDownR : ∀ x ci₀, (recordOf R x).isSome = true → Reads t R₁ x ci₀ → Reads t R x ci₀ := by
    intro x ci₀ hx hr
    by_cases h6 : g = 6
    · have hR6 : R = basisStore := by
        show Rs g = basisStore
        rw [h6, hrun.rsDef 6, groupStore'_six_og]
      let Rblobs : Ixon.Env := { basisStore with blobs := R₁.blobs }
      have hclB : UsedClosed Rblobs := by
        have hcl6 : UsedClosed basisStore := hR6 ▸ hb.shape.usedClosed
        exact hcl6
      have hrMid : Reads t Rblobs x ci₀ :=
        Binding.reads_of_closed_sub (R := Rblobs) ht htwf
          (fun y c hy => recordOf_of_storeLe_og hle1 (by show recordOf R y = some c; rw [hR6]; exact hy))
          hclB (fun _ _ h => h) (by show (recordOf basisStore x).isSome = true; rwa [← hR6]) hr
      rw [hR6]
      exact readsIn_litFree_og (fun _ _ => basisStore_litFree_og) hrMid
    · have hblobsR : ∀ y b, R₁.blobs.get? y = some b → R.blobs.get? y = some b := by
        intro y b hb1
        have hbE : E₀.blobs.get? y = some b := hle1E.2 y b hb1
        show (Rs g).blobs.get? y = some b
        rw [hrun.rsDef g, groupStore'_above_og (by omega)]
        exact hbE
      exact Binding.reads_of_closed_sub ht htwf (fun _ _ => recordOf_of_storeLe_og hle1)
        hb.shape.usedClosed hblobsR hx hr
  have hfam_spec : ∀ B rb, fam B = some rb →
      IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B ∧
      ordinaryFamOf calls bAddr t g B = some rb := by
    intro B rb hfb
    dsimp only [fam, ordinaryGroupFam] at hfb
    split at hfb
    · next hM => exact ⟨hM, hfb⟩
    · cases hfb
  have hfamRec : ∀ B rb, fam B = some rb →
      ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs ∧ 1 < rs.size ∧
        recordOf R₁ rb = some crb ∧ GroupNew R R₁ rb := by
    intro B rb hfb
    obtain ⟨hM, hof⟩ := hfam_spec B rb hfb
    obtain ⟨_, _, _, _, _, _, _, _, owner, recAddr, _, _, _, _, _, _, hrecEq, hchk,
      ⟨recBytes, c, hHash, hBlake, hSz, hDe⟩, _⟩ := ordinaryFamOf_spec hof
    obtain ⟨rb', hof', hnewRb'⟩ := hM.2.2.2
    have hrbEq : rb = rb' := Option.some.inj (hof.symm.trans hof')
    subst hrbEq
    obtain ⟨crb, hcrb1⟩ := Option.isSome_iff_exists.mp hnewRb'.1
    have hcrbE : recordOf E₀ rb = some crb := recordOf_of_storeLe_og hle1E hcrb1
    rw [← hrecEq] at hcrbE hcrb1 hnewRb' ⊢
    obtain ⟨rs, hR, hGt1⟩ :=
      ordinaryFamRecRecord_of_checkedRecord hrun.collisionFree.runStore
        hrun.collisionFree.hashedStored hcrbE hchk hnoColl
    exact ⟨crb, rs, hR, hGt1, hcrb1, hnewRb'⟩
  have hfamUnclaimed : ∀ B rb, fam B = some rb → Unclaimed fam B := by
    intro B rb hfb B' hfb'
    have hind : OrdinaryIndBlock E₀ B := (hfam_spec B rb hfb).1.2.1
    obtain ⟨crb', rs', hR', hGt1, _, _⟩ := hfamRec B' B hfb'
    exact hR'.not_indBlock (by omega) hind
  have htwin_spec : ∀ rb' B, twin rb' = some B →
      GroupNew R R₁ rb' ∧ Unclaimed fam rb' ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      IsGroupTwinOf calls bAddr t E₀ g B rb' := by
    intro rb' B htw
    dsimp only [twin, ordinaryGroupTwin] at htw
    split at htw
    · next hT =>
      have heq : Classical.choose hT.2.2.2 = B := Option.some.inj htw
      rw [← heq]
      exact ⟨hT.1, hT.2.1, hT.2.2.1, Classical.choose_spec hT.2.2.2⟩
    · cases htw
  have htwinFamNone : ∀ rb' B, twin rb' = some B → fam rb' = none := by
    intro rb' B htw
    obtain ⟨_, _, ⟨crb', rs', hR', hne⟩, _⟩ := htwin_spec rb' B htw
    cases hfb : fam rb' with
    | none => rfl
    | some rb =>
      have hind : OrdinaryIndBlock E₀ rb' := (hfam_spec rb' rb hfb).1.2.1
      exact (hR'.not_indBlock (Nat.pos_of_ne_zero hne) hind).elim
  have hNewMem : ∀ a, GroupNew R R₁ a → a ∈ E₀.consts.toList.map (·.1) := by
    intro a ha
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha.1
    exact recordOf_mem_keys_og (recordOf_of_storeLe_og hle1E hc)
  have hEdgeClosed : ∀ u v, OrdinaryGroupRankEdge t env E₀ R R₁ fam twin u v →
      u ∈ E₀.consts.toList.map (·.1) ∧ v ∈ E₀.consts.toList.map (·.1) := by
    intro u v he
    rcases he with ⟨hv, _, hu, _, _⟩ | ⟨rb, _, hfv, _, _, _, hu, _, _, _⟩ | ⟨htw, rb, hfu⟩
    · exact ⟨hNewMem u hu, hNewMem v hv⟩
    · exact ⟨hNewMem u hu, hNewMem v (hfam_spec v rb hfv).1.1⟩
    · exact ⟨hNewMem u (hfam_spec u rb hfu).1.1, hNewMem v (htwin_spec v u htw).1⟩
  obtain ⟨rank, hrank⟩ :=
    exists_rank_of_acyclic (E₀.consts.toList.map (·.1))
      (OrdinaryGroupRankEdge t env E₀ R R₁ fam twin) hEdgeClosed hF.acyclic
  refine ⟨rank, fam, twin, ?_, ?_⟩
  · -- `OrdinaryGroupGraph`
    refine
      { usedClosed := hF.usedClosed
        usedClosed₁ := hF.usedClosed₁
        readsDownE := hreadsDownE
        readsDownR := hreadsDownR
        newInLogic := hF.newInLogic
        newNotAxiom := hF.newNotAxiom
        newNotQuot := hF.newNotQuot
        newProjMember := hF.newProjMember
        rankUsed := fun A x hnewA hUA hused hok => by
          by_cases hst : StoredAt t env x
          · exact Or.inl hst
          · rcases hF.usedOwner A x hnewA hUA hused hok with hst' | hself | ⟨D, hnewD, hUD, hownD, hne⟩
            · exact Or.inl hst'
            · exact Or.inr (Or.inl hself)
            · have hEdge : OrdinaryGroupRankEdge t env E₀ R R₁ fam twin D A :=
                Or.inl ⟨hnewA, hUA, hnewD, hUD, x, hused, hok, hst, hownD, hne⟩
              exact Or.inr (Or.inr ⟨D, hnewD, hUD, hrank D A hEdge, hownD⟩)
        famNew := fun B rb hfb => by
          obtain ⟨⟨hnewB, hIndB, ⟨cb, hcb, hlog, x, hx, hns⟩, _⟩, _⟩ := hfam_spec B rb hfb
          obtain ⟨cbE, ms, hcbE, hms, _, _⟩ := hIndB
          have hEqC : cb = cbE :=
            Option.some.inj ((recordOf_of_storeLe_og hle1E hcb).symm.trans hcbE)
          have hkind : UnitKind cb := Or.inr (Or.inr ⟨ms, hEqC ▸ hms⟩)
          exact ⟨hnewB, hfamUnclaimed B rb hfb, cb, hcb, hlog, hkind, x, hx, hns⟩
        famRecord := fun B rb hfb => by
          obtain ⟨crb, rs, hR, _, hcrb1, hnewRb⟩ := hfamRec B rb hfb
          exact ⟨crb, rs, hR, hcrb1, hnewRb⟩
        famInj := hF.famInj
        famFresh := hF.famFresh
        famClosed := fun B rb x hfb hused hok => by
          by_cases hst : StoredAt t env x
          · exact Or.inl hst
          · rcases hF.famUsedOwner B rb x hfb hused hok with
              hst' | hB | hrb | ⟨D, hnewD, hUD, hownD, hne⟩
            · exact Or.inl hst'
            · exact Or.inr (Or.inl hB)
            · exact Or.inr (Or.inr (Or.inl hrb))
            · have hEdge : OrdinaryGroupRankEdge t env E₀ R R₁ fam twin D B :=
                Or.inr (Or.inl ⟨rb, x, hfb, hused, hok, hst, hnewD, hUD, hownD, hne⟩)
              exact Or.inr (Or.inr (Or.inr ⟨D, hnewD, hUD, hrank D B hEdge, hownD⟩))
        twinBlock := fun rb' B htw => by
          cases hfb : fam B with
          | none => exact Or.inr rfl
          | some rb =>
            have hU := (htwin_spec rb' B htw).2.1
            have hne : rb' ≠ rb := fun hEq => hU B (hEq ▸ hfb)
            have hEdge : OrdinaryGroupRankEdge t env E₀ R R₁ fam twin B rb' :=
              Or.inr (Or.inr ⟨htw, rb, hfb⟩)
            exact Or.inl ⟨rb, rfl, hne, hrank B rb' hEdge⟩
        twinNew := fun rb' B htw =>
          ⟨(htwin_spec rb' B htw).1, (htwin_spec rb' B htw).2.1, htwinFamNone rb' B htw⟩
        twinRecord := fun rb' B htw => (htwin_spec rb' B htw).2.2.1
        keptInClosure := hF.keptInClosure
        roleUnitOldStored := hF.roleUnitOldStored
        opsOwn := hF.opsOwn
        levelsParams := hF.levelsParams
        famModeled := hF.famModeled }
  · -- `OrdinaryGroupStepFacts`
    exact
      { famGate := fun B rb hfb => hrun.gates g hg6 _hg B rb (hfam_spec B rb hfb).2
        famCall := fun B rb hfb => (ordinaryFamOf_spec (hfam_spec B rb hfb).2).2.2
        twinCall := fun rb' B htw => (htwin_spec rb' B htw).2.2.2 }

/-! ## Section 4: Scoped wrapper arity, permutation-generalized twin steps, and stored twins -/

/-- A wrapper key `w` was observed at arity `n` by `Ingress::get_ci` (returning a `Defn` value)
and `KernelCheck::lam_first_arity` (returning `(1, n)`). -/
def WrapperObservedOg (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (w : KKey) (n : Nat) : Prop :=
  ∃ (a : ByteAddr) (addr ptr nl ty val saf hint : SV)
    (h h_ci h_la : Heap F) (cs_ci cs_la : List (Call F)),
    Core.keyOf t (ixAddr a) = w ∧
    AddressRef h a addr ∧
    ObsFn Obs.W "Ingress::get_ci" [addr] h ptr h_ci cs_ci ∧
    (∀ cl ∈ cs_ci, cl ∈ calls) ∧
    loadValue h_ci ptr = .ok (.construct Core.kciEnum "Defn" [nl, ty, val, saf, hint]) ∧
    (⟨"KernelCheck::lam_first_arity", [val, .field 0], h_ci⟩ : Call F) ∈ calls ∧
    ObsFn Obs.W "KernelCheck::lam_first_arity" [val, .field 0] h_ci
      (.tuple [.field 1, .field (n : F)]) h_la cs_la ∧
    (∀ cl ∈ cs_la, cl ∈ calls) ∧
    n < 549755813888

private theorem tm_lam_descent_og {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p w20 xb xm : SV} {steps : Nat}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct Core.kexprEnum "Lam" [w20, xb, xm]))
    (hdesc : RomBound.HeapDescent h (.enum Core.kexprEnum) xb steps) :
    RomBound.HeapDescent h (.enum Core.kexprEnum) p (steps + 1) := by
  cases hE with
  | @lam _ addr tp bp lp _ _ _ cell _ _ _ =>
    obtain ⟨_, hxs⟩ := Core.load_cell cell ld
    injection hxs with h1 hxs; injection hxs with h2 _
    subst h1 h2
    exact .down cell (by simp) (by simp [RomBound.cellArgs]) hdesc
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    exact False.elim (Core.load_cell_ne cell ld (by decide))

private theorem tm_ptr_descent_zero_og {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p : SV}
    (hE : Core.Tm κ d Γ h k E p) :
    RomBound.HeapDescent h (.enum Core.kexprEnum) p 0 := by
  cases hE with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp)

private theorem lam_first_arity_go_og {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs → fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SV),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps →
          n + steps < 549755813888) →
        Core.Tm κ 0 Γ h n E xv →
        ∃ k_out steps : Nat,
          xk = .field (k_out : F) ∧
          k_out = n + steps ∧
          RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps ∧
          lamFirstArity E n = some k_out ∧
          h' = h :=
  ObsFn.strong_induction (world := Obs.W)
    (fun fname args h r h' cs => fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SV),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps →
          n + steps < 549755813888) →
        Core.Tm κ 0 Γ h n E xv →
        ∃ k_out steps : Nat,
          xk = .field (k_out : F) ∧
          k_out = n + steps ∧
          RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps ∧
          lamFirstArity E n = some k_out ∧
          h' = h)
    (fun fname args h r h' cs ev ih hfn n E xv xk hargs hr hbnd_desc hE => by
      subst hfn hargs hr
      match Obs.«KernelCheck::lam_first_arity».obs ev with
      | .Lam_Succ_other (he118 := he) ..
      | .Lam_other (he141 := he) ..
      | .BVar_n0 (he186 := he) ..
      | .BVar_other_other (he264 := he) ..
      | .other (he287 := he) .. =>
        injection he with hxs; injection hxs with h01 _
        exact absurd (Aiur.Value.field.inj h01) one_ne_zero
      | .Lam_Succ_Zero (w20 := w20) (x_b := xb) (x_m := xm) (x_z := xz)
          (cs82 := cs82) (v86 := v86)
          (ld12 := ld12) (ld47 := ld47) (ld71 := ld71)
          (op107 := op107) (ev84 := ev84) (hc109 := hc109) =>
        subst hc109
        obtain ⟨T, B, ℓ, rfl, _, hB, hℓ⟩ := hE.lam_of_load ld12
        obtain ⟨u, rfl, hu⟩ := Levels.rep_succ_of_load hℓ ld47
        obtain rfl := Levels.rep_zero_of_load hu ld71
        have hv86 : v86 = .field ((n + 1 : Nat) : F) := Decl.evalBinOp_add_one n op107
        rw [hv86] at ev84
        have hbnd_b : ∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xb steps →
            (n + 1) + steps < 549755813888 := by
          intro steps hdb
          have hlt := hbnd_desc (steps + 1) (tm_lam_descent_og hE ld12 hdb)
          omega
        obtain ⟨k_out, steps, hxk, hk_eq, hdb, hlam, hh⟩ :=
          ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega)
            ev84 rfl (n + 1) B xb xk rfl rfl hbnd_b hB
        refine ⟨k_out, steps + 1, hxk, by omega, tm_lam_descent_og hE ld12 hdb, ?_, hh⟩
        simpa [lamFirstArity, Core.bmeta, Level.zeronessOf] using hlam
      | .BVar_other_n0 (x_i := xi) (y215 := y215)
          (ld12 := ld12) (hne201 := hne201) (op230 := op230) (op221 := op221)
          (he240 := he240) (he254 := he254) .. =>
        injection he240 with hxs; injection hxs with _ hxs; injection hxs with hxk _
        have hxk' : xk = .field (n : F) := hxk
        cases n with
        | zero => exact absurd rfl hne201
        | succ m =>
          have hy215 : y215 = .field (m : F) := Decl.evalBinOp_sub_succ m op230
          obtain ⟨i_f, rfl, _, hbvar⟩ := hE.bvar_of_load ld12
          rcases hbvar with ⟨hi_lt, rfl⟩ | ⟨_, hbad, _⟩
          · rw [hy215] at op221
            simp only [evalBinOp, Except.ok.injEq, Aiur.Value.field.injEq] at op221
            have hif : i_f = (m : F) := sub_eq_zero.mp op221
            have hn_lt : m + 1 < 549755813888 := by
              have := hbnd_desc 0 (tm_ptr_descent_zero_og hE)
              omega
            have hval_i : ZMod.val i_f = m := by
              rw [hif]
              exact ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : m < 549755813888) (by decide))
            refine ⟨m + 1, 0, hxk', by omega, tm_ptr_descent_zero_og hE, ?_, he254⟩
            simp [lamFirstArity, hval_i]
          · omega)

/-- **Observed wrapper arity gives `Ix.Kernel.Semantics.wrapperArity cS.env.find?`** directly
from `Core.ScopedLoadFacts cS` and `Core.CoreGood cS calls` (no `Decl.PrefixInv` needed). -/
theorem wrapperArity_of_observed_scoped {cS : ScopedCtx} {calls : List (Call F)}
    {w : KKey} {n : Nat}
    (hlf : Core.ScopedLoadFacts cS) (hgood : Core.CoreGood cS calls)
    (hall : ∀ cl, cS.allowed cl)
    (hκ : ∀ a : ByteAddr, Core.keyOf cS.t (ixAddr a) = w → cS.κ (ixAddr a) = w)
    (hne : w ≠ Core.unresolvedKey)
    (hobs : WrapperObservedOg calls cS.t w n) :
    wrapperArity cS.env.find? w = some n := by
  obtain ⟨a, addr, ptr, nl, ty, val, saf, hint, h0, h_ci, h_la, cs_ci, cs_la,
    hk, ha, ev_ci, hs_ci, hld, hcl_la, ev_la, hs_la, hn_lt⟩ := hobs
  have hκa : cS.κ (ixAddr a) = w := hκ a hk
  have hne' : cS.κ (ixAddr a) ≠ Core.unresolvedKey := hκa ▸ hne
  have hg_ci : Core.CoreGood cS cs_ci := hgood.sub hs_ci
  obtain ⟨ci, hfind_ci, p_v, hp_ld, hci_rep⟩ :=
    hlf.getCI addr ptr h0 h_ci cs_ci a ev_ci (hall _) hne' hg_ci ha
  rw [hκa] at hfind_ci
  rw [hp_ld] at hld
  injection hld with hv_eq
  subst hv_eq
  obtain ⟨cv, V, hn_hint, rfl, _, hV⟩ := Core.CIRep.defn_inv hci_rep
  have hbnd_la : ∀ steps, RomBound.HeapDescent h_ci (.enum Core.kexprEnum) val steps →
      0 + steps < 549755813888 := by
    intro steps hdesc
    have hlt := RomBound.bounded_descent_lt hgood.bounded hcl_la List.mem_cons_self hdesc
    simpa using hlt
  obtain ⟨k_out, steps, hxk, hk_steps, hdesc_v, hlam_pos, -⟩ :=
    lam_first_arity_go_og _ _ _ _ _ _ ev_la rfl 0 (Core.posOf cv.levelParams V) val (.field (n : F))
      rfl rfl hbnd_la (hV 0 (fun _ => default))
  rw [Decl.lamFirstArity_posOf] at hlam_pos
  have hk_lt : k_out < 549755813888 := by
    have := hbnd_la steps hdesc_v; omega
  have hkeq : k_out = n := by
    have hf : (n : F) = (k_out : F) := Aiur.Value.field.inj hxk
    have h1 : (n : F).val = n := ZMod.val_natCast_of_lt (Nat.lt_trans hn_lt (by decide))
    have h2 : (k_out : F).val = k_out := ZMod.val_natCast_of_lt (Nat.lt_trans hk_lt (by decide))
    have hv := congrArg ZMod.val hf
    omega
  subst hkeq
  simp [wrapperArity, hfind_ci, hlam_pos]

/-- Canonical-to-twin key renaming function built from a list of `TwinRecPart` witnesses:
maps each `w.kC` to `w.cvW.name` and leaves all other keys fixed. -/
def twinRenameOf (ws : List (TwinRecPart .anon)) (k : Key .anon) : Key .anon :=
  match ws.find? (fun w => w.kC == k) with
  | some w => w.cvW.name
  | none => k

theorem twinRenameOf_spec (ws : List (TwinRecPart .anon)) (k : Key .anon) :
    twinRenameOf ws k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ twinRenameOf ws k = w'.cvW.name := by
  unfold twinRenameOf
  cases hf : ws.find? (fun w => w.kC == k) with
  | none => exact Or.inl rfl
  | some w =>
    have hmem : w ∈ ws := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    exact Or.inr ⟨w, hmem, (beq_iff_eq.mp heq).symm, rfl⟩

/-- Permutation-generalized per-slot ordinary twin-recursor observations: accepts any
`w.cvW.levelParams.Perm (List.range rnl)` and `Core.posOf w.cvW.levelParams tyA` (handling
large-eliminator recursors `nl₀ :: List.range nl₀` via
`OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots_perm`). -/
structure OrdinaryTwinSlotObsPerm (cS : ScopedCtx) (calls : List (Call F))
    (rc block recBlock originals flat own family count np bnl off : SV)
    (hStart hEnd : Heap F) (t : RoleTable) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant)
    (ws : List (TwinRecPart .anon)) (j : Nat) (w : TwinRecPart .anon)
    (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr) : Prop where
  modelNone : w.model? = none
  cvW'Eq : w.cvW' = { w.cvW with type := tyA }
  keyFromConst : ∃ x, ConstAddrOf A c x ∧ w.cvW.name = keyOf t x ∧
    ∃ ci₀, Reads t E₀ x ci₀ ∧ StoredAs (.recInfo w.cvW' w.mI w.rP w.rulesW') ci₀
  rnlLt : rnl < 4294967296
  lpsPerm : w.cvW.levelParams.Perm (List.range rnl)
  unres : reservedBasisNames.contains w.cvW.name = false
  nproj : w.cvW.name.isProjFnShape = false
  lb : w.cvW.type.looseBVarsBounded 0 = true
  nfv : w.cvW.type.hasFvar = false
  ann : rulesJ.annot cS.env 0 w.cvW.type tyA
  resA : tyA.constsResolve cS.env = true
  slotFacts : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
    j slotAddr hStart hEnd
  slotRep : ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
    Heap.Extends hStart h →
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
    loadValue m₁ x = .ok ci →
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
    ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
      (.field (j : F)) ci m₁ m₂ →
    nl' = .field (rnl : F) ∧
      ∃ Γ, Decl.TmExact cS.κ 0 Γ m₁ 0 (Core.posOf w.cvW.levelParams tyA) ty
  letFreeTy : letFree tyA = true
  canonFind : cS.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC)
  lpsCanon : w.cvW.levelParams = w.cvC.levelParams
  majorAgree : ∀ bsW domW bodyW bmW,
    tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
    ∃ bsC domC bodyC bmC,
      w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
      domW.getAppFn = domC.getAppFn ∧
      domW.getAppArgs = domC.getAppArgs
  typeWrap : ∃ tyG : Expr .anon,
    WrapRel cS.env.find? tyG w.cvC.type ∧
    WrapRel cS.env.find? tyG tyA ∧
    (tyG = w.cvC.type ∨
      (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
        tyG.constsResolve cS.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
        ∃ sty, rulesJ.infer cS.env 0 tyG sty) ∨
      SymWrapT cS.env.find? w.cvC.type tyA)
  rulesLen : w.rulesW.length = w.rulesW'.length
  rulesTwin : Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
    TwinRuleJ rulesJ cS.env ⟨twinProv ws ++ cS.env.consts⟩ (twinRenameOf ws)
      w.cvW.name w.cvC.levelParams { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
    (w.rulesW.zip w.rulesW') w.rulesC

/-- **Discharges `UniformTwinStep`** directly from permutation-generalized slot observations
(`OrdinaryTwinSlotObsPerm`) via `OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots_perm` and
`uniformEnvInv_of_twinRun`. -/
theorem ordinaryTwinStep_of_perm
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    (hobs : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (cS : ScopedCtx)
        (rc block recBlock originals flat own family count np bnl off : SV)
        (hStart hEnd : Heap F) (ws : List (TwinRecPart .anon)),
        cS.env = env ∧
        Core.RCRep cS.t cS.lim hStart rc ∧
        Core.CoreEnvFacts cS.toCtx ∧
        Core.ScopedLoadFacts cS ∧
        Core.CoreGood cS calls ∧
        ws ≠ [] ∧
        ((twinRecs ws).map (·.name)).Nodup ∧
        (∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
          ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
            OrdinaryTwinSlotObsPerm cS calls rc block recBlock originals flat own family count np bnl off
              hStart hEnd t E₀ A c ws j w slotAddr rnl tyA) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w ∧ w.cvW.name = keyOf t x)) :
    UniformTwinStep.{u} t envT E₀ A c rb crb := by
  intro env hext hinv hrefs hrbStored hfresh
  obtain ⟨cS, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, ws, henvEq, hrc, hef, hlf, hgood, hne, hnd, hslots, hcover⟩ :=
    hobs env hext hinv hrefs hrbStored hfresh
  let declBlock : List (ConstantInfo .anon) :=
    ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW)
  have hnonAux : ∀ ci ∈ declBlock, Decl.NonAuxKey ci.name := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hslots j w hj
    obtain ⟨x, _, hname, _⟩ := hs.keyFromConst
    change Decl.NonAuxKey w.cvW.name
    rw [hname]
    intro k s h; unfold keyOf at h; cases hf : t.bound.find? (fun p => p.2 == x) <;> (rw [hf] at h; cases h)
  have hnone : ∀ w ∈ ws, w.model? = none := by
    intro w hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hslots j w hj
    exact hs.modelNone
  have hslots' : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        w.cvW' = { w.cvW with type := tyA } ∧
        rnl < 4294967296 ∧
        w.cvW.levelParams.Perm (List.range rnl) ∧
        cS.env.find? w.cvW.name = none ∧
        reservedBasisNames.contains w.cvW.name = false ∧
        w.cvW.name.isProjFnShape = false ∧
        w.cvW.type.looseBVarsBounded 0 = true ∧
        w.cvW.type.hasFvar = false ∧
        rulesJ.annot cS.env 0 w.cvW.type tyA ∧
        tyA.constsResolve cS.env = true ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd ∧
        (∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
          Heap.Extends hStart h →
          ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
            (.field (j : F)) ci m₁ m₂ →
          nl' = .field (rnl : F) ∧
            ∃ Γ, Decl.TmExact cS.κ 0 Γ m₁ 0 (Core.posOf w.cvW.levelParams tyA) ty) ∧
        letFree tyA = true ∧
        cS.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
        w.cvW.levelParams = w.cvC.levelParams ∧
        (∀ bsW domW bodyW bmW,
          tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
          ∃ bsC domC bodyC bmC,
            w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
            domW.getAppFn = domC.getAppFn ∧
            domW.getAppArgs = domC.getAppArgs) ∧
        (∃ tyG : Expr .anon,
          WrapRel cS.env.find? tyG w.cvC.type ∧
          WrapRel cS.env.find? tyG tyA ∧
          (tyG = w.cvC.type ∨
            (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
              tyG.constsResolve cS.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
              ∃ sty, rulesJ.infer cS.env 0 tyG sty) ∨
            SymWrapT cS.env.find? w.cvC.type tyA)) ∧
        w.rulesW.length = w.rulesW'.length ∧
        Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
          TwinRuleJ rulesJ cS.env ⟨twinProv ws ++ cS.env.consts⟩ (twinRenameOf ws)
            w.cvW.name w.cvC.levelParams { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
          (w.rulesW.zip w.rulesW') w.rulesC := by
    intro j w hj
    obtain ⟨slotAddr, rnl, tyA, hs⟩ := hslots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    have hfr : cS.env.find? w.cvW.name = none := by rw [henvEq, hname]; exact hfresh x hx
    exact ⟨slotAddr, rnl, tyA, hs.cvW'Eq, hs.rnlLt, hs.lpsPerm, hfr, hs.unres, hs.nproj, hs.lb,
      hs.nfv, hs.ann, hs.resA, hs.slotFacts, hs.slotRep, hs.letFreeTy, hs.canonFind, hs.lpsCanon,
      hs.majorAgree, hs.typeWrap, hs.rulesLen, hs.rulesTwin⟩
  have hrun : DeclRecTwinRunJ rulesJ env declBlock ⟨twinRecs ws ++ env.consts⟩ := by
    have hrun' := declRecTwinRunJ_of_scopedRecSlots_perm (c := cS) (declBlock := declBlock)
      (f := twinRenameOf ws)
      (henvEq ▸ hinv.clean) (henvEq ▸ hinv.storeInv.store) (henvEq ▸ hinv.lvClauses.1)
      (henvEq ▸ Typing.LvClauses.storeAr hinv.lvClauses) hrc hef hlf hgood hne rfl hnone hnd
      (twinRenameOf_spec ws) hslots'
    simpa only [henvEq] using hrun'
  have hfreshNew : ∀ ci ∈ twinRecs ws, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hslots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    simp only [ConstantInfo.name, hs.cvW'Eq, hname]
    exact hfresh x hx
  refine ⟨twinRecs ws, hnd, hfreshNew,
    uniformEnvInv_of_twinRun hinv hnonAux hrun hnd hfreshNew, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, w, hj, hname⟩ := hcover x hx
    obtain ⟨_, _, _, hs⟩ := hslots j w hj
    obtain ⟨x', _, hname', ci₀, hreads, hst⟩ := hs.keyFromConst
    have hxEq : x = x' := by
      have htwf : t.wf = true := hinv.tableWf
      unfold Ix.Kernel.RoleTable.wf at htwf
      cases hchk : t.check with
      | error _ => rw [hchk] at htwf; cases htwf
      | ok _ => exact Assembly.keyOf_injective hchk (hname.symm.trans hname')
    subst hxEq
    have hmem : ConstantInfo.recInfo w.cvW' w.mI w.rP w.rulesW' ∈ twinRecs ws :=
      List.mem_map.mpr ⟨w, List.mem_of_getElem? hj, rfl⟩
    exact ⟨.recInfo w.cvW' w.mI w.rP w.rulesW', hmem, ci₀,
      by simp only [ConstantInfo.name, hs.cvW'Eq]; exact hname, hreads, hst⟩
  · intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hslots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    exact Or.inl ⟨x, hx, by simp only [ConstantInfo.name, hs.cvW'Eq]; exact hname⟩

/-- **Discharges `hTwinStored` (`UniformUnitStep` when `fam B = none`) directly from
`StoredOrdinaryFamilies`**: looks up `B`'s already-stored canonical family record `rb` via
`hsf.selected`, extracts `∀ x, ConstAddrOf rb crb x → StoredAt t envT x` via `hsf.recStored`,
and runs the twin step against `(rb, crb)`. -/
theorem ordinaryTwinStored_of_storedFams
    {t : RoleTable} {R E₀ : Ixon.Env} {envT : Env .anon}
    {famOf : _root_.Address → Option _root_.Address}
    {A B : _root_.Address} {c cb : Ixon.Constant}
    (hsf : StoredOrdinaryFamilies t R envT famOf)
    (hRB : recordOf R B = some cb)
    (hroute : Route.blockRoute R B = some true)
    (hBstored : ∀ x, ConstAddrOf B cb x → StoredAt t envT x)
    (htwin : ∀ rb crb, famOf B = some rb → recordOf R rb = some crb →
      UniformTwinStep.{u} t envT E₀ A c rb crb) :
    UniformUnitStep.{u} t envT E₀ A c := by
  obtain ⟨rb, hfb⟩ := hsf.selected B cb hRB hroute hBstored
  obtain ⟨_, _, crb, _, _, hfam⟩ := hsf.family B rb hfb
  have hrbStored : ∀ x, ConstAddrOf rb crb x → StoredAt t envT x :=
    hsf.recStored B rb crb hfb hfam.record.record
  have hstep := htwin rb crb hfb hfam.record.record
  intro env hext hinv hrefs hfresh
  exact hstep env hext hinv hrefs (fun x hx => by
    obtain ⟨ci, hci, hname⟩ := hrbStored x hx
    unfold Env.find?
    exact List.find?_isSome.mpr ⟨ci, hext ci hci, by simpa using hname⟩) hfresh

/-- Per-slot ordinary twin-recursor observations for one member `j` of a twin recursor block
`(A, c)` against its canonical recursor block `(rb, crb)`, using `OrdinaryTwinStep`
(`ScopedRecSlotFacts`, `ScopedMajorFacts`, `WrapRel`, `SymWrapT`). -/
structure OrdinaryTwinSlotObs (cS : ScopedCtx) (calls : List (Call F))
    (rc block recBlock originals flat own family count np bnl off : SV)
    (hStart hEnd : Heap F) (t : RoleTable) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant)
    (ws : List (TwinRecPart .anon)) (j : Nat) (w : TwinRecPart .anon)
    (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr) : Prop where
  modelNone : w.model? = none
  cvW'Eq : w.cvW' = { w.cvW with type := tyA }
  keyFromConst : ∃ x, ConstAddrOf A c x ∧ w.cvW.name = keyOf t x ∧
    ∃ ci₀, Reads t E₀ x ci₀ ∧ StoredAs (.recInfo w.cvW' w.mI w.rP w.rulesW') ci₀
  rnlLt : rnl < 4294967296
  lpsEq : w.cvW.levelParams = List.range rnl
  unres : reservedBasisNames.contains w.cvW.name = false
  nproj : w.cvW.name.isProjFnShape = false
  lb : w.cvW.type.looseBVarsBounded 0 = true
  nfv : w.cvW.type.hasFvar = false
  ann : rulesJ.annot cS.env 0 w.cvW.type tyA
  resA : tyA.constsResolve cS.env = true
  slotFacts : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
    j slotAddr hStart hEnd
  slotRep : ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
    Heap.Extends hStart h →
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
    loadValue m₁ x = .ok ci →
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
    ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
      (.field (j : F)) ci m₁ m₂ →
    nl' = .field (rnl : F) ∧ ∃ Γ, Decl.TmExact cS.κ 0 Γ m₁ 0 tyA ty
  letFreeTy : letFree tyA = true
  canonFind : cS.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC)
  lpsCanon : w.cvW.levelParams = w.cvC.levelParams
  majorAgree : ∀ bsW domW bodyW bmW,
    tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
    ∃ bsC domC bodyC bmC,
      w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
      domW.getAppFn = domC.getAppFn ∧
      domW.getAppArgs = domC.getAppArgs
  typeWrap : ∃ tyG : Expr .anon,
    WrapRel cS.env.find? tyG w.cvC.type ∧
    WrapRel cS.env.find? tyG tyA ∧
    (tyG = w.cvC.type ∨
      (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
        tyG.constsResolve cS.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
        ∃ sty, rulesJ.infer cS.env 0 tyG sty) ∨
      SymWrapT cS.env.find? w.cvC.type tyA)
  rulesLen : w.rulesW.length = w.rulesW'.length
  rulesTwin : Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
    TwinRuleJ rulesJ cS.env ⟨twinProv ws ++ cS.env.consts⟩ (twinRenameOf ws)
      w.cvW.name w.cvC.levelParams { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
    (w.rulesW.zip w.rulesW') w.rulesC

private theorem keyOf_nonAuxKey_og (t : RoleTable) (x : _root_.Address) :
    Decl.NonAuxKey (keyOf t x) := by
  intro k s h
  unfold keyOf at h
  cases hf : t.bound.find? (fun p => p.2 == x) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; cases h

/-- **Discharges `UniformTwinStepBridge`** (for both the typing half `hTwinStep` and binding
groups) from ordinary twin-recursor slot observations, automatically constructing `declBlock`,
the canonical-to-twin key renaming `twinRenameOf ws`, `Decl.NonAuxKey`, `w.model? = none`,
freshness from `hfresh`, and `Reads`/`StoredAs` coverage. -/
theorem ordinaryTwinStepBridge_of_ordinary
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    (hobs : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (cS : ScopedCtx)
        (rc block recBlock originals flat own family count np bnl off : SV)
        (hStart hEnd : Heap F) (ws : List (TwinRecPart .anon)),
        cS.env = env ∧
        Core.RCRep cS.t cS.lim hStart rc ∧
        Core.CoreEnvFacts cS.toCtx ∧
        Core.ScopedLoadFacts cS ∧
        Core.CoreGood cS calls ∧
        ws ≠ [] ∧
        ((twinRecs ws).map (·.name)).Nodup ∧
        (∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
          ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
            OrdinaryTwinSlotObs cS calls rc block recBlock originals flat own family count np bnl off
              hStart hEnd t E₀ A c ws j w slotAddr rnl tyA) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w ∧ w.cvW.name = keyOf t x)) :
    UniformTwinStepBridge.{u} calls t envT E₀ A c rb crb where
  step env hext hinv hrefs hrbStored hfresh := by
    obtain ⟨cS, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
      hStart, hEnd, ws, henvEq, hrc, hef, hlf, hgood, hne, hnd, hslots, hcover⟩ :=
      hobs env hext hinv hrefs hrbStored hfresh
    let declBlock : List (ConstantInfo .anon) :=
      ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW)
    refine ⟨cS, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
      hStart, hEnd, declBlock, ws, twinRenameOf ws, henvEq, ?_, hrc, hef, hlf, hgood, hne, rfl,
      ?_, hnd, twinRenameOf_spec ws, ?_, ?_, ?_⟩
    · intro ci hci
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨_, _, _, hs⟩ := hslots j w hj
      obtain ⟨x, _, hname, _⟩ := hs.keyFromConst
      change Decl.NonAuxKey w.cvW.name
      rw [hname]
      exact keyOf_nonAuxKey_og t x
    · intro w hw
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨_, _, _, hs⟩ := hslots j w hj
      exact hs.modelNone
    · intro j w hj
      obtain ⟨slotAddr, rnl, tyA, hs⟩ := hslots j w hj
      obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
      have hfr : cS.env.find? w.cvW.name = none := by
        rw [henvEq, hname]
        exact hfresh x hx
      exact ⟨slotAddr, rnl, tyA, hs.cvW'Eq, hs.rnlLt, hs.lpsEq, hfr, hs.unres,
        hs.nproj, hs.lb, hs.nfv, hs.ann, hs.resA, hs.slotFacts, hs.slotRep, hs.letFreeTy,
        hs.canonFind, hs.lpsCanon, hs.majorAgree, hs.typeWrap, hs.rulesLen, hs.rulesTwin⟩
    · intro x hx
      obtain ⟨j, w, hj, hname⟩ := hcover x hx
      obtain ⟨_, _, _, hs⟩ := hslots j w hj
      obtain ⟨x', _, hname', ci₀, hreads, hst⟩ := hs.keyFromConst
      have hxEq : x = x' := by
        have htwf : t.wf = true := hinv.tableWf
        unfold Ix.Kernel.RoleTable.wf at htwf
        cases hchk : t.check with
        | error _ => rw [hchk] at htwf; cases htwf
        | ok _ => exact Assembly.keyOf_injective hchk (hname.symm.trans hname')
      subst hxEq
      have hmem : ConstantInfo.recInfo w.cvW' w.mI w.rP w.rulesW' ∈ twinRecs ws :=
        List.mem_map.mpr ⟨w, List.mem_of_getElem? hj, rfl⟩
      have hciName : (ConstantInfo.recInfo w.cvW' w.mI w.rP w.rulesW').name = keyOf t x := by
        simp only [ConstantInfo.name, hs.cvW'Eq]
        exact hname
      exact ⟨.recInfo w.cvW' w.mI w.rP w.rulesW', hmem, ci₀, hciName, hreads, hst⟩
    · intro ci hci
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨_, _, _, hs⟩ := hslots j w hj
      obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
      left
      refine ⟨x, hx, ?_⟩
      simp only [ConstantInfo.name, hs.cvW'Eq]
      exact hname

private theorem find_isSome_of_ext_og {t : RoleTable} {envT env : Env .anon}
    (hext : ∀ ci ∈ envT.consts, ci ∈ env.consts) {k : _root_.Address}
    (h : StoredAt t envT k) : (env.find? (keyOf t k)).isSome = true := by
  obtain ⟨ci, hci, hname⟩ := h
  unfold Env.find?
  exact List.find?_isSome.mpr ⟨ci, hext ci hci, by simpa using hname⟩

/-- **Discharges `hTwinStored` (`UniformUnitStep` when `fam B = none`)** for both the typing half
and binding groups: given a canonical recursor block `(rb, crb)` already stored in `envT` and a
`UniformTwinStepBridge` against `(rb, crb)`, lifts it to `UniformUnitStep.{u} t envT E₀ A c`
via `uniformTwinStep_of_scopedTwinRecSlots`. -/
theorem ordinaryTwinStored_of_ordinary
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    (hrbStored : ∀ x, ConstAddrOf rb crb x → StoredAt t envT x)
    (hbridge : UniformTwinStepBridge.{u} calls t envT E₀ A c rb crb) :
    UniformUnitStep.{u} t envT E₀ A c := by
  have htwin : UniformTwinStep.{u} t envT E₀ A c rb crb :=
    uniformTwinStep_of_scopedTwinRecSlots hbridge
  intro env hext hinv hrefs hfresh
  exact htwin env hext hinv hrefs
    (fun x hx => find_isSome_of_ext_og hext (hrbStored x hx))
    hfresh

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.checkFamilyCallAt_of_checkModeledBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFam_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwin_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwin_stored_of_fam_none [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_noColl_of_ordinaryTop [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_famInj_of_iprj0 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_localCanonical_of_get_ci [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_proj_noUsedRef [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.obsFn_call_observed_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.walkCallIn_owner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.walkCallIn_usedRef [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.walkCallIn_of_check_family_refs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.minWalkSize_modeled_usedRef_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryRankEdge_acyclic_min [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupRankEdge_acyclic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupGraph_of_bindingRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapperArity_of_observed_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStep_of_perm [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStored_of_storedFams [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinRenameOf_spec [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStepBridge_of_ordinary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStored_of_ordinary [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
