import IxVM_A_Refinement.Assembly.TypingSkeleton
import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Assembly.RawQueryCoverage
import IxVM_A_Refinement.Assembly.TypingKeyFree
import IxVM_A_Refinement.Assembly.BlockRouteFunctional
import IxVM_A_Refinement.Claim.TopWalk
import IxVM_A_Refinement.Claim.TopSafeExport
import IxVM_A_Refinement.Claim.TopCheckFacts
import IxVM_A_Refinement.Binding.FoldFamily
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.Binding.FamilyReconLevels
import IxVM_A_Refinement.Binding.ClosureUnitDispatch
import IxVM_A_Refinement.Endpoint.WalkedUnit

/-! # Plain typing-side use-closed store and checked-route unit dispatch

Provides the typing-half counterpart to `Binding.OverWLP`:

1. **`PlainTypingUseSet` / `plainTypingUseStore`**: a `UsedClosed` restriction of `E` holding
   `R`, `StoreInhabit.basisStore`, safe top-walked records (`Top a ∧ Claim.SourceSafe E₀ a`),
   and member/constructor projections of safe top-walked blocks — with `StoreLevelsOk` and
   `StoreIndParamsOk` over `E₀` derived from `StoreLevelsParams t R`, `StoreLevelsBasis`, and
   `TopWalkCore.checked`.
2. **`typing_skeleton_overLP`**: lifts `typing_skeleton_core` to `FactsWith (OverWLP L)` so
   every unit step receives `StoreLevelsParams t R`.
3. **`WalkedUnitStepLP` and `unitSteps_of_checkedKinds`**: dispatches every top-walked unit
   directly onto the checked-route kinds (standalone defn/thm/rec, defn block, native 1-ind
   block, modeled inductive block, and modeled recursor block) with zero `FamilyGraph`/`TwinFamily`
   machinery.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open IxVM.Consistency
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (Held)
open IxVM.Refinement.Binding.FamilyRecon
  (StoreLevelsOk StoreIndParamsOk UnitLevelsAndParamsOk unitLevelsAndParamsOk_of_nonUnit)
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-! ## Committed basis store helpers -/

private theorem pinned_names_basisRole (kind : Ix.Kernel.BasisKind) :
    ∀ n ∈ (kind.declsA : List (Ix.Kernel.ConstantInfo .anon)).map (·.name),
      n ∈ TableInhabit.basisRoleOrder.map Ix.Kernel.Key.role := by
  cases kind <;> decide

private theorem basisRoleOrder_sub_prelude :
    ∀ r ∈ TableInhabit.basisRoleOrder, r ∈ preludeRoles := by
  decide

private theorem basisRole_hasKey :
    TableInhabit.basisRoleOrder.all (fun r =>
      match RoleVal.committedDefaultRoleTable.addressOf? r with
      | some a => StoreInhabit.hasKey a
      | none => false) = true := by
  decide +kernel

private theorem basisRole_addr_eq {t : Ix.Kernel.RoleTable} (hpre : PreludePinned t)
    {r : Ix.Kernel.Role} (hr : r ∈ TableInhabit.basisRoleOrder) :
    t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
  obtain ⟨b₀, t₀, hdef, hadm, heq⟩ := hpre
  rw [heq r (basisRoleOrder_sub_prelude r hr),
    RoleVal.admitBinding_committedDefault hdef hadm]

theorem held_basisStore_of_pinned {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    (hpre : PreludePinned t) {a : _root_.Address} {ci : Ix.Kernel.ConstantInfo .anon}
    (hname : ci.name = keyOf t a) (hpin : PinnedBasis ci) :
    Held StoreInhabit.basisStore a := by
  obtain ⟨kind, hci⟩ := hpin
  obtain ⟨r, hr, hrk⟩ := List.mem_map.mp
    (pinned_names_basisRole kind ci.name (List.mem_map.mpr ⟨ci, hci, rfl⟩))
  have had : t.addressOf? r = some a :=
    Core.addressOf_of_keyOf htwf (by rw [LoadedReads.keyOf_eq]; exact hname.symm.trans hrk.symm)
  rw [basisRole_addr_eq hpre hr] at had
  have hall := List.all_eq_true.mp basisRole_hasKey r hr
  rw [had] at hall
  exact StoreInhabit.isSome_of_hasKey hall

theorem recordAt_E_of_basisStore {R E : Ixon.Env} (hRF : RecordsFor R E)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf StoreInhabit.basisStore a = some c) :
    Ix.Cert.recordAt E a = some c := by
  have hmem := StoreInhabit.store_record_inv h
  have hsub := StoreInhabit.basisRows_sub (a, c) hmem
  have hcm : (a, Ixon.serConstant c) ∈ committedRows := by
    rw [StoreInhabit.committedRows_eq]
    exact List.mem_map.mpr ⟨(a, c), hsub, rfl⟩
  obtain ⟨lc, hget, hraw⟩ := hRF.2.2.2 (a, Ixon.serConstant c) hcm
  have hdec : IxVM.V05.Ixon.deConstantExact lc.rawBytes = .ok c := by
    rw [hraw]
    exact (ClosedFacts.committedPrelude_rows (a, c) hsub).2
  have hrecE : recordOf E a = some c := by
    unfold recordOf
    rw [hget, Option.bind_some, hdec]
    rfl
  rw [← recordOf_eq_recordAt_of_decoded hRF.1 a]
  exact hrecE

theorem storedAt_provenance_plain {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    {envT : Ix.Kernel.Env .anon} (hshape : TableShape.{u} t (fun _ => True) R envT)
    (ht : t.check = .ok ()) (htwf : t.wf = true) {a : _root_.Address} (hst : StoredAt t envT a) :
    ∃ ci, envT.find? (keyOf t a) = some ci ∧
      (Held StoreInhabit.basisStore a ∨
        KeptIn t (recordOf R) (fun y => R.blobs.get? y) a ci) := by
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  obtain ⟨ci, hfind⟩ := Option.isSome_iff_exists.mp (find_isSome_of_storedAt hst)
  have hname : ci.name = keyOf t a := Ix.Kernel.Semantics.Env.find?_name hfind
  obtain ⟨hclaimed, hna⟩ := seed_claimed hfind
  rcases hshape.reading.provenance ci hclaimed with ⟨tbl, htbl⟩ | hpin | ⟨a', hkept⟩
  · rw [htbl] at hna
    exact absurd rfl (hna tbl.structName .projTable)
  · exact ⟨ci, hfind, Or.inl (held_basisStore_of_pinned htwf hshape.prelude hname hpin)⟩
  · have haa : a' = a := keyOf_inj hroles ((keptIn_name hkept).symm.trans hname)
    exact ⟨ci, hfind, Or.inr (haa ▸ hkept)⟩

private theorem held_R_or_basis_of_storedAt {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    {envT : Ix.Kernel.Env .anon} (hshape : TableShape.{u} t (fun _ => True) R envT)
    (ht : t.check = .ok ()) (htwf : t.wf = true) {x : _root_.Address}
    (hst : StoredAt t envT x) :
    Held R x ∨ Held StoreInhabit.basisStore x := by
  obtain ⟨ci, -, hbas | hkept⟩ := storedAt_provenance_plain hshape ht htwf hst
  · exact Or.inr hbas
  · obtain ⟨-, ci₀, ⟨cR, hcR, -⟩, -⟩ := hkept
    exact Or.inl (Option.isSome_iff_exists.mpr ⟨cR, hcR⟩)

private theorem ownerOf_eq_self_of_not_proj {a : _root_.Address} {c : Ixon.Constant}
    (hnp : ¬ IsProj c) : Ix.Cert.ownerOf a c = a := by
  cases h : c.info with
  | dPrj p => exact (hnp (Or.inl ⟨p, h⟩)).elim
  | iPrj p => exact (hnp (Or.inr (Or.inl ⟨p, h⟩))).elim
  | cPrj p => exact (hnp (Or.inr (Or.inr (Or.inl ⟨p, h⟩)))).elim
  | rPrj p => exact (hnp (Or.inr (Or.inr (Or.inr ⟨p, h⟩)))).elim
  | defn _ | recr _ | axio _ | quot _ | muts _ => simp [Ix.Cert.ownerOf, h]

private theorem recordOf_recordsAt {E : Ixon.Env} {S : _root_.Address → Prop} {a : _root_.Address}
    {c : Ixon.Constant} :
    recordOf (Binding.recordsAt E S) a = some c ↔ S a ∧ recordOf E a = some c :=
  Binding.recordOf_restrict (fun _ => Binding.recordsAt_consts) c

private theorem muts_size_lt_u64 {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    {a : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hc : recordOf E₀ a = some c) (hms : c.info = .muts ms) :
    ms.size < UInt64.size := by
  cases hget : E₀.consts.get? a with
  | none => unfold recordOf at hc; rw [hget] at hc; cases hc
  | some lc =>
    obtain ⟨c', -, hde⟩ := hS.decoded a lc hget
    have hceq : c' = c := by
      unfold recordOf at hc; rw [hget, Option.bind_some, hde] at hc
      exact Option.some.inj hc
    subst hceq
    obtain ⟨⟨cl, hcl, _, _, hargs, hrep⟩, -⟩ := hS.loaded.1 a lc hget
    have hlen : lc.rawBytes.data.toList.length < 2 ^ 39 :=
      RomBound.bounded_length_lt hbd hcl (by rw [hargs]; exact List.mem_cons_self ..) hrep
    have hres : c'.resourceSize ≤ 2 * lc.rawBytes.size :=
      IxVM.V05.Ixon.deConstantExact_resource_bound lc.rawBytes c' hde
    have hsz : lc.rawBytes.size = lc.rawBytes.data.toList.length := by
      rw [Array.length_toList]; rfl
    have hms_le : ms.size ≤ c'.resourceSize := Claim.muts_size_le hms
    change ms.size < 2 ^ 64
    omega

private theorem unitLevelsAndParamsOk_of_held_R {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {R E₀ E : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hclR : UsedClosed R)
    (hR_E : ∀ a c, recordOf R a = some c → recordOf E a = some c)
    (hE₀_E : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c)
    (hE₀_blob : ∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)
    (hLP : StoreLevelsParams t R)
    {a : _root_.Address} {c : Ixon.Constant}
    (hRa : Held R a) (hc₀ : recordOf E₀ a = some c) :
    UnitLevelsAndParamsOk t E₀ a c := by
  obtain ⟨hlv_E, hpar_E⟩ := hLP E hR_E
  have hcE : recordOf E a = some c := hE₀_E a c hc₀
  have hcR : recordOf R a = some c := by
    obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp hRa
    have heq : cR = c := Option.some.inj ((hR_E a cR hcR).symm.trans hcE)
    exact heq ▸ hcR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hci hdk
    obtain ⟨hnl, hdef⟩ := hlv_E.defnVal a c d hRa hcE hci hdk
    exact ⟨hnl, fun E_rd hr => hdef E_rd (ReaderReads.exprReader_mono hE₀_blob hr)⟩
  · intro ms i d hms hi hdk
    have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hsz64 : ms.size < UInt64.size := muts_size_lt_u64 hS hbd hc₀ hms
    have hi64 : i.toUInt64.toNat = i := by
      change (UInt64.ofNat i).toNat = i
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hi_lt hsz64)
    have hmemR := (hclR.2 a c ms hcR hms i (.defn d) hi).1
    have hmemE := hR_E _ _ hmemR
    have hmemHeld : Held R (IxVM.V05.memberAddr a i (.defn d)) :=
      Option.isSome_iff_exists.mpr ⟨_, hmemR⟩
    obtain ⟨hnl, hdef⟩ := hlv_E.dPrjVal (IxVM.V05.memberAddr a i (.defn d))
      (memberProjection a i (.defn d)) ⟨i.toUInt64, a⟩ c ms d hmemHeld hmemE rfl hcE hms
      (by rwa [hi64]) hdk
    exact ⟨hnl, fun E_rd hr => hdef E_rd (ReaderReads.exprReader_mono hE₀_blob hr)⟩
  · intro ms i ind hms hi
    have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hsz64 : ms.size < UInt64.size := muts_size_lt_u64 hS hbd hc₀ hms
    have hi64 : i.toUInt64.toNat = i := by
      change (UInt64.ofNat i).toNat = i
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hi_lt hsz64)
    have hmemR := (hclR.2 a c ms hcR hms i (.indc ind) hi).1
    have hmemE := hR_E _ _ hmemR
    have hmemHeld : Held R (IxVM.V05.memberAddr a i (.indc ind)) :=
      Option.isSome_iff_exists.mpr ⟨_, hmemR⟩
    obtain ⟨hnl_i, hdef_i⟩ := hlv_E.indTy (IxVM.V05.memberAddr a i (.indc ind))
      (memberProjection a i (.indc ind)) ⟨i.toUInt64, a⟩ c ms ind hmemHeld hmemE rfl hcE hms
      (by rwa [hi64])
    refine ⟨⟨hnl_i, fun E_rd hr => hdef_i E_rd (ReaderReads.exprReader_mono hE₀_blob hr)⟩, ?_, ?_⟩
    · intro j ct hj
      obtain ⟨hnl_c, hdef_c⟩ := hlv_E.ctorTy a c ms i ind j ct hRa hcE hms hi hj
      exact ⟨hnl_c, fun E_rd hr => hdef_c E_rd (ReaderReads.exprReader_mono hE₀_blob hr),
        hpar_E.ctorParams a c ms i ind j ct hRa hcE hms hi hj⟩
    · intro i₂ ind₂ hi₂
      exact hpar_E.blockParams a c ms i i₂ ind ind₂ hRa hcE hms hi hi₂
  · intro ms k rc hms hk
    obtain ⟨hnl, hdefT, hdefR⟩ := hlv_E.recr a c ms k rc hRa hcE hms hk
    exact ⟨hnl,
      fun E_rd hr => hdefT E_rd (ReaderReads.exprReader_mono hE₀_blob hr),
      fun j ru E_rd hj hr => hdefR j ru E_rd hj (ReaderReads.exprReader_mono hE₀_blob hr)⟩
  · intro d hci hdk w hw
    exact hlv_E.defnValLoaded a c d w hRa hcE hci hdk
      (FamilyFlat.loadedAt_mono hE₀_blob hw)
  · intro ms i d hms hi hdk w hw
    have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hsz64 : ms.size < UInt64.size := muts_size_lt_u64 hS hbd hc₀ hms
    have hi64 : i.toUInt64.toNat = i := by
      change (UInt64.ofNat i).toNat = i
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hi_lt hsz64)
    have hmemR := (hclR.2 a c ms hcR hms i (.defn d) hi).1
    have hmemE := hR_E _ _ hmemR
    have hmemHeld : Held R (IxVM.V05.memberAddr a i (.defn d)) :=
      Option.isSome_iff_exists.mpr ⟨_, hmemR⟩
    exact hlv_E.dPrjValLoaded (IxVM.V05.memberAddr a i (.defn d))
      (memberProjection a i (.defn d)) ⟨i.toUInt64, a⟩ c ms d w hmemHeld hmemE rfl hcE hms
      (by rwa [hi64]) hdk (by
        rw [hi64]
        exact FamilyFlat.loadedAt_mono hE₀_blob hw)

private theorem storeLevelsOk_and_indParamsOk_of_units_agree {t : Ix.Kernel.RoleTable}
    {E₀ R_use : Ixon.Env}
    (hagree : ∀ y c c', recordOf R_use y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R_use)
    (hunits : ∀ a c, Held R_use a → recordOf E₀ a = some c → UnitLevelsAndParamsOk t E₀ a c) :
    StoreLevelsOk t E₀ (Held R_use) ∧ StoreIndParamsOk E₀ (Held R_use) := by
  have held_rec : ∀ a c, Held R_use a → recordOf E₀ a = some c → recordOf R_use a = some c := by
    intro a c ha hcE
    obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp ha
    have heq := hagree a cR c hcR hcE
    exact heq ▸ hcR
  have owner_held : ∀ a c, Held R_use a → recordOf E₀ a = some c →
      Held R_use (Ix.Cert.ownerOf a c) :=
    fun a c ha hcE => (hcl.1 a c (held_rec a c ha hcE)).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a c d ha hcE hci hdk
    exact (hunits a c ha hcE).defnVal d hci hdk
  · intro a c p cb ms d ha hcE hci hcbE hms hi hdk
    have hpb : Held R_use p.block := by
      simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact (hunits p.block cb hpb hcbE).mutDefn ms p.idx.toNat d hms hi hdk
  · intro a c p cb ms ind ha hcE hci hcbE hms hi
    have hpb : Held R_use p.block := by
      simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact ((hunits p.block cb hpb hcbE).mutInd ms p.idx.toNat ind hms hi).1
  · intro b cb ms i ind j ct hb hcbE hms hi hj
    have hct := ((hunits b cb hb hcbE).mutInd ms i ind hms hi).2.1 j ct hj
    exact ⟨hct.1, hct.2.1⟩
  · intro rb crb rs k r hrb hcrbE hrs hk
    exact (hunits rb crb hrb hcrbE).mutRecr rs k r hrs hk
  · intro a c d w ha hcE hci hdk hw
    exact (hunits a c ha hcE).defnValLoaded d hci hdk w hw
  · intro a c p cb ms d w ha hcE hci hcbE hms hi hdk hw
    have hpb : Held R_use p.block := by
      simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact (hunits p.block cb hpb hcbE).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hw
  · intro b cb ms i ind j ct hb hcbE hms hi hj
    exact (((hunits b cb hb hcbE).mutInd ms i ind hms hi).2.1 j ct hj).2.2
  · intro b cb ms i₁ i₂ ind₁ ind₂ hb hcbE hms hi₁ hi₂
    exact ((hunits b cb hb hcbE).mutInd ms i₁ ind₁ hms hi₁).2.2 i₂ ind₂ hi₂

/-! ## Plain typing-side `UsedClosed` store -/

/-- **Address set for the plain typing-side `UsedClosed` store**: records held in the binding
witness store `R`, committed basis records, safe top-walked records, and member/constructor
projections of safe top-walked blocks. -/
def PlainTypingUseSet (R E₀ : Ixon.Env) (Top : _root_.Address → Prop)
    (a : _root_.Address) : Prop :=
  Held R a ∨
  Held StoreInhabit.basisStore a ∨
  (Top a ∧ Claim.SourceSafe E₀ a) ∨
  (∃ D cD ms, Top D ∧ Claim.SourceSafe E₀ D ∧ recordOf E₀ D = some cD ∧ cD.info = .muts ms ∧
    ∃ i m, ms[i]? = some m ∧
      (a = IxVM.V05.memberAddr D i m ∨ ∃ ind j, m = .indc ind ∧ j < ind.ctors.size ∧ a = IxVM.V05.ctorAddr D i j))

/-- The plain typing-side `UsedClosed` store `Binding.recordsAt E (PlainTypingUseSet R E₀ Top)`. -/
noncomputable def plainTypingUseStore (R E₀ E : Ixon.Env) (Top : _root_.Address → Prop) :
    Ixon.Env :=
  Binding.recordsAt E (PlainTypingUseSet R E₀ Top)

theorem plainTypingUseStore_le_E {R E₀ E : Ixon.Env} {Top : _root_.Address → Prop} :
    ∀ y c, recordOf (plainTypingUseStore R E₀ E Top) y = some c → recordOf E y = some c :=
  fun _ _ h => (recordOf_recordsAt.mp h).2

theorem plainTypingUseStore_blobs (R E₀ E : Ixon.Env) (Top : _root_.Address → Prop) :
    (plainTypingUseStore R E₀ E Top).blobs = E.blobs := rfl

theorem plainTypingUseStore_of_basis {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {R E₀ E : Ixon.Env} {envT : Ix.Kernel.Env .anon} {Top : _root_.Address → Prop}
    (hctx : StepCtx.{u} calls t R envT E₀ E) :
    ∀ a c, recordOf StoreInhabit.basisStore a = some c →
      recordOf (plainTypingUseStore R E₀ E Top) a = some c := by
  intro a c h
  exact recordOf_recordsAt.mpr ⟨Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨c, h⟩)),
    (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (recordAt_E_of_basisStore hctx.recordsFor h)⟩

theorem plainTypingUseStore_agree {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {R E₀ E : Ixon.Env} {envT : Ix.Kernel.Env .anon} {Top : _root_.Address → Prop}
    (hctx : StepCtx.{u} calls t R envT E₀ E) :
    ∀ y c₁ c₂, recordOf (plainTypingUseStore R E₀ E Top) y = some c₁ →
      recordOf E₀ y = some c₂ → c₁ = c₂ := by
  intro y c₁ c₂ h1 h2
  have hE₀_E := (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 y).trans (hctx.runRecord y c₂ h2)
  exact Option.some.inj ((recordOf_recordsAt.mp h1).2.symm.trans hE₀_E)

theorem plainTypingUseStore_usedClosed {calls : List (Call F)} {bAddrW : _root_.Address}
    {t : Ix.Kernel.RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {E : Ixon.Env}
    (hWc : Claim.TopWalkCore calls bAddrW t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hctx : StepCtx.{u} calls t R envT E₀ E) :
    UsedClosed (plainTypingUseStore R E₀ E Top) := by
  have ht : t.check = .ok () := hWc.check_ok
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  let S := PlainTypingUseSet R E₀ Top
  let R_use := plainTypingUseStore R E₀ E Top
  have hR_E : ∀ a c, recordOf R a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.recordsFor.2.1 a c h)
  have hE₀_E : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.runRecord a c h)
  have hBas_E : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans
      (recordAt_E_of_basisStore hctx.recordsFor h)
  have held_of_R : ∀ y, Held R y → Held R_use y := by
    intro y hy
    obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp hy
    exact Option.isSome_iff_exists.mpr ⟨cy, recordOf_recordsAt.mpr ⟨Or.inl hy, hR_E y cy hcy⟩⟩
  have held_of_bas : ∀ y, Held StoreInhabit.basisStore y → Held R_use y := by
    intro y hy
    obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp hy
    exact Option.isSome_iff_exists.mpr ⟨cy, recordOf_recordsAt.mpr ⟨Or.inr (Or.inl hy), hBas_E y cy hcy⟩⟩
  have held_of_cov : ∀ y, Covered t y → Held R_use y := by
    intro y hy
    rcases held_R_or_basis_of_storedAt hctx.shape ht htwf (covered_stored hctx.shape htwf hy) with h1 | h2
    · exact held_of_R y h1
    · exact held_of_bas y h2
  constructor
  · intro a c ha
    obtain ⟨hSa, hcE⟩ := recordOf_recordsAt.mp ha
    rcases hSa with hRa | hBa | ⟨hTa, hSafe⟩ |
        ⟨D, cD, ms, hTD, hSafeD, hcD, hms, i, m, hm, hproj⟩
    · obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp hRa
      have e : cR = c := Option.some.inj ((hR_E a cR hcR).symm.trans hcE)
      subst e
      obtain ⟨hown, hrefs⟩ := hctx.shape.usedClosed.1 a cR hcR
      exact ⟨held_of_R _ hown, fun j hj x hx => held_of_R _ (hrefs j hj x hx)⟩
    · obtain ⟨cB, hcB⟩ := Option.isSome_iff_exists.mp hBa
      have e : cB = c := Option.some.inj ((hBas_E a cB hcB).symm.trans hcE)
      subst e
      obtain ⟨hown, hrefs⟩ := StoreInhabit.store_usedClosed.1 a cB hcB
      exact ⟨held_of_bas _ hown, fun j hj x hx => held_of_bas _ (hrefs j hj x hx)⟩
    · obtain ⟨c₀, hc₀⟩ := hG.record a hTa
      have e : c₀ = c := Option.some.inj ((hE₀_E a c₀ hc₀).symm.trans hcE)
      subst e
      refine ⟨?_, ?_⟩
      · by_cases hp : IsProj c₀
        · have hTown := (hG.owner a c₀ hTa hc₀ hp).1
          obtain ⟨cb, hcb, hca⟩ := hG.projMember a c₀ hTa hc₀ hp
          have hlog_cb : InLogic cb := (hSafe c₀ hc₀).2 cb hcb
          have hcb_muts : ∃ ms, cb.info = .muts ms := by
            rcases hca with ⟨heqa, hst⟩ | ⟨ms, -, -, hms, -⟩
            · rw [← heqa] at hcb
              have e' := Option.some.inj (hcb.symm.trans hc₀)
              rw [e'] at hst
              exact (standalone_not_proj hst hp).elim
            · exact ⟨ms, hms⟩
          obtain ⟨ms, hms⟩ := hcb_muts
          have hSafe_own : Claim.SourceSafe E₀ (Ix.Cert.ownerOf a c₀) := by
            intro cb' hcb'
            have e' := Option.some.inj (hcb'.symm.trans hcb); subst cb'
            refine ⟨hlog_cb, fun cb₂ hcb₂ => ?_⟩
            have ho : Ix.Cert.ownerOf (Ix.Cert.ownerOf a c₀) cb = Ix.Cert.ownerOf a c₀ := by
              simp [Ix.Cert.ownerOf, hms]
            rw [ho] at hcb₂
            rw [Option.some.inj (hcb₂.symm.trans hcb)]; exact hlog_cb
          exact Option.isSome_iff_exists.mpr ⟨cb,
            recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inl ⟨hTown, hSafe_own⟩)), hE₀_E _ _ hcb⟩⟩
        · rw [ownerOf_eq_self_of_not_proj hp]
          exact Option.isSome_iff_exists.mpr ⟨c₀, ha⟩
      · intro j hj x hx
        have hu : UsedRef E₀ a x := ⟨c₀, j, hc₀, hj, hx⟩
        rcases hG.closed a x hTa hu with ⟨hTx, -⟩ | hcov
        · by_cases hcov' : Covered t x
          · exact held_of_cov x hcov'
          · obtain ⟨cx, hcx⟩ := hG.record x hTx
            exact Option.isSome_iff_exists.mpr ⟨cx,
              recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inl ⟨hTx, hWc.safeRefs a x hTa hSafe hu hcov'⟩)),
                hE₀_E x cx hcx⟩⟩
        · exact held_of_cov x hcov
    · have hmem := hG.members D cD ms hTD hcD hms i m hm
      have hSD : S D := Or.inr (Or.inr (Or.inl ⟨hTD, hSafeD⟩))
      rcases hproj with rfl | ⟨ind, j, hmind, hj, rfl⟩
      · have e : c = memberProjection D i m :=
          Option.some.inj (hcE.symm.trans (hE₀_E _ _ hmem.1))
        subst e
        refine ⟨?_, fun k hk _ _ => by cases m <;> simp [usedRefIdxs, memberProjection] at hk⟩
        rw [ownerOf_memberProjection]
        exact Option.isSome_iff_exists.mpr ⟨cD, recordOf_recordsAt.mpr ⟨hSD, hE₀_E D cD hcD⟩⟩
      · have e : c = constructorProjection D i j :=
          Option.some.inj (hcE.symm.trans (hE₀_E _ _ (hmem.2 ind j hmind hj)))
        subst e
        refine ⟨?_, fun k hk _ _ => by simp [usedRefIdxs, constructorProjection] at hk⟩
        rw [ownerOf_constructorProjection]
        exact Option.isSome_iff_exists.mpr ⟨cD, recordOf_recordsAt.mpr ⟨hSD, hE₀_E D cD hcD⟩⟩
  · intro B c ms hB hms i m hm
    obtain ⟨hSB, hcE⟩ := recordOf_recordsAt.mp hB
    rcases hSB with hRB | hBasB | ⟨hTB, hSafeB⟩ |
        ⟨D, cD, msD, hTD, _, hcD, hmsD, iD, mD, hmD, hproj⟩
    · obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp hRB
      have e : cR = c := Option.some.inj ((hR_E B cR hcR).symm.trans hcE)
      subst e
      have h2 := hctx.shape.usedClosed.2 B cR ms hcR hms i m hm
      refine ⟨recordOf_recordsAt.mpr ⟨Or.inl (Option.isSome_iff_exists.mpr ⟨_, h2.1⟩),
        hR_E _ _ h2.1⟩, fun ind hmind j hj =>
        recordOf_recordsAt.mpr ⟨Or.inl (Option.isSome_iff_exists.mpr ⟨_, h2.2 ind hmind j hj⟩),
          hR_E _ _ (h2.2 ind hmind j hj)⟩⟩
    · obtain ⟨cBas, hcBas⟩ := Option.isSome_iff_exists.mp hBasB
      have e : cBas = c := Option.some.inj ((hBas_E B cBas hcBas).symm.trans hcE)
      subst e
      have h2 := StoreInhabit.store_usedClosed.2 B cBas ms hcBas hms i m hm
      refine ⟨recordOf_recordsAt.mpr ⟨Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨_, h2.1⟩)),
        hBas_E _ _ h2.1⟩, fun ind hmind j hj =>
        recordOf_recordsAt.mpr ⟨Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨_, h2.2 ind hmind j hj⟩)),
          hBas_E _ _ (h2.2 ind hmind j hj)⟩⟩
    · obtain ⟨c₀, hc₀⟩ := hG.record B hTB
      have e : c₀ = c := Option.some.inj ((hE₀_E B c₀ hc₀).symm.trans hcE)
      subst e
      have hmem := hG.members B c₀ ms hTB hc₀ hms i m hm
      refine ⟨recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inr
        ⟨B, c₀, ms, hTB, hSafeB, hc₀, hms, i, m, hm, Or.inl rfl⟩)), hE₀_E _ _ hmem.1⟩, ?_⟩
      intro ind hmind j hj
      exact recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inr
        ⟨B, c₀, ms, hTB, hSafeB, hc₀, hms, i, m, hm, Or.inr ⟨ind, j, hmind, hj, rfl⟩⟩)),
        hE₀_E _ _ (hmem.2 ind j hmind hj)⟩
    · exfalso
      have hmem := hG.members D cD msD hTD hcD hmsD iD mD hmD
      have hproj_E : IsProj c := by
        rcases hproj with rfl | ⟨ind, j, hmind, hj, rfl⟩
        · rw [Option.some.inj (hcE.symm.trans (hE₀_E _ _ hmem.1))]
          exact memberProjection_isProj D iD mD
        · rw [Option.some.inj (hcE.symm.trans (hE₀_E _ _ (hmem.2 ind j hmind hj)))]
          exact constructorProjection_isProj D iD j
      exact proj_not_block hproj_E ⟨ms, hms⟩

theorem plainTypingUseStore_levels_and_params
    {calls : List (Call F)} {bAddrW : _root_.Address}
    {t : Ix.Kernel.RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {E : Ixon.Env}
    (hWc : Claim.TopWalkCore calls bAddrW t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hctx : StepCtx.{u} calls t R envT E₀ E)
    (hLP : StoreLevelsParams t R) :
    StoreLevelsOk t E₀ (Held (plainTypingUseStore R E₀ E Top)) ∧
    StoreIndParamsOk E₀ (Held (plainTypingUseStore R E₀ E Top)) := by
  let S := PlainTypingUseSet R E₀ Top
  let R_use := plainTypingUseStore R E₀ E Top
  have hb : Bounded calls := (hctx.good envT lim).2
  have hR_E : ∀ a c, recordOf R a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.recordsFor.2.1 a c h)
  have hE₀_E : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.runRecord a c h)
  have hBas_E : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf E a = some c :=
    fun a c h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans
      (recordAt_E_of_basisStore hctx.recordsFor h)
  have hagree := plainTypingUseStore_agree (Top := Top) hctx
  have hcl := plainTypingUseStore_usedClosed hWc hG hctx
  refine storeLevelsOk_and_indParamsOk_of_units_agree hagree hcl ?_
  intro a c ha hc₀
  obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp ha
  have e : cR = c := hagree a cR c hcR hc₀
  subst e
  have hSa : S a := (recordOf_recordsAt.mp hcR).1
  rcases hSa with hRa | hBas | ⟨hTa, hSafe⟩ |
      ⟨D, cD, ms, hTD, _, hcD, hms, i, m, hm, hproj⟩
  · exact unitLevelsAndParamsOk_of_held_R hWc.runStore hb hctx.shape.usedClosed
      hR_E hE₀_E hctx.runBlob hLP hRa hc₀
  · obtain ⟨cBas, hcBas⟩ := Option.isSome_iff_exists.mp hBas
    have e' : cBas = cR := Option.some.inj ((hBas_E a cBas hcBas).symm.trans (hE₀_E a cR hc₀))
    subst e'
    exact Binding.FamilyRecon.unitLevelsAndParamsOk_of_basis hcBas
  · obtain ⟨c', hc', hchk⟩ := hWc.checked a hTa
    have e' : c' = cR := Option.some.inj (hc'.symm.trans hc₀)
    subst e'
    have hU : Binding.UnitCheckedAt calls bAddrW t E₀ a lim := by
      rcases hchk with ⟨ms, hms, hmem⟩ | h1
      · exact Or.inr ⟨c', ms, hc₀, hms, hmem⟩
      · exact Or.inl h1
    exact Binding.FamilyRecon.unitCheckedAt_unitLevelsAndParamsOk
      hWc.runStore hb hc₀ (hSafe c' hc₀).1 hU
  · have hmem := hG.members D cD ms hTD hcD hms i m hm
    have hproj_c : IsProj cR := by
      rcases hproj with rfl | ⟨ind, j, hmind, hj, rfl⟩
      · rw [Option.some.inj (hc₀.symm.trans hmem.1)]; exact memberProjection_isProj D i m
      · rw [Option.some.inj (hc₀.symm.trans (hmem.2 ind j hmind hj))]
        exact constructorProjection_isProj D i j
    exact unitLevelsAndParamsOk_of_nonUnit
      (fun d hd => by rcases hproj_c with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hd] at h; cases h))
      (fun ms' hms' => proj_not_block hproj_c ⟨ms', hms'⟩)

theorem plainTypingUseStore_held_of_block_top
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {R E₀ E : Ixon.Env}
    {envT : Ix.Kernel.Env .anon} {Top : _root_.Address → Prop}
    (hctx : StepCtx.{u} calls t R envT E₀ E)
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hTA : Top A) (hc : recordOf E₀ A = some c) (hms : c.info = .muts ms) (hlog : InLogic c) :
    Held (plainTypingUseStore R E₀ E Top) A := by
  have hSafe : Claim.SourceSafe E₀ A := by
    intro c' hc'
    have e := Option.some.inj (hc'.symm.trans hc); rcases e.symm with rfl
    refine ⟨hlog, fun cb hcb => ?_⟩
    have ho : Ix.Cert.ownerOf A c = A := by simp [Ix.Cert.ownerOf, hms]
    rw [ho] at hcb
    rw [Option.some.inj (hcb.symm.trans hc)]; exact hlog
  have hcE : recordOf E A = some c :=
    (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 A).trans (hctx.runRecord A c hc)
  exact Option.isSome_iff_exists.mpr
    ⟨c, recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inl ⟨hTA, hSafe⟩)), hcE⟩⟩

theorem plainTypingUseStore_held_of_block_usedRef
    {calls : List (Call F)} {bAddrW : _root_.Address}
    {t : Ix.Kernel.RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {E : Ixon.Env}
    (hWc : Claim.TopWalkCore calls bAddrW t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hctx : StepCtx.{u} calls t R envT E₀ E)
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hTA : Top A) (hc : recordOf E₀ A = some c) (hms : c.info = .muts ms) (hlog : InLogic c)
    {y : _root_.Address} (hu : UsedRef E₀ A y) :
    Held (plainTypingUseStore R E₀ E Top) y := by
  have hcl := plainTypingUseStore_usedClosed hWc hG hctx
  have hA := plainTypingUseStore_held_of_block_top hctx hTA hc hms hlog
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hA
  have e : c' = c := plainTypingUseStore_agree hctx A c' c hc' hc
  rcases e.symm with rfl
  obtain ⟨c₂, i, hc₂, hi, hy⟩ := hu
  have e₂ : c₂ = c := Option.some.inj (hc₂.symm.trans hc)
  rcases e₂.symm with rfl
  exact (hcl.1 A c hc').2 i hi y hy

theorem plainTypingUseStore_held_of_constAddr
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {seeds : List _root_.Address}
    {R E₀ E : Ixon.Env} {envT : Ix.Kernel.Env .anon}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hG : TopGraph t E₀ seeds Top rank)
    (hctx : StepCtx.{u} calls t R envT E₀ E)
    {A x : _root_.Address} {c : Ixon.Constant}
    (hTA : Top A) (hc : recordOf E₀ A = some c) (hlog : InLogic c)
    (hx : ConstAddrOf A c x) :
    Held (plainTypingUseStore R E₀ E Top) x := by
  have hE₀_E : ∀ a c', recordOf E₀ a = some c' → recordOf E a = some c' :=
    fun a c' h => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 a).trans (hctx.runRecord a c' h)
  rcases hx with ⟨rfl, hst⟩ | ⟨ms, i, m, hms, hm, hxm⟩
  · have hownA : Ix.Cert.ownerOf x c = x := ownerOf_eq_self_of_not_proj (standalone_not_proj hst)
    have hSafe : Claim.SourceSafe E₀ x := by
      intro c' hc'
      have e := Option.some.inj (hc'.symm.trans hc); rcases e.symm with rfl
      refine ⟨hlog, fun cb hcb => ?_⟩
      rw [hownA] at hcb
      rw [Option.some.inj (hcb.symm.trans hc)]; exact hlog
    exact Option.isSome_iff_exists.mpr
      ⟨c, recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inl ⟨hTA, hSafe⟩)), hE₀_E x c hc⟩⟩
  · have hSafe : Claim.SourceSafe E₀ A := by
      intro c' hc'
      have e := Option.some.inj (hc'.symm.trans hc); rcases e.symm with rfl
      refine ⟨hlog, fun cb hcb => ?_⟩
      have ho : Ix.Cert.ownerOf A c = A := by simp [Ix.Cert.ownerOf, hms]
      rw [ho] at hcb
      rw [Option.some.inj (hcb.symm.trans hc)]; exact hlog
    have hmem := hG.members A c ms hTA hc hms i m hm
    rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨_, recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inr
          ⟨A, c, ms, hTA, hSafe, hc, hms, i, m, hm, Or.inl rfl⟩)), hE₀_E _ _ hmem.1⟩⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨_, recordOf_recordsAt.mpr ⟨Or.inr (Or.inr (Or.inr
          ⟨A, c, ms, hTA, hSafe, hc, hms, i, .indc ind, hm, Or.inr ⟨ind, j, rfl, hj, rfl⟩⟩)),
          hE₀_E _ _ (hmem.2 ind j rfl hj)⟩⟩

/-! ## `typing_skeleton_overLP` and checked-route unit dispatch -/

/-- Extended typing-fold invariant carrying `FoldExtra` together with use-store provenance for
every base key and constant stored in `env`. -/
def FoldExtraUse (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (t : Ix.Kernel.RoleTable) (R E₀ : Ixon.Env) (Top : _root_.Address → Prop)
    (E : Ixon.Env) (env : Ix.Kernel.Env .anon) : Prop :=
  FoldExtra.{u} L t E env ∧
  (∀ x : _root_.Address, (env.find? (keyOf t x)).isSome = true →
    Held (plainTypingUseStore R E₀ E Top) x) ∧
  (∀ ci ∈ (claimedEnv env).consts,
    (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
    ∃ a, KeptIn t (recordOf (plainTypingUseStore R E₀ E Top))
      (fun y => (plainTypingUseStore R E₀ E Top).blobs.get? y) a ci)

/-- **The typing half over `OverWLP L`**: reads `FoldExtra L t E envT` from `OverW L`, attaches
use-store provenance for every stored base key, and hands `StoreLevelsParams t R` to every unit
step. -/
theorem typing_skeleton_overLP
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Walk : Ix.Kernel.RoleTable → List _root_.Address → Ixon.Env → Option Nat →
      (_root_.Address → Prop) → (_root_.Address → Nat) → Prop}
    {calls : List (Call F)} {d : Digest} (hb : Bounded calls)
    (hclaim : ClaimExport Walk calls d) (hlim : WalkLim Walk)
    (hgraph : ∀ t seeds E₀ lim Top rank, Walk t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank)
    (hstep : ∀ t seeds E₀ lim Top rank, Walk t seeds E₀ lim Top rank →
      ∀ R envT E, StepCtx.{u} calls t R envT E₀ E → StoreLevelsParams t R →
        ∀ A c, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          UnitStep.{u} (FoldExtraUse.{u} L t R E₀ Top E) t envT E₀ E lim A c) :
    TypingSpecOn.{u} (Binding.OverWLP.{u} L) calls d := by
  intro bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm R envT hW
  by_cases hnc : CollisionWith V (bytes :: tb :: committedFootprint) R calls
  · exact Or.inl hnc
  · refine Or.inr ?_
    have ht : t.check = .ok () :=
      ((IxVM.V05.admitBinding_ok_iff _ t).mp hadm).wellFormed
    have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
    have hextra : ∀ x ∈ committedFootprint, x ∈ bytes :: tb :: committedFootprint :=
      fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    rcases hclaim bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm with
      hcol | ⟨E₀, lim, Top, rank, hS, hWalk⟩
    · exact (hnc (Or.inl hcol)).elim
    · have hF : BoundaryFacts t (fun _ => True) R envT := hW.facts.1.1
      have hO : FoldClauseOver.{u} L t (fun _ => True) R envT := hW.facts.1.2
      have hLP : StoreLevelsParams t R := hW.facts.2
      have hc : Carried lim := carried_of_typingLim (hlim t seeds E₀ lim Top rank hWalk)
      have hInv : ∀ E, RecordsFor R E → Decl.PrefixInv.{u} E t lim envT := by
        intro E hE
        obtain ⟨Reg, h⟩ := hO.clauseAt hE hc (limWithin_all t lim)
        exact h.prefixInv
      have hX : ∀ E, RecordsFor R E → FoldExtraUse.{u} L t R E₀ Top E envT := by
        intro E hE
        obtain ⟨Reg, h⟩ := hO.clauseAt hE hc (limWithin_all t lim)
        refine ⟨h.extra, fun x hx => ?_, fun ci hci => ?_⟩
        · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hx
          have hR_E : ∀ a c', recordOf R a = some c' → recordOf E a = some c' :=
            fun a c' h' => (recordOf_eq_recordAt_of_decoded hE.1 a).trans (hE.2.1 a c' h')
          have hBas_E : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf E a = some c' :=
            fun a c' h' => (recordOf_eq_recordAt_of_decoded hE.1 a).trans (recordAt_E_of_basisStore hE h')
          rcases held_R_or_basis_of_storedAt hW.shape ht htwf (storedAt_of_find hci) with hRx | hBx
          · obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hRx
            exact Option.isSome_iff_exists.mpr
              ⟨cx, recordOf_recordsAt.mpr ⟨Or.inl hRx, hR_E x cx hcx⟩⟩
          · obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hBx
            exact Option.isSome_iff_exists.mpr
              ⟨cx, recordOf_recordsAt.mpr ⟨Or.inr (Or.inl hBx), hBas_E x cx hcx⟩⟩
        · have hR_U : ∀ y c', recordOf R y = some c' →
              recordOf (plainTypingUseStore R E₀ E Top) y = some c' := fun y c' hy =>
            recordOf_recordsAt.mpr ⟨Or.inl (Option.isSome_iff_exists.mpr ⟨c', hy⟩),
              (recordOf_eq_recordAt_of_decoded hE.1 y).trans (hE.2.1 y c' hy)⟩
          have hR_bU : ∀ y b, R.blobs.get? y = some b →
              (plainTypingUseStore R E₀ E Top).blobs.get? y = some b := fun y b hb =>
            hE.2.2.1 y b hb
          rcases hW.shape.reading.provenance ci hci with h1 | h2 | ⟨a, hax, ci₀, hr, hst⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr ⟨a, ?_, ci₀, IxVM.Consistency.ReadsIn.mono hR_U hR_bU hr, hst⟩)
            obtain ⟨c₀, hc₀, -⟩ := hr
            intro c' ax hc' hinfo
            have hc'_eq : c' = c₀ := Option.some.inj (hc'.symm.trans (hR_U a c₀ hc₀))
            exact hax c₀ ax hc₀ (hc'_eq ▸ hinfo)
      exact typing_skeleton_core_lim (X := fun E => FoldExtraUse.{u} L t R E₀ Top E) hW.shape
        hInv hF.whole hX ht hb hextra hnc hS
        (hgraph t seeds E₀ lim Top rank hWalk)
        (fun E hE => hstep t seeds E₀ lim Top rank hWalk R envT E hE hLP)

/-- **The composed statement over `OverWLP L`**: joins `binding_skeleton_overWLP` and
`typing_skeleton_overLP` through `binding_discharge`. -/
theorem composed_skeleton_overWLP
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    {Walk : Ix.Kernel.RoleTable → List _root_.Address → Ixon.Env → Option Nat →
      (_root_.Address → Prop) → (_root_.Address → Nat) → Prop}
    {callsA callsB : List (Call F)} {dA dB : Digest}
    (bindingClaimExport : BindingClaimExportObs Run callsB dB)
    (basisGroups : BasisOverW.{u} L Run)
    (groupAdmissions : AdmitsChain Run) (groupAdmissionReads : AdmitsReadsChain Run)
    (groupClosureFacts : PlainClosureFactsChain Run)
    (groupClosure : AtGroups Run (ClosureStepOverW.{u} L))
    (groupWithoutRoleUnit : AtGroups Run (RoleFreeShapes.{u} L))
    (operationRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L))
    (standardAxiomRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L))
    (hb : Bounded callsA) (hclaimA : ClaimExport Walk callsA dA) (hlim : WalkLim Walk)
    (hgraph : ∀ t seeds E₀ lim Top rank, Walk t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank)
    (hstepA : ∀ t seeds E₀ lim Top rank, Walk t seeds E₀ lim Top rank →
      ∀ R envT E, StepCtx.{u} callsA t R envT E₀ E → StoreLevelsParams t R →
        ∀ A c, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          UnitStep.{u} (FoldExtraUse.{u} L t R E₀ Top E) t envT E₀ E lim A c) :
    ComposedSpec.{u} callsA callsB dA dB :=
  binding_discharge
    (binding_skeleton_overWLP bindingClaimExport basisGroups groupAdmissions
      groupAdmissionReads groupClosureFacts groupClosure groupWithoutRoleUnit
      operationRoleUnit standardAxiomRoleUnit)
    (typing_skeleton_overLP hb hclaimA hlim hgraph hstepA)

/-- **`WalkedUnitStep` over `FoldExtraUse L` extended with `StoreLevelsParams t R`**, for
checked-route modeled inductive and recursor steps on the typing side. -/
def WalkedUnitStepLP
    (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (Kind : List (Call F) → Ix.Kernel.RoleTable → Ixon.Env → _root_.Address → Ixon.Constant →
      Prop) : Prop :=
  ∀ (calls : List (Call F)) (bAddr : _root_.Address) (t : Ix.Kernel.RoleTable)
    (seeds : List _root_.Address) (E₀ : Ixon.Env) (lim : Option Nat)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat),
    Claim.TopWalkCore calls bAddr t seeds E₀ lim Top rank → TopGraph t E₀ seeds Top rank →
    ∀ (R : Ixon.Env) (envT : Ix.Kernel.Env .anon) (E : Ixon.Env),
      StepCtx.{u} calls t R envT E₀ E → StoreLevelsParams t R →
      ∀ (A : _root_.Address) (c : Ixon.Constant),
        Top A → recordOf E₀ A = some c → InLogic c → UnitKind c → Kind calls t E₀ A c →
        t.check = .ok () → LoadedReads.RunStore calls E₀ →
        LoadedReads.HashedRecordsStored calls E₀ → StepStore calls t E₀ E →
        Ingress.CanonicalHashCoverage E calls →
        InertClause t c → (∀ env, HandedRefs t envT E₀ A c env → CoverAt t env c) →
        ((∃ ms, c.info = .muts ms ∧
            ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lim) ∨
          Claim.CheckedLimAt calls bAddr t A lim) →
        (∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x) →
        (∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x)) →
        UnitStep.{u} (FoldExtraUse.{u} L t R E₀ Top E) t envT E₀ E lim A c

/-- Lift any plain `Endpoint.WalkedUnitStep` over `FoldExtra L` to `WalkedUnitStepLP L`. -/
theorem walkedUnitStepLP_of_plain
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Kind : List (Call F) → Ix.Kernel.RoleTable → Ixon.Env → _root_.Address → Ixon.Constant →
      Prop}
    (h : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) Kind) : WalkedUnitStepLP.{u} L Kind := by
  intro calls bAddr t seeds E₀ lim Top rank hW hG R envT E hctx _ A c hT hc hlog hunit hkind
    ht hS hH hst hcanon hinert hcover hchk hns hkf env hext hnd hinv hXe href hfresh
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨new, hnd', hfr', hinv', hX', hreads, hnames⟩ :=
    h calls bAddr t seeds E₀ lim Top rank hW hG R envT E hctx A c hT hc hlog hkind
      ht hS hH hst hcanon hinert hcover hchk hns hkf env hext hnd hinv hXe.1 href hfresh
  have hE₀_E : ∀ y c', recordOf E₀ y = some c' → recordOf E y = some c' :=
    fun y c' hy => (recordOf_eq_recordAt_of_decoded hctx.recordsFor.1 y).trans (hctx.runRecord y c' hy)
  have hU_cl := plainTypingUseStore_usedClosed hW hG hctx
  refine ⟨new, hnd', hfr', hinv', ⟨hX', fun x hx => ?_, fun ci hci => ?_⟩, hreads, hnames⟩
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hx
    rcases find?_append_cases new hci with hmem | hold
    · rcases hnames ci hmem with ⟨x', hx', hnm⟩ | ⟨k, s, haux⟩
      · have hxx : x = x' := Core.keyOf_inj htwf
          ((Ix.Kernel.Semantics.Env.find?_name hci).symm.trans hnm)
        rw [hxx]
        exact plainTypingUseStore_held_of_constAddr hG hctx hT hc hlog hx'
      · exact absurd ((Ix.Kernel.Semantics.Env.find?_name hci).symm.trans haux)
          (keyOf_nonAux t x k s)
    · exact hXe.2.1 x (by rw [hold]; rfl)
  · obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
    rcases List.mem_append.mp hmem with hnew | hold
    · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
      · obtain ⟨ci', hci', ci₀, hname', hr₀, hst'⟩ := hreads x hx
        have hcc : ci' = ci := eq_of_name_eq hnd' hci' hnew (hname'.trans hname.symm)
        subst hcc
        have hx_U : Held (plainTypingUseStore R E₀ E Top) x :=
          plainTypingUseStore_held_of_constAddr hG hctx hT hc hlog hx
        have hrE : Reads t E x ci₀ :=
          IxVM.Consistency.ReadsIn.mono hE₀_E hctx.runBlob hr₀
        have hrU : Reads t (plainTypingUseStore R E₀ E Top) x ci₀ :=
          reads_of_closed_sub ht htwf plainTypingUseStore_le_E hU_cl (fun _ _ h => h) hx_U hrE
        refine Or.inr (Or.inr ⟨x, ?_, ci₀, hrU, hst'⟩)
        intro c' ax hc' hinfo
        exfalso
        rcases hG.constAddr_cases hT hc hx with ⟨h1, -⟩ | ⟨-, P, hP, hPp, -⟩
        · have hceq : c' = c := Option.some.inj ((plainTypingUseStore_le_E _ _ hc').symm.trans (hE₀_E _ _ (h1 ▸ hc)))
          rw [hceq] at hinfo
          rcases hunit with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> (rw [hd] at hinfo; cases hinfo)
        · have hPeq : c' = P := Option.some.inj ((plainTypingUseStore_le_E _ _ hc').symm.trans (hE₀_E _ _ hP))
          rw [hPeq] at hinfo
          rcases hPp with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> (rw [hp] at hinfo; cases hinfo)
      · exact Or.inl (projInfo_of_aux haux (by simpa using hkeep))
    · exact hXe.2.2 ci (List.mem_filter.mpr ⟨hold, hkeep⟩)

/-- **Checked-route dispatch of every top-walked unit**: splits `UnitKind c` directly into
standalone definitions, standalone theorems/opaques, standalone recursors, definition blocks,
native 1-inductive blocks (telescope/alias/other), modeled inductive blocks, and non-empty
modeled recursor blocks. -/
theorem unitSteps_of_checkedKinds
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {calls : List (Call F)}
    (standaloneDefinition : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind = .defn)
    (standaloneTheoremOrOpaque : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind ≠ .defn)
    (standaloneRecursor : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ rc : Ixon.Recursor, c.info = .recr rc)
    (definitionBlock : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ ms : Array Ixon.MutConst, c.info = .muts ms ∧ DefnBlock ms)
    (nativeBlockTelescope : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtTele t E₀ B cb ind)
    (nativeBlockAlias : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtAlias t E₀ B cb ind)
    (nativeBlockOtherTelescope : Endpoint.WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerTeleOther t E₀ B cb ind)
    (modeledInductiveBlock : WalkedUnitStepLP.{u} L fun calls _ E₀ B cb =>
      ∃ ms : Array Ixon.MutConst,
        FamBlockRecord E₀ B cb ms ∧ 0 < ms.size ∧ ModeledRouteAt calls B)
    (modeledRecursorBlock : WalkedUnitStepLP.{u} L fun _ _ E₀ rb crb =>
      ∃ rs : Array Ixon.MutConst,
        FamRecRecord E₀ rb crb rs ∧ 0 < rs.size) :
    ∀ t seeds E₀ lim Top rank, Claim.TopWalk calls t seeds E₀ lim Top rank →
      ∀ R envT E, StepCtx.{u} calls t R envT E₀ E → StoreLevelsParams t R →
        ∀ A c, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          UnitStep.{u} (FoldExtraUse.{u} L t R E₀ Top E) t envT E₀ E lim A c := by
  intro t seeds E₀ lim Top rank hWalk R envT E hctx hLP A c hT hc hlog hk
  have hneed := Claim.TopWalk.need hWalk hT hc hk hlog
  obtain ⟨bAddr, hW, hG⟩ := hWalk
  have ht : t.check = .ok () := hW.check_ok
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  have hinert : InertClause t c := hW.inertClause hT hc
  have hcover : ∀ env, HandedRefs t envT E₀ A c env → CoverAt t env c :=
    coverAt_of_graph hG hctx.shape htwf hT hc hneed
  have hcanon₀ : Ingress.CanonicalHashCoverage E₀ calls := by
    intro bytes value hashed size exactRead
    obtain ⟨entry, stored, bytesEq, cached⟩ := hW.hashedStored bytes value hashed size
      (Ingress.deConstant_of_deConstantExact exactRead) exactRead
    refine ⟨⟨entry, value, stored, cached, ?_⟩, rfl⟩
    rw [bytesEq]; exact exactRead
  have hcanon : Ingress.CanonicalHashCoverage E calls :=
    Assembly.canonicalHashCoverage_frame hcanon₀ hctx.recordsFor.1
      (fun a v h => hctx.runRecord a v ((hW.runStore.recordOf_eq_recordAt a).trans h))
  have hchk : (∃ ms, c.info = .muts ms ∧
        ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lim) ∨
      Claim.CheckedLimAt calls bAddr t A lim := by
    obtain ⟨c', hc', h⟩ := hW.checked A hT
    have e : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [e] at h; exact h
  have stepLP : ∀ {Kind : List (Call F) → Ix.Kernel.RoleTable → Ixon.Env → _root_.Address →
      Ixon.Constant → Prop}, WalkedUnitStepLP.{u} L Kind → Kind calls t E₀ A c →
      UnitStep.{u} (FoldExtraUse.{u} L t R E₀ Top E) t envT E₀ E lim A c := by
    intro Kind h hkind env hext hnd hinv hXe href hfresh
    have hns : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
      intro x hx hst
      obtain ⟨ci, hci, hname⟩ := hst
      have hs : (env.find? (keyOf t x)).isSome = true :=
        find_isSome_of_storedAt ⟨ci, hext ci hci, hname⟩
      rw [hfresh x hx] at hs; simp at hs
    exact h calls bAddr t seeds E₀ lim Top rank hW hG R envT E hctx hLP A c hT hc hlog hk hkind
      ht hW.runStore hW.hashedStored hctx.toStepStore hcanon hinert hcover hchk hns
      (fun x hx => keyFree_of_not_stored hctx.shape ht (hns x hx))
      env hext hnd hinv hXe href hfresh
  rcases hk with ⟨d, hinfo⟩ | ⟨rc, hinfo⟩ | ⟨ms, hinfo⟩
  · by_cases hkind : d.kind = .defn
    · exact stepLP (walkedUnitStepLP_of_plain standaloneDefinition) ⟨d, hinfo, hkind⟩
    · exact stepLP (walkedUnitStepLP_of_plain standaloneTheoremOrOpaque) ⟨d, hinfo, hkind⟩
  · exact stepLP (walkedUnitStepLP_of_plain standaloneRecursor) ⟨rc, hinfo⟩
  · by_cases hdefs : DefnBlock ms
    · exact stepLP (walkedUnitStepLP_of_plain definitionBlock) ⟨ms, hinfo, hdefs⟩
    · have hpos : 0 < ms.size := by
        by_contra h0
        have hempty : ms.size = 0 := by omega
        exact hdefs fun i m hm => absurd (Array.getElem?_eq_some_iff.mp hm).1 (by omega)
      have hmem : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lim := by
        rcases hchk with ⟨ms', hms', h⟩ | h
        · have e : ms = ms' := Ixon.ConstantInfo.muts.inj (hinfo.symm.trans hms')
          rw [e]; exact h
        · exact (Claim.checked_not_block hW.runStore hc hinfo h).elim
      obtain ⟨xk, rk, h₁, h₂, cs₁, hak, evk, hsubk⟩ :=
        Claim.MemberCheckedLimAt.block_kinds hW.runStore (hmem 0 hpos)
      have hkinds := Claim.check_block_member_kinds_uniform hW.runStore
        ((hW.runStore.recordOf_eq_recordAt A).symm.trans hc) hinfo hak evk hsubk
      have hgood := hctx.toStepStore.good Ix.Kernel.Env.empty lim
      rcases hkinds with hdefs' | hinds | hrecs
      · exact (hdefs fun i m hm =>
          hdefs' m (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hm))).elim
      · have hfbr : FamBlockRecord E₀ A c ms :=
          { record := hc
            muts := hinfo
            indcs := hinds
            logic := hlog
            members := fun i m hm => (hG.members A c ms hT hc hinfo i m hm).1
            ctors := fun i ind j hm hj => (hG.members A c ms hT hc hinfo i (.indc ind) hm).2 ind j rfl hj }
        rcases Binding.route_or_nativeObs hW.runStore hctx.toStepStore hcanon hinds (hmem 0 hpos) with
          hmod | hobs
        · exact stepLP modeledInductiveBlock ⟨ms, hfbr, hpos, hmod⟩
        · by_cases h2 : 2 ≤ ms.size
          · exfalso
            obtain ⟨-, hmod⟩ := modeledRouteAt_of_multi ht hctx.toStepStore hc hinfo h2 hinds
            exact hmod (hobs.nativeAt hgood)
          · obtain ⟨m, rfl⟩ := Claim.array_of_size_one ms (by omega)
            obtain ⟨ind, rfl⟩ := hinds m (by simp)
            have hnat : NativeRouteAt calls A := nativeRouteAt_of_nativeObs hgood hcanon hobs
            have hmp := hG.members A c #[.indc ind] hT hc hinfo 0 (.indc ind) rfl
            have hrecB : BlockUnitRecord E₀ A c ind :=
              ⟨hc, hinfo, hlog, hmp.1, fun j hj => hmp.2 ind j rfl hj⟩
            rcases formerAt_cases t E₀ A c ind with htele | halias | hother
            · exact stepLP (walkedUnitStepLP_of_plain nativeBlockTelescope) ⟨ind, hrecB, hnat, htele⟩
            · exact stepLP (walkedUnitStepLP_of_plain nativeBlockAlias) ⟨ind, hrecB, hnat, halias⟩
            · exact stepLP (walkedUnitStepLP_of_plain nativeBlockOtherTelescope) ⟨ind, hrecB, hnat, hother⟩
      · have hfrr : FamRecRecord E₀ A c ms :=
          { record := hc
            muts := hinfo
            recrs := hrecs
            logic := hlog
            members := fun i m hm => (hG.members A c ms hT hc hinfo i m hm).1 }
        exact stepLP modeledRecursorBlock ⟨ms, hfrr, hpos⟩

end IxVM.Refinement.Typing
