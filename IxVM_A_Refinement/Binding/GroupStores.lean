import IxVM_A_Refinement.Binding.StoreStanding
import IxVM_A_Refinement.Binding.BasisAt
import IxVM_A_Refinement.Binding.RootSafety
import IxVM_A_Refinement.Binding.StoreReads
import IxVM_A_Refinement.Assembly.TypingBasisInv
import IxVM_A_Refinement.Binding.StoreOpOrder
import IxVM_A_Refinement.Binding.OpOrderBlock
import IxVM_A_Refinement.Binding.WalkedRefs
import IxVM_A_Refinement.Binding.ReadsLiteralFree
import IxVM_A_Refinement.Binding.OpValidation
import IxVM_A_Refinement.RoleVal.GroupAdmit
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A.Obs.KernelRoles

/-! # The stores of a binding run (plain checked route, no advice payload)

`GroupStoresOfRun calls` (`IxVM_A_Refinement.Binding.ClaimExport`) unconditionally from the
plain store sequence `groupStore t E₀ noPayload` over the run's records, using
`payloadFacts_none`, `walkRank`, `blockSteps_of_run`, and the clauses proved across `RunStores`,
`StoreClausesWalk`, `StoreStanding`, `RootSafety`, `StoreReads`, `StoreOpOrder`, and
`OpOrderBlock`.

* `basisRolesStored_of_pinned`: at a table that pins the prelude, the bound record of a walked
  role of a group below 6 is a basis row.
* `storeNoCollision_of_view`, `storeNoCollision_of_binding`: a binding run that hashes no
  collision with a view hashes none with its store (`{ env := E₀ }`).
* `groupStoresOfRun_closed`: unconditional `GroupStoresOfRun calls` with zero remaining clauses.
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Refinement.StoreInhabit (basisStore)

set_option maxRecDepth 100000 in
private theorem basis_group_all (r : Ix.Kernel.Role) :
    Ix.SpecDigest.groupOf r < 6 → r ∈ TableInhabit.basisRoleOrder := by
  cases r <;> decide +kernel

/-- **At a table that pins the prelude, the bound record of every role of a group below 6 is a
basis row.** -/
theorem basisRolesStored_of_pinned {t : Ix.Kernel.RoleTable} (hpre : PreludePinned t) :
    BasisRolesStored t := by
  intro r hlt a had
  have hr : r ∈ TableInhabit.basisRoleOrder := basis_group_all r hlt
  have hrows := List.all_eq_true.mp basisRoles_rows r hr
  simp only [← addressOf_basis hpre hr, had] at hrows
  have hrec : (recordOf basisStore a).isSome = true := StoreInhabit.isSome_of_hasKey hrows
  cases hg : basisStore.consts.get? a with
  | none =>
    unfold recordOf at hrec
    rw [hg] at hrec
    exact absurd hrec (by simp)
  | some lc => rfl

/-- **A run that hashes no collision with a view hashes none with its store**: every byte string
the store holds is one the run hashed under its address (the records and blobs by `LoadedBy`, the
role binding's bytes by assumption), so a collision with the store is one among what the run
hashed. -/
theorem storeNoCollision_of_view {calls : List (Call F)} {E₀ : Ixon.Env}
    {V : View} {extra : List ByteArray}
    (hload : LoadedBy calls E₀)
    (hrb : ∀ rb, E₀.roleBinding = some rb →
      Hashed calls rb.bytes ∧ Address.blake3Pure rb.bytes = rb.address)
    (hno : ¬ V.HashedCollision extra calls) :
    ¬ View.HashedCollision { env := E₀ } [] calls := by
  have hpre : ∀ {x : _root_.Address} {held : ByteArray},
      ({ env := E₀ } : View).Preimage x held →
      Hashed calls held ∧ Address.blake3Pure held = x := by
    intro x held hp
    rcases hp with ⟨lc, hget, rfl⟩ | hblob | ⟨rb, hr, rfl, rfl⟩ | ⟨tr, htr, -, -⟩
    · exact hload.1 x lc hget
    · exact hload.2 x held hblob
    · exact hrb rb hr
    · cases htr
  have hanchor : ∀ {x : _root_.Address} {held : ByteArray},
      (({ env := E₀ } : View).Preimage x held ∨
        (held ∈ ([] : List ByteArray) ∧ Address.blake3Pure held = x) ∨
        (Hashed calls held ∧ Address.blake3Pure held = x)) →
      Hashed calls held ∧ Address.blake3Pure held = x := by
    intro x held hsrc
    rcases hsrc with hp | ⟨hm, -⟩ | hh
    · exact hpre hp
    · cases hm
    · exact hh
  intro hcol
  apply hno
  rcases hcol with ⟨x, held, bytes, hsrc, hh, hne, hblk⟩ |
    ⟨x, held, image, blk, cb, ms, hsrc, hb, hdec, hms, himg, hne, hblk⟩ | ⟨bytes, hsrc, hpad⟩ |
    ⟨held, bytes, hsrc, hh, hne, hpk⟩
  · exact Or.inl ⟨x, held, bytes, Or.inr (Or.inr (hanchor hsrc)), hh, hne, hblk⟩
  · exact Or.inr (Or.inl ⟨x, held, image, blk, cb, ms, Or.inr (Or.inr (hanchor hsrc)), hb, hdec,
      hms, himg, hne, hblk⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨bytes, Or.inr ?_, hpad⟩))
    rcases hsrc with hp | hh
    · exact (hpre hp).1
    · exact hh
  · refine Or.inr (Or.inr (Or.inr ⟨held, bytes, Or.inr ?_, hh, hne, hpk⟩))
    rcases hsrc with hm | hh0
    · cases hm
    · exact hh0

/-- **A binding run that hashes no collision with a view hashes none with its store.** -/
theorem storeNoCollision_of_binding {calls : List (Call F)} {V : View} {extra : List ByteArray}
    {a : _root_.Address} {tb : ByteArray} {t : Ix.Kernel.RoleTable}
    (htb : Hashed calls tb)
    (hadm : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t)
    (hno : ¬ V.HashedCollision extra calls) :
    ¬ View.HashedCollision { env := Claim.runEnv ⟨a, tb⟩ (t := t) calls } [] calls := by
  refine storeNoCollision_of_view
    (Claim.envOfRecs_loadedBy (t := t) ⟨a, tb⟩ calls []) ?_ hno
  intro rb hrb
  have e : rb = { address := a, bytes := tb } := (Option.some.inj hrb).symm
  subst e
  have hauth := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).authentic
  exact ⟨htb, hauth⟩

/-! ## Plain closure facts at `noPayload` -/

set_option maxRecDepth 100000 in
private theorem pinned_names_basis (kind : Ix.Kernel.BasisKind) :
    ∀ n ∈ (kind.declsA (md := .anon)).map (·.name),
      n ∈ TableInhabit.basisRoleOrder.map Ix.Kernel.Key.role := by
  cases kind <;> decide +kernel

private theorem basis_row_run {E₀ : Ixon.Env} (hb : BasisRowsLoaded E₀) {y : _root_.Address}
    {cy : Ixon.Constant} (h : recordOf basisStore y = some cy) :
    (basisStore.consts.get? y).isSome = true ∧ recordOf E₀ y = some cy := by
  unfold recordOf at h ⊢
  cases hg : basisStore.consts.get? y with
  | none => rw [hg] at h; cases h
  | some lc =>
    rw [hg] at h
    rw [hb y lc hg]
    exact ⟨rfl, h⟩

private theorem noPinned_of_run {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hb : BasisRowsLoaded E₀) (hpin : PreludePinned t) (hcheck : t.check = .ok ())
    {Pay : PayloadRel} {g : Nat} (hg6 : 6 ≤ g)
    (hcl : UsedClosed (groupStore t E₀ Pay (g + 1))) :
    ∀ A c x ci, New (groupStore t E₀ Pay g) (groupStore t E₀ Pay (g + 1)) A →
      recordOf (groupStore t E₀ Pay (g + 1)) A = some c → ConstAddrOf A c x →
      PinnedBasis ci → ci.name ≠ keyOf t x := by
  intro A c x ci hnew hc hx ⟨kind, hci⟩ hk
  obtain ⟨r, hr, hrk⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, ci.name = .role r := by
    obtain ⟨r, hr, he⟩ :=
      List.mem_map.mp (pinned_names_basis kind ci.name (List.mem_map.mpr ⟨ci, hci, rfl⟩))
    exact ⟨r, hr, he.symm⟩
  rw [hrk] at hk
  have had : t.addressOf? r = some x :=
    Core.addressOf_of_keyOf (wf_of_check hcheck) (by rw [LoadedReads.keyOf_eq]; exact hk.symm)
  have hrows := List.all_eq_true.mp basisRoles_rows r hr
  simp only [← addressOf_basis hpin hr, had] at hrows
  have hxb : (recordOf basisStore x).isSome = true := StoreInhabit.isSome_of_hasKey hrows
  obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hxb
  have hA : (recordOf basisStore A).isSome = true := by
    rcases hx with ⟨rfl, -⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · exact hxb
    · obtain ⟨p, hp, hown⟩ : ∃ p, recordOf (groupStore t E₀ Pay (g + 1)) x = some p ∧
          Ix.Cert.ownerOf x p = A := by
        obtain ⟨h1, h2⟩ := hcl.2 A c ms hc hms i m hm
        rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
        · exact ⟨_, h1, ownerOf_memberProjection _ _ _ _⟩
        · exact ⟨_, h2 ind rfl j hj, ownerOf_constructorProjection _ _ _ _⟩
      have hpE : recordOf E₀ x = some p :=
        ((groupStore_recordOf hb (Nat.le_succ_of_le hg6)).mp hp).2
      have e : cx = p := Option.some.inj ((basis_row_run hb hcx).2.symm.trans hpE)
      subst e
      have hown' := (StoreInhabit.store_usedClosed.1 x cx hcx).1
      rw [hown] at hown'
      exact hown'
  obtain ⟨cA, hcA⟩ := Option.isSome_iff_exists.mp hA
  obtain ⟨hkA, hEA⟩ := basis_row_run hb hcA
  have hheld := (groupStore_recordOf (t := t) (Pay := Pay) hb hg6).mpr ⟨Or.inl hkA, hEA⟩
  rw [hnew.2] at hheld
  cases hheld

private theorem roleUnitForm_of_run {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hC : CollisionFreeRun calls E₀)
    (hb : BasisRowsLoaded E₀) (hax : AxiomRolesDeclared t E₀) (hcheck : t.check = .ok ())
    {Pay : PayloadRel} {g : Nat} (hg6 : 6 ≤ g)
    (hval : ∀ r ∈ roleGroup g, RoleValidationIn calls bAddr t g r) :
    ∀ a c, RoleUnitAt t g a → New (groupStore t E₀ Pay g) (groupStore t E₀ Pay (g + 1)) a →
      recordOf (groupStore t E₀ Pay (g + 1)) a = some c →
      (∃ d, c.info = .defn d) ∨ ∃ ax, c.info = .axio ax := by
  rintro a c ⟨r, hr, had, hk⟩ - hc
  have hE : recordOf E₀ a = some c := ((groupStore_recordOf hb (Nat.le_succ_of_le hg6)).mp hc).2
  rcases hk with hop | hs
  · obtain ⟨a₁, c₁, d, had₁, hc₁, hd, -⟩ :=
      validate_role_op_obs hcheck hC.runStore hC.hashedStored
        (show RoleVal.ValidateRoleIn calls bAddr t g r from hval r hr) hop
    have ea : a₁ = a := Option.some.inj (had₁.symm.trans had)
    rw [ea, hE] at hc₁
    left
    refine ⟨d, ?_⟩
    rw [Option.some.inj hc₁]
    exact hd
  · obtain ⟨c₂, ax, hc₂, hi, -⟩ := hax r hs a had
    right
    refine ⟨ax, ?_⟩
    rw [Option.some.inj (hE.symm.trans hc₂)]
    exact hi

private theorem keptRoles_of_run {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hC : CollisionFreeRun calls E₀)
    (hb : BasisRowsLoaded E₀) (hroots : RootsSafe t E₀) {Pay : PayloadRel}
    {rk : Nat → _root_.Address → Nat} {g : Nat} (hg6 : 6 ≤ g)
    (hval : ∀ r ∈ roleGroup g, RoleValidationIn calls bAddr t g r)
    {recs : List (Claim.TopRec calls bAddr t (some (valLimit g)))}
    (hw : GroupWalked calls bAddr t E₀ g recs) :
    ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ preludeRoles) →
      ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
      ∃ c, recordOf (groupStore t E₀ Pay (g + 1)) a = some c ∧ (∀ ms, c.info ≠ .muts ms) ∧
        InLogic c ∧
        (∀ cb, recordOf (groupStore t E₀ Pay (g + 1)) (Ix.Cert.ownerOf a c) = some cb →
          InLogic cb) ∧
        ((recordOf (groupStore t E₀ Pay g) a).isSome = true →
          ∃ n, (checkedRun calls bAddr t E₀ rk).checked a n) := by
  intro r hr hk hnot a had
  have h6 : 6 ≤ g + 1 := Nat.le_succ_of_le hg6
  have hgr : 6 ≤ Ix.SpecDigest.groupOf r := by
    rw [groupOf_of_mem_roleGroup hr]
    exact hg6
  have hwk : RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true := by
    rcases kept_walked hgr hk with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (Or.inr h) hnot
  obtain ⟨x, hx, hxa⟩ := hw.roots r hr hwk a had
  have hE : recordOf E₀ a = some x.c := by
    rw [← hxa]
    exact topRec_recordOf hC.hashedStored x
  have hsafe := hroots.bound r hwk a had
  refine ⟨x.c, (groupStore_recordOf hb h6).mpr
    ⟨storedBelow_of_adds hg6 (GroupAdds.reach (GroupReach.root hr hwk had)), hE⟩, ?_,
    (hsafe x.c hE).1, fun cb hcb => (hsafe x.c hE).2 cb ((groupStore_recordOf hb h6).mp hcb).2,
    fun _ => ⟨valLimit g, ?_⟩⟩
  · intro ms hms
    obtain ⟨a', had', h₀, h₁, ap, ptr, v, cs, ha, ev, hsub, -, -⟩ :=
      RoleVal.ValidateRoleIn.bound_load_safe
        (show RoleVal.ValidateRoleIn calls bAddr t g r from hval r hr)
        (RoleVal.roleSpecKind_of_walked r hwk)
    have e : a' = a := Option.some.inj (had'.symm.trans had)
    rw [e] at ha
    obtain ⟨ab, hab, hab'⟩ := ha
    rw [← hab'] at hE
    obtain ⟨raw, c', -, hh, hba, hx', -, hhead⟩ := Claim.get_ci_head hab ev
    have hcc : c' = x.c := hC.runStore.record_eq
      ((hC.runStore.recordOf_eq_recordAt _).symm.trans hE) (Core.hashed_mono hsub hh) hba hx'
    rw [hcc] at hhead
    exact hhead.notMuts ms hms
  · show UnitCheckedAt calls bAddr t E₀ a (some (valLimit g))
    rw [← hxa]
    exact unitCheckedAt_of_topRec hC.hashedStored x

private theorem readsDown_of_run {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hcheck : t.check = .ok ()) {Pay : PayloadRel} {g : Nat} (hg : 6 < g)
    (hcl : UsedClosed (groupStore t E₀ Pay g)) :
    ∀ R₁ x ci₀,
      ClosureStore t g (groupStore t E₀ Pay g) (groupStore t E₀ Pay (g + 1)) R₁ →
      (recordOf (groupStore t E₀ Pay g) x).isSome = true →
      IxVM.Consistency.Reads t R₁ x ci₀ →
      IxVM.Consistency.Reads t (groupStore t E₀ Pay g) x ci₀ := by
  intro R₁ x ci₀ hR₁ hx hr
  refine reads_of_closed_sub hcheck (wf_of_check hcheck) ?_ hcl ?_ hx hr
  · intro y c hy
    unfold recordOf at hy ⊢
    cases hgy : (groupStore t E₀ Pay g).consts.get? y with
    | none => rw [hgy] at hy; cases hy
    | some lc =>
      rw [hgy] at hy
      rw [hR₁.le₁.1 y lc hgy]
      exact hy
  · intro y b hy
    exact groupStore_reads_blobs hg y b
      (groupStore_loadedBlobs (Nat.lt_succ_of_lt hg) y b (hR₁.le₂.2 y b hy))

private theorem readsDownBasis_of_run {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hcheck : t.check = .ok ()) {Pay : PayloadRel} {g : Nat} (hg : g = 6) :
    ∀ R₁ x ci₀,
      ClosureStore t g (groupStore t E₀ Pay g) (groupStore t E₀ Pay (g + 1)) R₁ →
      (recordOf (groupStore t E₀ Pay g) x).isSome = true →
      IxVM.Consistency.Reads t R₁ x ci₀ →
      IxVM.Consistency.Reads t (groupStore t E₀ Pay g) x ci₀ := by
  subst hg
  intro R₁ x ci₀ hR₁ hx hr
  have hsub : ∀ y c, recordOf basisStore y = some c → recordOf R₁ y = some c := by
    intro y c hy
    unfold recordOf at hy ⊢
    cases hgy : basisStore.consts.get? y with
    | none => rw [hgy] at hy; cases hy
    | some lc =>
      rw [hgy] at hy
      rw [hR₁.le₁.1 y lc ((groupStore_basis_consts y).trans hgy)]
      exact hy
  rw [groupStore_six] at hx ⊢
  have h1 : IxVM.Consistency.ReadsIn t (recordOf basisStore) (fun y => R₁.blobs.get? y) x ci₀ :=
    reads_of_closed_sub (R := { basisStore with blobs := R₁.blobs }) (E₀ := R₁) hcheck
      (wf_of_check hcheck) hsub StoreInhabit.store_usedClosed (fun _ _ h => h) hx hr
  exact readsIn_litFree (fun _ _ h => basisStore_litFree h) h1

set_option maxHeartbeats 1600000 in
private theorem anchor_kind_ok_not_induct {k : F} {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hk : k = 30 ∨ k = 31 ∨ k = 38 ∨ k = 40)
    (ev : ObsFn Obs.W "KernelRoles::anchor_kind_ok" [.field k, v] h (.field 1) h' cs)
    {args : List (SourceValue F)}
    (hv : v = .construct "KernelTypes::KConstantInfo" "Induct" args) : False := by
  subst hv
  match Obs.«KernelRoles::anchor_kind_ok».obs ev with
  | .n30 (sg_velmfrir := sg) (he_xeykxhlo := he) ..
  | .n31 (sg_velmfrir := sg) (he_sxwtxnmc := he) .. =>
    cases sg with
    | Ctor _ _ _ _ _ _ _ _ hv' _ _ _ =>
      exact absurd (Value.construct.inj hv').2.1 (by decide)
    | other _ he0 _ _ =>
      rw [he0] at he
      exact absurd (Value.field.inj he) one_ne_zero
  | .n38 (sg_abgsitku := sg) (he_cqnyfhye := he) ..
  | .n40 (sg_abgsitku := sg) (he_iqfjvdhm := he) .. =>
    cases sg with
    | Defn _ _ _ _ _ hv' _ _ _ =>
      exact absurd (Value.construct.inj hv').2.1 (by decide)
    | other _ he0 _ _ =>
      rw [he0] at he
      exact absurd (Value.field.inj he) one_ne_zero
  | .other (hne_qbrqficx := h30) (hne_whbdvark := h31) (hne_dxmrrfvb := h38)
      (hne_fmpbplsa := h40) .. =>
    rcases hk with rfl | rfl | rfl | rfl
    · exact h30 rfl
    · exact h31 rfl
    · exact h38 rfl
    · exact h40 rfl

set_option maxHeartbeats 1600000 in
private theorem validateRole_literal_not_iPrj {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hS : LoadedReads.RunStore calls E₀)
    {r : Ix.Kernel.Role} (hr : r = .stringOfList ∨ r = .listNil ∨ r = .listCons ∨ r = .charOfNat)
    (hv : RoleValidationIn calls bAddr t (Ix.SpecDigest.groupOf r) r)
    {a : _root_.Address} (had : t.addressOf? r = some a)
    {c : Ixon.Constant} (hc : recordOf E₀ a = some c) {p : Ixon.InductiveProj}
    (hp : c.info = .iPrj p) : False := by
  have hsk1 : RoleVal.roleSpecKindNat r = 1 := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hk : Core.roleNum r = 30 ∨ Core.roleNum r = 31 ∨ Core.roleNum r = 38 ∨
      Core.roleNum r = 40 := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
  obtain ⟨h, h', x_rc, x_tbl, res, cs, -, htbl, ev, hsub⟩ := hv
  match Obs.«KernelRoles::validate_role».obs ev with
  | .n0 (ev124 := ev124) .. | .n2 (ev124 := ev124) .. | .n3 (ev124 := ev124) ..
  | .n4 (ev124 := ev124) .. | .n5 (ev124 := ev124) .. =>
    obtain ⟨hsk, -⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hsk1] at hsk
    exact absurd (Value.field.inj hsk) (by decide)
  | .n1 (v1 := v1) (m2 := m2) (v31 := v31) (m32 := m32) (p39 := p39) (cs45 := cs45)
      (ev14 := ev14) (ev47 := ev47) (ld41 := ld41) (ev194 := ev194) (hc227 := hc227) .. =>
    obtain ⟨-, a', ⟨ab, hab, rfl⟩, had'⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    have ea : Core.ixAddr ab = a := Option.some.inj (had'.symm.trans had)
    rw [← ea] at hc
    have hsub45 : ∀ cl ∈ cs45, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hc227]; simp [hcl])
    obtain ⟨raw, c', -, hh, hba, hde, -, hhead⟩ := Claim.get_ci_head hab ev47
    have hcc : c' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
      (Core.hashed_mono hsub45 hh) hba hde
    subst hcc
    obtain ⟨_, _, _, _, _, _, nl, ty, np, ni, x_blk, b, hld_ind, -, -⟩ :=
      hhead.iPrj p.idx p.block hp
    have hv31 : v31 = .construct "KernelTypes::KConstantInfo" "Induct"
        [nl, ty, np, ni, _, _, x_blk, _] := Except.ok.inj (ld41.symm.trans hld_ind)
    match Obs.«KernelRoles::validate_anchor».obs ev194 with
    | .n1 (ev_sdakvhwc := evk) (heq_ovguopqr := heq1) ..
    | .other (ev_sdakvhwc := evk) (heq_ovguopqr := heq1) .. =>
      rw [heq1] at evk
      exact anchor_kind_ok_not_induct hk evk hv31

private theorem literals_of_run {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {Pay : PayloadRel}
    (hC : CollisionFreeRun calls E₀) (hb : BasisRowsLoaded E₀) (hcheck : t.check = .ok ())
    (hvalAll : ∀ k, ∀ r ∈ roleGroup k, RoleValidationIn calls bAddr t k r)
    {g : Nat} (hg6 : 6 ≤ g)
    (hcl : UsedClosed (groupStore t E₀ Pay (g + 1))) :
    ∀ A c ind, New (groupStore t E₀ Pay g) (groupStore t E₀ Pay (g + 1)) A →
      recordOf (groupStore t E₀ Pay (g + 1)) A = some c →
      c.info = .muts #[.indc ind] →
      keyOf t (memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.stringOfListName ∧
      keyOf t (memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.listNilName ∧
      keyOf t (memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.listConsName ∧
      keyOf t (memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.charOfNatName := by
  intro A c ind _ hc hmuts
  have hmemR' : recordOf (groupStore t E₀ Pay (g + 1)) (memberAddr A 0 (.indc ind)) =
      some (memberProjection A 0 (.indc ind)) :=
    (hcl.2 A c #[.indc ind] hc hmuts 0 (.indc ind) rfl).1
  have hmemE : recordOf E₀ (memberAddr A 0 (.indc ind)) =
      some (memberProjection A 0 (.indc ind)) :=
    ((groupStore_recordOf hb (Nat.le_succ_of_le hg6)).mp hmemR').2
  have hne : ∀ r : Ix.Kernel.Role,
      (r = .stringOfList ∨ r = .listNil ∨ r = .listCons ∨ r = .charOfNat) →
      keyOf t (memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.roleKey r := by
    intro r hr hk
    have had : t.addressOf? r = some (memberAddr A 0 (.indc ind)) :=
      Core.addressOf_of_keyOf (wf_of_check hcheck) (by rw [LoadedReads.keyOf_eq]; exact hk)
    exact validateRole_literal_not_iPrj hC.runStore hr
      (hvalAll _ r (role_mem_roleGroup r)) had hmemE rfl
  exact ⟨hne .stringOfList (Or.inl rfl),
    hne .listNil (Or.inr (Or.inl rfl)),
    hne .listCons (Or.inr (Or.inr (Or.inl rfl))),
    hne .charOfNat (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- **Unconditional `GroupStoresOfRun`**: discharges every group's store admission and reading
clause directly from the plain walk store sequence `groupStore t E₀ noPayload` and `walkRank`,
with zero advice payload and zero remaining family clauses. -/
theorem groupStoresOfRun_closed (calls : List (Call F)) :
    GroupStoresOfRun calls := by
  intro hbd V extra hextra a tb t htb hadm hall hpin hval
  by_cases hcol : V.HashedCollision extra calls
  · exact Or.inl hcol
  right
  have hnoColl : ∀ b₁ b₂ : ByteArray, Hashed calls b₁ → Hashed calls b₂ →
      Address.blake3Pure b₁ = Address.blake3Pure b₂ → b₁ = b₂ := by
    rcases Claim.noColl_or_hashedCollision V extra calls with h | h
    · exact absurd h hcol
    · exact h
  have hw0 : Claim.WalkedClaim calls t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) [] :=
    Claim.walkedClaim_envOfRecs (seeds := []) hnoColl [] hadm (by simp)
      (by intro r hr; cases hr)
  have hload : LoadedBy calls (Claim.runEnv ⟨a, tb⟩ (t := t) calls) :=
    Claim.envOfRecs_loadedBy (t := t) ⟨a, tb⟩ calls []
  have hS := LoadedReads.RunStore.of_walkedClaim hload hw0
  have hH := LoadedReads.hashedRecordsStored_of_walkedClaim hw0
  have hC : CollisionFreeRun calls (Claim.runEnv ⟨a, tb⟩ (t := t) calls) :=
    collisionFreeRun_of_no_collision hextra hcol hS hH
  have hb := basisRows_of_run hC hpin hval
  have hax := axiomRoles_of_run hC hval
  have hbr : BasisRolesStored t := basisRolesStored_of_pinned hpin
  have hcheck : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have hroots : RootsSafe t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) :=
    RootsSafe.of_run hC hval (rootsAndTheoremsSafe_of_run hC hval)
  have hvalAll : ∀ g, ∀ r ∈ roleGroup g, RoleValidationIn calls a t g r := by
    intro g r hr
    by_cases hg : g < 77
    · exact hval g hg r hr
    · rw [roleGroup_eq_nil (by rw [groups_length]; omega)] at hr
      cases hr
  have hws : ∀ k, ∃ recs, GroupWalked calls a t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) k recs :=
    fun k => groupWalked_exists hH (hvalAll k)
  have hP : PayloadFacts t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload :=
    payloadFacts_none t _
  have hblock := blockSteps_of_run hC hvalAll hws
  have hnp : ∀ k x, ¬ PayReach t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload k x :=
    fun _ _ h => PayReach.none h
  have hpayOp : ∀ g x, PayReach t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload g x →
      OpEarlier t g x :=
    fun _ _ h => (PayReach.none h).elim
  refine ⟨fun g => walkRank (Classical.choose (hws g)),
    groupStore t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload,
    groupStore_basis_consts, groupStore_basis_blobs, fun g hg6 hg => ⟨?_, ?_, ?_⟩⟩
  · have hw := Classical.choose_spec (hws g)
    exact
      { mono := groupStore_mono hb hg6
        monoBlobs := groupStore_monoBlobs hg6
        loaded := groupStore_loaded hb (Nat.le_succ_of_le hg6)
        loadedBlobs := groupStore_loadedBlobs (Nat.lt_succ_of_le hg6)
        hashed := groupStore_hashed hS hb (Nat.lt_succ_of_le hg6)
        usedClosed :=
          groupStore_usedClosed_all hC hb hbr hax hP hws (g + 1) (Nat.le_succ_of_le hg6)
        committed := groupStore_committed hC hb (Nat.le_succ_of_le hg6)
        zeroFree := groupStore_zeroFree hC hb (Nat.lt_succ_of_le hg6)
        rankUsed := groupStore_rankUsed hC hb hbr hax hP hws hg6 hw (fun _ _ h => h)
        rankOwner := groupStore_rankOwner hC hb hax hg6 hw (fun _ _ h => h)
        projMember := groupStore_projMember hC hb hax hP hg6 hw
        standing := standing_of_rootsSafe hC hb hpin hP hval hroots g hg6 hg
        logic := logic_of_rootsSafe hC hb hP hval hroots g hg6 hg
        validated := fun _ _ => trivial
        kept := groupStore_kept hC hb hax hg6 hw
        opsOwn := groupStore_opsOwn hC hb hax hP hcheck hvalAll hg6 hw
          (walkStepsOrdered_all hC hvalAll hblock g) (hpayOp g)
        unitsLast := groupStore_unitsLast hC hb hax hP hpin hws hg6 (hvalAll g) hw
          (walkStepsOrdered_all hC hvalAll hblock g) (hpayOp g)
        evidenceRefs := groupStore_evidenceRefs hC hb hbr hax hP hws hg6 hw
        eqnsBound := groupStore_eqnsBound hC hb hg6 hw
        eqnsProofs := groupStore_eqnsProofs hC hb hg6 hw
        eqnsAnchors := groupStore_eqnsAnchors hC hb hg6 hw
        walkedAnchors := groupStore_walkedAnchors hC hb hg6 hw }
  · exact
      { blobs := groupStore_reads_blobs (Nat.lt_succ_of_le hg6)
        reads := groupStore_reads hcheck hC hb hbr hax hP hws hg6 }
  · have hw := Classical.choose_spec (hws g)
    have hcl1 := groupStore_usedClosed_all hC hb hbr hax hP hws (g + 1) (Nat.le_succ_of_le hg6)
    have hreach : ∀ A c, New (groupStore t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload g)
        (groupStore t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload (g + 1)) A →
        recordOf (groupStore t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) noPayload (g + 1)) A = some c →
        UnitKind c → GroupReach t (Claim.runEnv ⟨a, tb⟩ (t := t) calls) g A := by
      intro A c hnew hc hk
      have hE := ((groupStore_recordOf hb (Nat.le_succ_of_le hg6)).mp hc).2
      rcases new_reach_cases hC hb hax hP hg6 hw hnew hE (unitKind_not_proj hk)
          (fun _ => unitKind_not_axiom hk) with h | h
      · exact h
      · exact (hnp g A h).elim
    exact
      { noPinned := noPinned_of_run hb hpin hcheck hg6 hcl1
        roleUnitForm := roleUnitForm_of_run hC hb hax hcheck hg6 (hval g hg)
        keptRoles := keptRoles_of_run hC hb hroots hg6 (hval g hg) hw
        readsDown := if hgt : 6 < g then
            readsDown_of_run hcheck hgt
              (groupStore_usedClosed_all hC hb hbr hax hP hws g hg6)
          else
            readsDownBasis_of_run hcheck (by omega)
        checked := fun A c hnew hc hk => by
          rcases groupStore_checked hC hb hax hP hg6 hw A c hnew hc hk with h | h
          · exact h
          · exact (hnp g A h).elim
        notInert := fun A c x hnew hc hk _ hused =>
          walkedRef_not_inert hC hval hw (hreach A c hnew hc hk) hused
        needOk := fun A c x hnew hc hk _ hused =>
          walkedRef_needOk hC hb hpin hax hval hroots hg hw (hreach A c hnew hc hk) hused
        literals := literals_of_run hC hb hcheck hvalAll hg6 hcl1 }

end IxVM.Refinement.Binding
