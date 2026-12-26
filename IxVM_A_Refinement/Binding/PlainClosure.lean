import IxVM_A_Refinement.Binding.FoldFamily
import IxVM_A_Refinement.Binding.ReadsAgree
import IxVM_A_Refinement.Binding.UnitDefn
import IxVM_A_Refinement.Binding.OpInstall
import IxVM_A_Refinement.Assembly.TypingFold

/-! # Plain closure fold of a validation group (no advice payload, no family map)

Every unit new in group `g` other than the group's role unit (if any) is stepped in rank order
over the closure's store `closureStore t g R R'` by its own `OverUnitStep`.

* `ClosureStore`, `closureStore`, `closureStore_spec`, `closureStore_usedClosed`,
  `closureStore_hashed`, `closureStore_committed`, `closureStore_zeroFree`,
  `reads_closureStore`, `keptIn_closureStore`, `reads_closureStore_of_R`, `constAddr_record`,
  `constAddr_same`: the closure's store (the group's store `R'` minus its new role unit, if any)
  and constant-address ownership in a used-closed store.
* `PlainClosureFacts`: the 8 plain per-group facts proved of every accepted binding run.
* `PlainClosureCtx`, `PlainClosureUnitSteps`: the context handed to each unit's step and the
  unified step interface for all unit kinds (definitions, theorems/opaques, definition blocks,
  standalone recursors, native inductive blocks, modeled inductive blocks, and modeled recursor
  blocks).
* `plainClosureFold`, `plainClosureFold_run`, `closureStepOverW_of_plain`: the `UnitFold` over
  new non-role-unit records producing `ClosureStepOverW`.
-/

universe u

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)
open Ix.Kernel (ConstantInfo)

set_option linter.unusedVariables false

/-! ## The closure's store -/

/-- **A role unit of a group is at one address.** -/
theorem roleUnitAt_unique {t : Ix.Kernel.RoleTable} {g : Nat} {a a' : _root_.Address}
    (h : RoleUnitAt t g a) (h' : RoleUnitAt t g a') : a = a' := by
  obtain ⟨r, hr, ha, hk⟩ := h
  obtain ⟨r', hr', ha', -⟩ := h'
  have hs := roleGroup_unit hr hk
  rw [hs, List.mem_singleton] at hr'
  subst hr'
  rw [ha] at ha'
  exact Option.some.inj ha'

/-- **The record of a role unit of group `g`, new in the group.** -/
def NewUnit (t : Ix.Kernel.RoleTable) (g : Nat) (R R' : Ixon.Env) (a : _root_.Address) : Prop :=
  RoleUnitAt t g a ∧ New R R' a

open Classical in
/-- **The closure's store**: `R'` without the group's new role unit, if any. -/
noncomputable def closureStore (t : Ix.Kernel.RoleTable) (g : Nat) (R R' : Ixon.Env) :
    Ixon.Env :=
  if h : ∃ a, NewUnit t g R R' a then
    { R' with consts := R'.consts.erase (Classical.choose h) }
  else R'

/-- A record that is not a projection is its own owner. -/
theorem isProj_of_ownerOf_ne {a : _root_.Address} {c : Ixon.Constant}
    (h : Ix.Cert.ownerOf a c ≠ a) : IsProj c := by
  unfold Ix.Cert.ownerOf at h
  cases hi : c.info with
  | dPrj p => exact Or.inl ⟨p, hi⟩
  | iPrj p => exact Or.inr (Or.inl ⟨p, hi⟩)
  | cPrj p => exact Or.inr (Or.inr (Or.inl ⟨p, hi⟩))
  | rPrj p => exact Or.inr (Or.inr (Or.inr ⟨p, hi⟩))
  | defn _ => rw [hi] at h; exact (h rfl).elim
  | axio _ => rw [hi] at h; exact (h rfl).elim
  | quot _ => rw [hi] at h; exact (h rfl).elim
  | recr _ => rw [hi] at h; exact (h rfl).elim
  | muts _ => rw [hi] at h; exact (h rfl).elim

section Store

variable {t : Ix.Kernel.RoleTable} {g : Nat} {R R' : Ixon.Env}

theorem closureStore_blobs : (closureStore t g R R').blobs = R'.blobs := by
  unfold closureStore
  split <;> rfl

theorem closureStore_none {x : _root_.Address} (hx : NewUnit t g R R' x) :
    (closureStore t g R R').consts.get? x = none := by
  unfold closureStore
  split
  · next h =>
    have e : Classical.choose h = x := roleUnitAt_unique (Classical.choose_spec h).1 hx.1
    show (R'.consts.erase (Classical.choose h)).get? x = none
    rw [e, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_erase]
    simp
  · next h => exact absurd ⟨x, hx⟩ h

theorem closureStore_get {x : _root_.Address} (hx : ¬ NewUnit t g R R' x) :
    (closureStore t g R R').consts.get? x = R'.consts.get? x := by
  unfold closureStore
  split
  · next h =>
    have hne : (Classical.choose h == x) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hx (e ▸ Classical.choose_spec h)
    show (R'.consts.erase (Classical.choose h)).get? x = R'.consts.get? x
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_erase, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Std.HashMap.get?_eq_getElem?]
  · rfl

theorem recordOf_closureStore_none {x : _root_.Address} (hx : NewUnit t g R R' x) :
    recordOf (closureStore t g R R') x = none := by
  unfold recordOf
  rw [closureStore_none hx]
  rfl

theorem recordOf_closureStore {x : _root_.Address} (hx : ¬ NewUnit t g R R' x) :
    recordOf (closureStore t g R R') x = recordOf R' x := by
  unfold recordOf
  rw [closureStore_get hx]

/-- The closure's store holds no more than `R'`. -/
theorem closureStore_le : StoreLe (closureStore t g R R') R' := by
  refine ⟨fun a lc h => ?_, fun a b h => ?_⟩
  · by_cases hu : NewUnit t g R R' a
    · rw [closureStore_none hu] at h
      cases h
    · rw [closureStore_get hu] at h
      exact h
  · rw [closureStore_blobs] at h
    exact h

/-- A record of the closure's store is `R'`'s, at an address holding no new role-unit record. -/
theorem recordOf_closureStore_down {x : _root_.Address} {c : Ixon.Constant}
    (h : recordOf (closureStore t g R R') x = some c) :
    recordOf R' x = some c ∧ ¬ NewUnit t g R R' x := by
  by_cases hu : NewUnit t g R R' x
  · rw [recordOf_closureStore_none hu] at h
    cases h
  · exact ⟨(recordOf_closureStore hu).symm.trans h, hu⟩

variable {ρ : BRun}

/-- A record new in the group has no bytes in `R`. -/
theorem new_get_none (hadm : Admits ρ t g R R') {a : _root_.Address} (h : New R R' a) :
    R.consts.get? a = none := by
  cases hR : R.consts.get? a with
  | none => rfl
  | some lc =>
    exfalso
    have h' := hadm.mono a lc hR
    have e : recordOf R' a = recordOf R a := by
      unfold recordOf
      rw [h', hR]
    obtain ⟨h1, h2⟩ := h
    rw [e, h2] at h1
    simp at h1

theorem not_newUnit_of_get (hadm : Admits ρ t g R R') {a : _root_.Address}
    {lc : Ixon.LazyConstant} (h : R.consts.get? a = some lc) : ¬ NewUnit t g R R' a := by
  intro hu
  rw [new_get_none hadm hu.2] at h
  cases h

theorem not_newUnit_of_record {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf R a = some c) : ¬ NewUnit t g R R' a := by
  intro hu
  rw [hu.2.2] at h
  cases h

theorem recordOf_closureStore_of_R (hadm : Admits ρ t g R R') {x : _root_.Address}
    {c : Ixon.Constant} (h : recordOf R x = some c) :
    recordOf (closureStore t g R R') x = some c := by
  rw [recordOf_closureStore (not_newUnit_of_record h)]
  exact recordOf_of_loaded hadm.mono h

/-- **The closure's store is a `ClosureStore`.** -/
theorem closureStore_spec (hadm : Admits ρ t g R R') :
    ClosureStore t g R R' (closureStore t g R R') where
  le₁ := ⟨fun a lc h => by
      rw [closureStore_get (not_newUnit_of_get hadm h)]
      exact hadm.mono a lc h,
    fun a b h => by
      rw [closureStore_blobs]
      exact hadm.monoBlobs a b h⟩
  le₂ := closureStore_le
  blobs := fun x b h => by
    rw [closureStore_blobs]
    exact h
  units := fun a h1 h2 => by
    by_cases hu : NewUnit t g R R' a
    · exact hu.1
    · rw [closureStore_get hu] at h2
      rw [h2] at h1
      cases h1

/-- A record new in the closure's store is new in the group and no new role unit's. -/
theorem new_of_closureStore {a : _root_.Address} (h : New R (closureStore t g R R') a) :
    New R R' a ∧ ¬ NewUnit t g R R' a := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨hc', hu⟩ := recordOf_closureStore_down hc
  exact ⟨⟨by rw [hc']; rfl, h2⟩, hu⟩

theorem new_closureStore_of {a : _root_.Address} (h : New R R' a)
    (hu : ¬ NewUnit t g R R' a) : New R (closureStore t g R R') a :=
  ⟨by rw [recordOf_closureStore hu]; exact h.1, h.2⟩

/-- The record of a new role unit, a definition or an axiom, is no projection and no block. -/
theorem newUnit_not_proj_block
    (hform : ∀ a c, RoleUnitAt t g a → New R R' a → recordOf R' a = some c →
      (∃ d, c.info = .defn d) ∨ ∃ ax, c.info = .axio ax)
    {a : _root_.Address} {c : Ixon.Constant} (hu : NewUnit t g R R' a)
    (hc : recordOf R' a = some c) : ¬ IsProj c ∧ ¬ IsBlock c := by
  rcases hform a c hu.1 hu.2 hc with ⟨d, hd⟩ | ⟨ax, hax⟩
  · exact ⟨fun hp => standalone_not_proj (Or.inl ⟨d, hd⟩) hp,
      fun hb => standalone_not_block (Or.inl ⟨d, hd⟩) hb⟩
  · exact ⟨fun hp => standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hax⟩))) hp,
      fun hb => standalone_not_block (Or.inr (Or.inr (Or.inl ⟨ax, hax⟩))) hb⟩

/-- **The closure's store is closed under what its records use.** -/
theorem closureStore_usedClosed (hadm : Admits ρ t g R R') (hR : UsedClosed R)
    (hform : ∀ a c, RoleUnitAt t g a → New R R' a → recordOf R' a = some c →
      (∃ d, c.info = .defn d) ∨ ∃ ax, c.info = .axio ax) :
    UsedClosed (closureStore t g R R') := by
  have hup : ∀ x, ¬ NewUnit t g R R' x → (recordOf R' x).isSome = true →
      (recordOf (closureStore t g R R') x).isSome = true := by
    intro x hx h
    rw [recordOf_closureStore hx]
    exact h
  have hR'c := hadm.usedClosed
  refine ⟨fun a c hc => ?_, fun B c ms hc hms i m hm => ?_⟩
  · obtain ⟨hc', hna⟩ := recordOf_closureStore_down hc
    obtain ⟨hown, hrefs⟩ := hR'c.1 a c hc'
    refine ⟨hup _ ?_ hown, fun i hi x hx => hup _ ?_ (hrefs i hi x hx)⟩
    · intro hu
      obtain ⟨cO, hcO⟩ := Option.isSome_iff_exists.mp hown
      by_cases hoa : Ix.Cert.ownerOf a c = a
      · rw [hoa] at hu
        exact hna hu
      · have hp : IsProj c := isProj_of_ownerOf_ne hoa
        cases hRa : recordOf R a with
        | some c₀ =>
          have hcc : c₀ = c := Option.some.inj ((recordOf_of_loaded hadm.mono hRa).symm.trans hc')
          subst hcc
          obtain ⟨hownR, -⟩ := hR.1 a c₀ hRa
          rw [hu.2.2] at hownR
          cases hownR
        | none =>
          have hnew : New R R' a := ⟨by rw [hc']; rfl, hRa⟩
          obtain ⟨cb, hcb, hconst⟩ := hadm.projMember a c hnew hc' hp
          rw [hcO] at hcb
          have hcc : cO = cb := Option.some.inj hcb
          subst hcc
          rcases hconst with ⟨he, -⟩ | ⟨ms, -, -, hms, -, -⟩
          · exact hoa he.symm
          · exact (newUnit_not_proj_block hform hu hcO).2 ⟨ms, hms⟩
    · intro hu
      cases hRa : recordOf R a with
      | some c₀ =>
        have hcc : c₀ = c := Option.some.inj ((recordOf_of_loaded hadm.mono hRa).symm.trans hc')
        subst hcc
        obtain ⟨-, hrefsR⟩ := hR.1 a c₀ hRa
        have hxR := hrefsR i hi x hx
        rw [hu.2.2] at hxR
        cases hxR
      | none =>
        have hnew : New R R' a := ⟨by rw [hc']; rfl, hRa⟩
        exact hadm.unitsLast a x hnew ⟨c, i, hc', hi, hx⟩ hu.1
  · obtain ⟨hc', -⟩ := recordOf_closureStore_down hc
    obtain ⟨hmem, hctor⟩ := hR'c.2 B c ms hc' hms i m hm
    have hnot : ∀ y p, recordOf R' y = some p → IsProj p → ¬ NewUnit t g R R' y :=
      fun y p hy hp hu => (newUnit_not_proj_block hform hu hy).1 hp
    refine ⟨?_, fun ind hind j hj => ?_⟩
    · rw [recordOf_closureStore (hnot _ _ hmem (memberProjection_isProj B i m))]
      exact hmem
    · have h2 := hctor ind hind j hj
      rw [recordOf_closureStore (hnot _ _ h2 (constructorProjection_isProj B i j))]
      exact h2

theorem closureStore_hashed (hadm : Admits ρ t g R R') :
    EnvSelfHashed (closureStore t g R R') :=
  ⟨fun a lc h => hadm.hashed.1 a lc (closureStore_le.1 a lc h),
    fun a b h => hadm.hashed.2 a b (closureStore_le.2 a b h)⟩

theorem closureStore_committed (hadm : Admits ρ t g R R') :
    AgreesCommitted (closureStore t g R R') :=
  fun p hp lc h => hadm.committed p hp lc (closureStore_le.1 _ lc h)

theorem closureStore_zeroFree (hadm : Admits ρ t g R R') :
    (closureStore t g R R').consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      (closureStore t g R R').blobs.get? Ix.HostAdmission.Merkle.padding = none := by
  refine ⟨?_, ?_⟩
  · cases h : (closureStore t g R R').consts.get? Ix.HostAdmission.Merkle.padding with
    | none => rfl
    | some lc =>
      have h' := closureStore_le.1 _ lc h
      rw [hadm.zeroFree.1] at h'
      cases h'
  · rw [closureStore_blobs]
    exact hadm.zeroFree.2

/-- **A reading over `R'` of an address with no new role-unit record is a reading over the
closure's store.** -/
theorem reads_closureStore
    (hform : ∀ a c, RoleUnitAt t g a → New R R' a → recordOf R' a = some c →
      (∃ d, c.info = .defn d) ∨ ∃ ax, c.info = .axio ax)
    {x : _root_.Address} {ci₀ : ConstantInfo .anon} (hx : ¬ NewUnit t g R R' x)
    (h : Reads t R' x ci₀) : Reads t (closureStore t g R R') x ci₀ := by
  unfold Reads at h ⊢
  refine readsIn_of_agree (fun y c hy hk => ?_) (fun y b hb => ?_) (fun c hc => ?_) h
  · have hny : ¬ NewUnit t g R R' y := by
      intro hu
      rcases hform y c hu.1 hu.2 hy with ⟨d, hd⟩ | ⟨ax, hd⟩ <;>
        rcases hk with ⟨ms, hk⟩ | ⟨p, hk⟩ <;> (rw [hd] at hk; cases hk)
    rw [recordOf_closureStore hny]
    exact hy
  · show (closureStore t g R R').blobs.get? y = some b
    rw [closureStore_blobs]
    exact hb
  · rw [recordOf_closureStore hx]
    exact hc

/-- **What a constant keeps of a record of `R` it keeps over the closure's store.** -/
theorem keptIn_closureStore (hadm : Admits ρ t g R R') {x : _root_.Address}
    {ci : ConstantInfo .anon}
    (h : KeptIn t (recordOf R) (fun y => R.blobs.get? y) x ci) :
    KeptIn t (recordOf (closureStore t g R R')) (fun y => (closureStore t g R R').blobs.get? y)
      x ci := by
  obtain ⟨hax, ci₀, hr, hst⟩ := h
  refine ⟨fun c ax hc hinfo => ?_, ci₀,
    ReadsIn.mono (fun y c hy => recordOf_closureStore_of_R hadm hy)
      (fun y b hb => by
        show (closureStore t g R R').blobs.get? y = some b
        rw [closureStore_blobs]
        exact hadm.monoBlobs y b hb) hr, hst⟩
  obtain ⟨c₀, hc₀, -⟩ := hr
  rw [recordOf_closureStore_of_R hadm hc₀] at hc
  have hcc : c₀ = c := Option.some.inj hc
  rw [← hcc] at hinfo
  exact hax c₀ ax hc₀ hinfo

/-- A reading over `R` is a reading over the closure's store. -/
theorem reads_closureStore_of_R (hadm : Admits ρ t g R R') {x : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : Reads t R x ci₀) :
    Reads t (closureStore t g R R') x ci₀ :=
  ReadsIn.mono (fun y c hy => recordOf_closureStore_of_R hadm hy)
    (fun y b hb => by
      show (closureStore t g R R').blobs.get? y = some b
      rw [closureStore_blobs]
      exact hadm.monoBlobs y b hb) h

/-- **A record store for the closure's store is one for `R`.** -/
theorem recordsFor_R_of_closureStore (hadm : Admits ρ t g R R') {E : Ixon.Env}
    (hE : RecordsFor (closureStore t g R R') E) : RecordsFor R E :=
  ⟨hE.1, fun a c h => hE.2.1 a c (recordOf_closureStore_of_R hadm h),
    fun x b h => hE.2.2.1 x b ((closureStore_spec hadm).le₁.2 x b h), hE.2.2.2⟩

end Store

/-! ## Constant addresses in a store closed under block members -/

section ConstAddr

variable {S : Ixon.Env}

/-- **A constant address is its record's own address, or holds a projection record of the
block.** -/
theorem constAddr_record (hS : UsedClosed S) {A x : _root_.Address} {c : Ixon.Constant}
    (hc : recordOf S A = some c) (hx : ConstAddrOf A c x) :
    (x = A ∧ Standalone c) ∨
      (IsBlock c ∧ ∃ P, recordOf S x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A) := by
  rcases hx with h | ⟨ms, i, m, hms, hm, hxm⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨ms, hms⟩, ?_⟩
    obtain ⟨hmem, hctor⟩ := hS.2 A c ms hc hms i m hm
    rcases hxm with hxe | ⟨ind, j, hind, hj, hxe⟩
    · rw [hxe]
      exact ⟨_, hmem, memberProjection_isProj A i m, ownerOf_memberProjection _ A i m⟩
    · rw [hxe]
      exact ⟨_, hctor ind hind j hj, constructorProjection_isProj A i j,
        ownerOf_constructorProjection _ A i j⟩

/-- **Two records of the store with a constant address in common are one record.** -/
theorem constAddr_same (hS : UsedClosed S) {A A' x : _root_.Address} {c c' : Ixon.Constant}
    (hc : recordOf S A = some c) (hc' : recordOf S A' = some c') (hx : ConstAddrOf A c x)
    (hx' : ConstAddrOf A' c' x) : A = A' := by
  rcases constAddr_record hS hc hx with ⟨h1, hs⟩ | ⟨hb, P, hP, hPp, hPo⟩
  · rcases constAddr_record hS hc' hx' with ⟨h1', hs'⟩ | ⟨hb', P', hP', hPp', hPo'⟩
    · exact h1.symm.trans h1'
    · rw [h1, hc] at hP'
      have hcc : c = P' := Option.some.inj hP'
      rw [hcc] at hs
      exact (standalone_not_proj hs hPp').elim
  · rcases constAddr_record hS hc' hx' with ⟨h1', hs'⟩ | ⟨hb', P', hP', hPp', hPo'⟩
    · rw [h1', hc'] at hP
      have hcc : c' = P := Option.some.inj hP
      rw [hcc] at hs'
      exact (standalone_not_proj hs' hPp).elim
    · rw [hP] at hP'
      have hPP : P = P' := Option.some.inj hP'
      rw [← hPP] at hPo'
      exact hPo.symm.trans hPo'

end ConstAddr

/-! ## The plain closure fold context and unit step interface -/

/-- **What the plain closure fold hands every unit's step.** -/
structure PlainClosureCtx (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (ρ : BRun) (t : Ix.Kernel.RoleTable) (g : Nat) (R R' R₁ : Ixon.Env)
    (env : Ix.Kernel.Env .anon) : Prop where
  bnd : BndOver.{u} L t (· < g) R env
  walked : WalkedStored ρ t (· < g) R env
  stored : RecordsStored t R env
  admits : Admits ρ t g R R'
  reads : AdmitsReads ρ t R R'
  facts : PlainClosureFacts ρ t g R R'
  store : ClosureStore t g R R' R₁
  closed : UsedClosed R₁
  levelsParams : StoreLevelsParams t R₁
  noUnit : ∀ a, RoleUnitAt t g a → New R R' a → R₁.consts.get? a = none

/-- **`OverUnitStep` instantiated at the single environment `env`**, for checked-route modeled
steps whose positivity pass uses provenance of the keys already stored in `env`. -/
def OverUnitStepAt (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop) (t : Ix.Kernel.RoleTable)
    (G : Nat → Prop) (R : Ixon.Env) (env : Ix.Kernel.Env .anon) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant) : Prop :=
  ∀ (Reg : NativeFam .anon → Prop),
    (env.consts.map (·.name)).Nodup →
    (∀ E, RecordsFor R E → ∀ lim, Carried lim → LimWithin G t lim →
      FoldClauseWith.{u} L t E lim env Reg) →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ (new : List (Ix.Kernel.ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop),
      (new.map (·.name)).Nodup ∧ (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ E, RecordsFor R E → ∀ lim, Carried lim → LimWithin G t lim →
        FoldClauseWith.{u} L t E lim ⟨new ++ env.consts⟩ Reg') ∧
      (∀ ci ∈ new, ci.name ∉ RoleOps.opNames) ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) ∧
      Ix.Kernel.EnvExt env ⟨new ++ env.consts⟩

/-- Any `OverUnitStep` specializes directly to `OverUnitStepAt` at `env`. -/
theorem OverUnitStep.at {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {G : Nat → Prop} {R : Ixon.Env}
    {env : Ix.Kernel.Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    (h : OverUnitStep.{u} L t G R env E₀ A c) :
    OverUnitStepAt.{u} L t G R env E₀ A c :=
  fun Reg hnd hcl href hfr => h env Reg (fun _ hci => hci) hnd hcl href hfr

/-- **The step of every new unit of group `g`'s closure** (uniformly covering definitions,
theorems/opaques, definition blocks, standalone recursors, native inductive blocks, modeled
inductive blocks, and modeled recursor blocks). -/
def PlainClosureUnitSteps (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (ρ : BRun) (t : Ix.Kernel.RoleTable) (g : Nat) : Prop :=
  ∀ (R R' R₁ : Ixon.Env) (env envT : Ix.Kernel.Env .anon) (A : _root_.Address)
    (c : Ixon.Constant),
    PlainClosureCtx.{u} L ρ t g R R' R₁ env →
    (∀ ci ∈ env.consts, ci ∈ envT.consts) → (envT.consts.map (·.name)).Nodup →
    (∀ ci ∈ (claimedEnv envT).consts, (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) a ci) →
    New R R₁ A → recordOf R₁ A = some c → UnitKind c → (∃ x, ConstAddrOf A c x) →
    (∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x) →
    OverUnitStepAt.{u} L t (· < g) R₁ envT ρ.E₀ A c

/-! ## Extensions keeping successful lookups (for `OpsPinned` and `Shapes`) -/

section FindExt

variable {env env' : Ix.Kernel.Env .anon}

private theorem testFind_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    {f : Option (ConstantInfo .anon) → Bool} {k : Ix.Kernel.Key .anon}
    (h : f (env.find? k) = true) (hnone : f none = false) : f (env'.find? k) = true := by
  cases hk : env.find? k with
  | none =>
    rw [hk, hnone] at h
    cases h
  | some c =>
    rw [hfind hk]
    rw [hk] at h
    exact h

private theorem key_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    {k : Ix.Kernel.Key .anon} (hk : env.find? k ≠ none) : env'.find? k = env.find? k := by
  cases hc : env.find? k with
  | none => exact absurd hc hk
  | some c => exact hfind hc

private theorem natOpCod_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    {c : Core.KKey} {e : Core.KExpr}
    (hc : Ix.Kernel.natOpCod env c e = true) : Ix.Kernel.natOpCod env' c e = true := by
  unfold Ix.Kernel.natOpCod at hc ⊢
  by_cases hcb : (c = Ix.Kernel.natBeqName || c = Ix.Kernel.natBleName) = true
  · rw [ite_eq_left hcb] at hc ⊢
    simp only [Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    cases hf : env.find? Ix.Kernel.boolName with
    | none => rw [hf] at h2; exact nomatch h2
    | some ci => rw [hfind hf]; rw [hf] at h2; exact h2
  · rw [ite_eq_right hcb] at hc ⊢
    exact hc

private theorem natOpTyPinned_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    {c : Core.KKey} {ty : Core.KExpr}
    (hp : Ix.Kernel.natOpTyPinned env c ty = true) : Ix.Kernel.natOpTyPinned env' c ty = true := by
  unfold Ix.Kernel.natOpTyPinned at hp ⊢
  by_cases hc : c = Ix.Kernel.natPredName
  · rw [ite_eq_left hc] at hp ⊢
    cases ty with
    | forallE dom body mb =>
      have hp' : (dom == .const Ix.Kernel.natName [] && Ix.Kernel.natOpCod env c body) = true := hp
      show (dom == .const Ix.Kernel.natName [] && Ix.Kernel.natOpCod env' c body) = true
      simp only [Bool.and_eq_true] at hp' ⊢
      exact ⟨hp'.1, natOpCod_findExt hfind hp'.2⟩
    | _ => exact nomatch hp
  · rw [ite_eq_right hc] at hp ⊢
    cases ty with
    | forallE dom b mb =>
      cases b with
      | forallE dom2 body mb2 =>
        have hp' : (dom == .const Ix.Kernel.natName [] && dom2 == .const Ix.Kernel.natName [] &&
            Ix.Kernel.natOpCod env c body) = true := hp
        show (dom == .const Ix.Kernel.natName [] && dom2 == .const Ix.Kernel.natName [] &&
            Ix.Kernel.natOpCod env' c body) = true
        simp only [Bool.and_eq_true] at hp' ⊢
        exact ⟨hp'.1, natOpCod_findExt hfind hp'.2⟩
      | _ => exact nomatch hp
    | _ => exact nomatch hp

/-- **The stored operations' pins are kept** where no operation's key is stored anew. -/
theorem plain_opsPinned_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    (h : RoleOps.OpsPinned env)
    (hnew : ∀ n ∈ RoleOps.opNames, (env'.find? n).isSome = true → (env.find? n).isSome = true) :
    RoleOps.OpsPinned env' := by
  intro n hn hs
  obtain ⟨cv, v, hint, hf, hlp, hp⟩ := RoleOps.natOpStoredOk_inv (h n hn (hnew n hn hs))
  exact RoleOps.natOpStoredOk_intro (hfind hf) hlp (natOpTyPinned_findExt hfind hp)

private theorem stdAxiomOk_findExt
    (hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env'.find? k = some c)
    {cvA : Ix.Kernel.ConstantVal .anon}
    (h : Ix.Kernel.stdAxiomOk env cvA = true) : Ix.Kernel.stdAxiomOk env' cvA = true := by
  unfold Ix.Kernel.stdAxiomOk at h ⊢
  by_cases hp : cvA.name = Ix.Kernel.propextName
  · rw [ite_eq_left hp] at h ⊢
    have n1 : env.find? Ix.Kernel.eqName ≠ none := fun hk => by rw [hk] at h; simp at h
    have n2 : env.find? Ix.Kernel.iffName ≠ none := fun hk => by rw [hk] at h; simp at h
    have n3 : env.find? Ix.Kernel.iffIntroName ≠ none := fun hk => by rw [hk] at h; simp at h
    have n4 : env.find? Ix.Kernel.iffRecName ≠ none := fun hk => by rw [hk] at h; simp at h
    rw [key_findExt hfind n1, key_findExt hfind n2, key_findExt hfind n3,
      key_findExt hfind n4]
    exact h
  · rw [ite_eq_right hp] at h ⊢
    by_cases hc : cvA.name = Ix.Kernel.choiceName
    · rw [ite_eq_left hc] at h ⊢
      have n5 : env.find? Ix.Kernel.nonemptyName ≠ none := fun hk => by
        rw [hk] at h; simp at h
      have n6 : env.find? Ix.Kernel.nonemptyIntroName ≠ none := fun hk => by
        rw [hk] at h; simp at h
      have n7 : env.find? Ix.Kernel.nonemptyRecName ≠ none := fun hk => by
        rw [hk] at h; simp at h
      rw [key_findExt hfind n5, key_findExt hfind n6, key_findExt hfind n7]
      exact h
    · rw [ite_eq_right hc] at h ⊢
      exact h

/-- **The stored shapes are kept.** -/
theorem plain_shapes_findExt
    (hext : Ix.Kernel.EnvExt env env')
    {G : Nat → Prop} (hs : Shapes G env) : Shapes G env' where
  bool := fun h => by
    obtain ⟨⟨ci, hf, hl, ht⟩, ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩, ⟨⟨a', ha', hta⟩, ⟨b', hb', htb⟩⟩⟩ :=
      hs.bool h
    exact ⟨⟨ci, hext.find hf, hl, ht⟩, ⟨⟨a, hext.find ha, hla⟩, ⟨b, hext.find hb, hlb⟩⟩,
      ⟨⟨a', hext.find ha', hta⟩, ⟨b', hext.find hb', htb⟩⟩⟩
  char := fun h => testFind_findExt hext.find (hs.char h) rfl
  string := fun h => testFind_findExt hext.find (hs.string h) rfl
  list := fun h => by
    obtain ⟨h1, h2, h3⟩ := hs.list h
    exact ⟨testFind_findExt hext.find h1 rfl, testFind_findExt hext.find h2 rfl,
      testFind_findExt hext.find h3 rfl⟩
  charOfNat := fun h => testFind_findExt hext.find (hs.charOfNat h) rfl
  stringOfList := fun h => testFind_findExt hext.find (hs.stringOfList h) rfl
  iff := fun h cvA hn hm => stdAxiomOk_findExt hext.find (hs.iff h cvA hn hm)
  nonempty := fun h cvA hn hm => stdAxiomOk_findExt hext.find (hs.nonempty h cvA hn hm)
  eqns := fun r h46 h => (hs.eqns r h46 h).weaken hext

end FindExt

/-! ## The plain `UnitFold` over new records of the closure store -/

/-- A record `A` of `R₁` owns its constant addresses. -/
def PlainOwns (R₁ : Ixon.Env) (A x : _root_.Address) : Prop :=
  ∃ c, recordOf R₁ A = some c ∧ ConstAddrOf A c x

/-- A plain closure unit is a record new in `R₁` that owns at least one constant address. -/
def IsPlainClosureUnit (R R₁ : Ixon.Env) (A : _root_.Address) : Prop :=
  New R R₁ A ∧ ∃ x, PlainOwns R₁ A x

/-- What a plain closure unit needs stored: every `NeedOk` reference it uses. -/
def PlainNeeds (E₀ : Ixon.Env) (A x : _root_.Address) : Prop :=
  UsedRef E₀ A x ∧ NeedOk E₀ x

/-- The plain closure fold's invariant. -/
structure PlainClosureFoldInv (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (t : Ix.Kernel.RoleTable) (g : Nat) (R₁ : Ixon.Env) (env₀ : Ix.Kernel.Env .anon)
    (s : Ix.Kernel.Env .anon) : Prop where
  nodup : (s.consts.map (·.name)).Nodup
  clause : FoldClauseOver.{u} L t (· < g) R₁ s
  prov : ∀ ci ∈ (claimedEnv s).consts, (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
    ∃ a, KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) a ci
  ops : ∀ n ∈ RoleOps.opNames, s.find? n = env₀.find? n

/-- The plain closure as a `UnitFold`. -/
def plainClosureFold (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop) (t : Ix.Kernel.RoleTable)
    (g : Nat) (E₀ R₁ : Ixon.Env) (env₀ : Ix.Kernel.Env .anon) (rank : _root_.Address → Nat) :
    UnitFold (Ix.Kernel.Env .anon) _root_.Address _root_.Address where
  Inv := PlainClosureFoldInv.{u} L t g R₁ env₀
  Ext := fun s s' => (∀ ci ∈ s.consts, ci ∈ s'.consts) ∧ Ix.Kernel.EnvExt s s'
  Stored := StoredAt t
  Post := fun A s => ∀ x, PlainOwns R₁ A x →
    ∃ ci ∈ s.consts, ci.name = keyOf t x ∧ ∃ ci₀, Reads t R₁ x ci₀ ∧ StoredAs ci ci₀
  owns := PlainOwns R₁
  needs := PlainNeeds E₀
  rank := rank
  ext_refl := fun s => ⟨fun _ h => h, Ix.Kernel.EnvExt.refl s⟩
  ext_trans := fun h₁ h₂ => ⟨fun ci hci => h₂.1 ci (h₁.1 ci hci), h₁.2.trans h₂.2⟩
  stored_mono := fun x h hx => by
    obtain ⟨ci, hci, hname⟩ := hx
    exact ⟨ci, h.1 ci hci, hname⟩
  post_mono := fun A h hp x hx => by
    obtain ⟨ci, hci, hname, hr⟩ := hp x hx
    exact ⟨ci, h.1 ci hci, hname, hr⟩

section PlainFold

variable {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {ρ : BRun}
  {t : Ix.Kernel.RoleTable} {g : Nat} {R R' : Ixon.Env} {env : Ix.Kernel.Env .anon}

local notation "R₁" => closureStore t g R R'

private theorem rec₁₂ {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R' a = some c :=
  (recordOf_closureStore_down h).1

private theorem rec₂₀ (hadm : Admits ρ t g R R') {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf R' a = some c) : recordOf ρ.E₀ a = some c :=
  recordOf_of_loaded hadm.loaded h

private theorem rec_eq {S : Ixon.Env} {a : _root_.Address} {c c' : Ixon.Constant}
    (h : recordOf S a = some c) (h' : recordOf S a = some c') : c = c' :=
  Option.some.inj (h.symm.trans h')

theorem plain_usedRef₂ (hadm : Admits ρ t g R R') {A x : _root_.Address} {c : Ixon.Constant}
    (hc : recordOf R' A = some c) (h : UsedRef ρ.E₀ A x) : UsedRef R' A x := by
  obtain ⟨c', i, hc', hi, hx⟩ := h
  have e : c' = c := rec_eq hc' (rec₂₀ hadm hc)
  subst e
  exact ⟨c', i, hc, hi, hx⟩

private theorem new₁_not_axiomLike (hadm : Admits ρ t g R R') {a : _root_.Address}
    {c : Ixon.Constant} (hnew : New R R₁ a) (hc : recordOf R₁ a = some c)
    (hax : IsAxiomLike c) : False := by
  obtain ⟨hnew', hnu⟩ := new_of_closureStore hnew
  obtain ⟨r, hr, hstd, ha⟩ := hadm.standing a c hnew' (rec₁₂ hc) hax
  exact hnu ⟨⟨r, hr, ha, Or.inr hstd⟩, hnew'⟩

/-- **A stored constant at an address's key is a pin or keeps the record there.** -/
private theorem plain_stored_keptIn
    {G : Nat → Prop} (htwf : t.wf = true) (hb : BndOver.{u} L t G R env) {a : _root_.Address}
    {ci : ConstantInfo .anon} (hf : env.find? (keyOf t a) = some ci) :
    PinnedBasis ci ∨ KeptIn t (recordOf R) (fun y => R.blobs.get? y) a ci := by
  obtain ⟨hclaimed, hna⟩ := seed_claimed hf
  rcases hb.shape.reading.provenance ci hclaimed with ⟨tbl, htbl⟩ | hpin | ⟨a', hk⟩
  · rw [htbl] at hna
    exact (hna tbl.structName .projTable rfl).elim
  · exact Or.inl hpin
  · have hname : ci.name = keyOf t a := Ix.Kernel.Semantics.Env.find?_name hf
    have haa : a' = a := Core.keyOf_inj htwf ((keptIn_name hk).symm.trans hname)
    rw [haa] at hk
    exact Or.inr hk

/-- **Every new non-block record of `R₁` is owned by a plain unit of rank at most its own.** -/
private theorem plain_unit_owner
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env)
    {x : _root_.Address} {cx : Ixon.Constant} (hnew : New R R₁ x)
    (hcx : recordOf R₁ x = some cx) (hnb : ¬ IsBlock cx) :
    ∃ U, IsPlainClosureUnit R R₁ U ∧ PlainOwns R₁ U x ∧
      (U = x ∨ ρ.rank g U < ρ.rank g x) := by
  rcases kind_cases cx with hs | hp | hb
  · rcases hs with hd | hr | hax | hq
    · exact ⟨x, ⟨hnew, x, cx, hcx, Or.inl ⟨rfl, Or.inl hd⟩⟩,
        ⟨cx, hcx, Or.inl ⟨rfl, Or.inl hd⟩⟩, Or.inl rfl⟩
    · exact ⟨x, ⟨hnew, x, cx, hcx, Or.inl ⟨rfl, Or.inr (Or.inl hr)⟩⟩,
        ⟨cx, hcx, Or.inl ⟨rfl, Or.inr (Or.inl hr)⟩⟩, Or.inl rfl⟩
    · exact (new₁_not_axiomLike hC.admits hnew hcx (Or.inl hax)).elim
    · exact (new₁_not_axiomLike hC.admits hnew hcx (Or.inr hq)).elim
  · obtain ⟨hnew', -⟩ := new_of_closureStore hnew
    have hcx' := rec₁₂ hcx
    obtain ⟨cb, hcb, hconst⟩ := hC.admits.projMember x cx hnew' hcx' hp
    have hblock : IsBlock cb := by
      rcases hconst with ⟨he, hs⟩ | ⟨ms, -, -, hms, -, -⟩
      · rw [← he, hcx'] at hcb
        rw [← Option.some.inj hcb] at hs
        exact (standalone_not_proj hs hp).elim
      · exact ⟨ms, hms⟩
    rcases hC.admits.rankOwner x cx hnew' hcx' hp with ⟨hnewO, hrk⟩ | hold
    · have hnuO : ¬ NewUnit t g R R' (Ix.Cert.ownerOf x cx) := fun hu =>
        (newUnit_not_proj_block hC.facts.roleUnitForm hu hcb).2 hblock
      have hcb₁ : recordOf R₁ (Ix.Cert.ownerOf x cx) = some cb := by
        rw [recordOf_closureStore hnuO]
        exact hcb
      have hnewO₁ : New R R₁ (Ix.Cert.ownerOf x cx) := new_closureStore_of hnewO hnuO
      exact ⟨Ix.Cert.ownerOf x cx, ⟨hnewO₁, x, cb, hcb₁, hconst⟩, ⟨cb, hcb₁, hconst⟩, Or.inr hrk⟩
    · exfalso
      obtain ⟨cb₀, hcb₀⟩ := Option.isSome_iff_exists.mp hold
      have e : cb₀ = cb := rec_eq (recordOf_of_loaded hC.admits.mono hcb₀) hcb
      subst e
      rcases constAddr_record hC.bnd.shape.usedClosed hcb₀ hconst with ⟨he, -⟩ | ⟨-, P, hP, -, -⟩
      · have hR := hnew'.2
        rw [he, hcb₀] at hR
        cases hR
      · have hR := hnew'.2
        rw [hP] at hR
        cases hR
  · exact (hnb hb).elim

/-- **Ownership of distinct plain units is disjoint.** -/
private theorem plain_units_apart
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env)
    {A B x : _root_.Address} (hA : PlainOwns R₁ A x) (hB : PlainOwns R₁ B x) : A = B := by
  obtain ⟨cA, hcA, hxA⟩ := hA
  obtain ⟨cB, hcB, hxB⟩ := hB
  exact constAddr_same hC.closed hcA hcB hxA hxB

/-- **No address owned by a plain unit is stored in `env`.** -/
private theorem plain_owned_not_stored
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env) (htwf : t.wf = true)
    {A x : _root_.Address} (hA : IsPlainClosureUnit R R₁ A) (hown : PlainOwns R₁ A x) :
    ¬ StoredAt t env x := by
  intro hst
  obtain ⟨cA, hcA, hxA⟩ := hown
  obtain ⟨hnA, -⟩ := new_of_closureStore hA.1
  have hcA' := rec₁₂ hcA
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (find_isSome_of_storedAt hst)
  rcases plain_stored_keptIn htwf hC.bnd hci with hpin | hkept
  · exact hC.facts.noPinned A cA x ci hnA hcA' hxA hpin
      (Ix.Kernel.Semantics.Env.find?_name hci)
  · obtain ⟨-, ci₀, ⟨cx, hcxR, -⟩, -⟩ := hkept
    rcases constAddr_record hC.closed hcA hxA with ⟨he, -⟩ | ⟨-, P, hP, -, hPo⟩
    · have hR := hnA.2
      rw [← he, hcxR] at hR
      cases hR
    · have hPR : recordOf R₁ x = some cx := recordOf_closureStore_of_R hC.admits hcxR
      have e : cx = P := rec_eq hPR hP
      subst e
      have hownR := (hC.bnd.shape.usedClosed.1 x cx hcxR).1
      rw [hPo, hnA.2] at hownR
      simp at hownR

/-- **The order condition of the plain fold** (`UnitFold.NeedsEarlier`). -/
private theorem plain_needsEarlier
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env)
    {us : List _root_.Address} (hus : ∀ A, A ∈ us ↔ IsPlainClosureUnit R R₁ A) :
    (plainClosureFold.{u} L t g ρ.E₀ R₁ env (ρ.rank g)).NeedsEarlier env us := by
  intro A hAu x ⟨hused, hok⟩
  have hA := (hus A).mp hAu
  obtain ⟨hnA, -⟩ := new_of_closureStore hA.1
  obtain ⟨cA, hcA⟩ := Option.isSome_iff_exists.mp hA.1.1
  have hused' := plain_usedRef₂ hC.admits (rec₁₂ hcA) hused
  rcases hC.admits.rankUsed A x hnA hused' with ⟨hnx, hrk⟩ | hold
  · have hnux : ¬ NewUnit t g R R' x := fun hu => hC.admits.unitsLast A x hnA hused' hu.1
    obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnx.1
    have hcx₁ : recordOf R₁ x = some cx := by
      rw [recordOf_closureStore hnux]
      exact hcx
    obtain ⟨cx₀, hcx₀, hnb, -⟩ := hok
    have e : cx₀ = cx := rec_eq hcx₀ (rec₂₀ hC.admits hcx)
    subst e
    obtain ⟨U, hU, hown, hrkU⟩ := plain_unit_owner hC (new_closureStore_of hnx hnux) hcx₁ hnb
    refine Or.inr (Or.inr ⟨U, (hus U).mpr hU, hown, ?_⟩)
    rcases hrkU with rfl | hlt
    · exact hrk
    · exact Nat.lt_trans hlt hrk
  · obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hold
    obtain ⟨cx₀, hcx₀, hnb, -⟩ := hok
    have e : cx₀ = cx := rec_eq hcx₀ (rec₂₀ hC.admits (recordOf_of_loaded hC.admits.mono hcx))
    subst e
    have hsome := hC.stored x cx₀ hcx (fun ms hms => hnb ⟨ms, hms⟩)
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hsome
    exact Or.inl (storedAt_of_find hci)

/-- **The step of every plain closure unit** (`UnitFold.Steps`). -/
private theorem plain_steps
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env) (htwf : t.wf = true)
    (hunit : PlainClosureUnitSteps.{u} L ρ t g)
    {us : List _root_.Address} (hus : ∀ A, A ∈ us ↔ IsPlainClosureUnit R R₁ A) :
    (plainClosureFold.{u} L t g ρ.E₀ R₁ env (ρ.rank g)).Steps env us := by
  intro s A hAu hI hext hneeds hfresh
  have hA := (hus A).mp hAu
  obtain ⟨x₀, cA, hcA, hx₀⟩ := hA.2
  have hkA : UnitKind cA := by
    rcases kind_cases cA with hs | hp | hb
    · rcases hs with hd | hr | hax | hq
      · exact Or.inl hd
      · exact Or.inr (Or.inl hr)
      · exact (new₁_not_axiomLike hC.admits hA.1 hcA (Or.inl hax)).elim
      · exact (new₁_not_axiomLike hC.admits hA.1 hcA (Or.inr hq)).elim
    · exfalso
      rcases constAddr_record hC.closed hcA hx₀ with ⟨-, hs⟩ | ⟨hb, -⟩
      · exact standalone_not_proj hs hp
      · exact proj_not_block hp hb
    · exact Or.inr (Or.inr hb)
  have hfrT : ∀ x, ConstAddrOf A cA x → ¬ StoredAt t s x :=
    fun x hx => hfresh x ⟨cA, hcA, hx⟩
  obtain ⟨Reg, hReg⟩ := hI.clause
  have hstep := hunit R R' R₁ env s A cA hC hext.1 hI.nodup hI.prov hA.1 hcA hkA ⟨x₀, hx₀⟩ hfrT
  have hrefs : ∀ x, UsedRef ρ.E₀ A x →
      (s.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A cA x ∨ ¬ NeedOk ρ.E₀ x := by
    intro x hused
    by_cases hok : NeedOk ρ.E₀ x
    · rcases hneeds x ⟨hused, hok⟩ with hst | hown
      · exact Or.inl (find_isSome_of_storedAt hst)
      · obtain ⟨c', hc', hx'⟩ := hown
        rw [rec_eq hcA hc']
        exact Or.inr (Or.inl hx')
    · exact Or.inr (Or.inr hok)
  have hfrFind : ∀ x, ConstAddrOf A cA x → s.find? (keyOf t x) = none := by
    intro x hx
    cases hf : s.find? (keyOf t x) with
    | none => rfl
    | some ci => exact (hfrT x hx (storedAt_of_find hf)).elim
  obtain ⟨new, Reg', hnd, hfrNew, hcl, hops, hreads, hnames, hextE⟩ :=
    hstep Reg hI.nodup hReg hrefs hfrFind
  have hgrow : Ix.Kernel.Grows (fun _ => True) s ⟨new ++ s.consts⟩ :=
    ⟨new, rfl, fun ci hci => ⟨trivial, hfrNew ci hci⟩, hnd⟩
  have hnd' := hgrow.nodup hI.nodup
  have hextS : ∀ ci ∈ s.consts, ci ∈ (⟨new ++ s.consts⟩ : Ix.Kernel.Env .anon).consts :=
    fun ci h => List.mem_append_right _ h
  have hreads₁ : ∀ x, PlainOwns R₁ A x →
      ∃ ci ∈ new, ci.name = keyOf t x ∧ ∃ ci₀, Reads t R₁ x ci₀ ∧ StoredAs ci ci₀ := by
    intro x ⟨c', hc', hx⟩
    rw [← rec_eq hcA hc'] at hx
    obtain ⟨ci, hci, ci₀, hname, hr, hst⟩ := hreads x hx
    obtain ⟨hnA, -⟩ := new_of_closureStore hA.1
    have hnx : ¬ NewUnit t g R R' x := by
      rcases constAddr_record hC.closed hcA hx with ⟨rfl, -⟩ | ⟨-, P, hP, -, -⟩
      · exact (recordOf_closureStore_down hcA).2
      · exact (recordOf_closureStore_down hP).2
    have hr' := hC.reads.reads A cA x ci₀ hnA (rec₁₂ hcA) hx hr
    exact ⟨ci, hci, hname, ci₀, reads_closureStore hC.facts.roleUnitForm hnx hr', hst⟩
  have hkept : ∀ x, PlainOwns R₁ A x → ∀ ci ∈ new, ci.name = keyOf t x →
      KeptIn t (recordOf R₁) (fun y => (R₁).blobs.get? y) x ci := by
    intro x hx ci hci hname
    obtain ⟨ci', hci', hname', ci₀, hr, hst⟩ := hreads₁ x hx
    have hcc : ci' = ci := eq_of_name_eq hnd hci' hci (hname'.trans hname.symm)
    subst hcc
    refine ⟨fun c' ax hc' hax => ?_, ci₀, hr, hst⟩
    obtain ⟨cA', hcA', hxA⟩ := hx
    rcases constAddr_record hC.closed hcA' hxA with ⟨rfl, hs⟩ | ⟨-, P, hP, hPp, -⟩
    · have e : c' = cA' := rec_eq hc' hcA'
      subst e
      exact (new₁_not_axiomLike hC.admits hA.1 hcA' (Or.inl ⟨ax, hax⟩)).elim
    · have e : c' = P := rec_eq hc' hP
      subst e
      exact (standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hax⟩))) hPp).elim
  have hprov : ∀ ci ∈ (claimedEnv ⟨new ++ s.consts⟩).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R₁) (fun y => (R₁).blobs.get? y) a ci := by
    intro ci hci
    obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
    rcases List.mem_append.mp hmem with hnew | hold
    · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
      · exact Or.inr (Or.inr ⟨x, hkept x ⟨cA, hcA, hx⟩ ci hnew hname⟩)
      · exact Or.inl (projInfo_of_aux haux (by simpa using hkeep))
    · exact hI.prov ci (List.mem_filter.mpr ⟨hold, hkeep⟩)
  have hops' : ∀ n ∈ RoleOps.opNames,
      (⟨new ++ s.consts⟩ : Ix.Kernel.Env .anon).find? n = env.find? n := by
    intro n hn
    rw [← hI.ops n hn]
    have hnm : n ∉ new.map (·.name) := by
      intro hm
      obtain ⟨ci, hci, hname⟩ := List.mem_map.mp hm
      exact hops ci hci (hname ▸ hn)
    exact Ix.Kernel.Semantics.find?_append_of_not_mem hnm
  refine ⟨⟨new ++ s.consts⟩, ⟨hnd', ⟨Reg', hcl⟩, hprov, hops'⟩, ⟨hextS, hextE⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ci, hci, hname, -⟩ := hreads₁ x hx
    exact ⟨ci, List.mem_append_left _ hci, hname⟩
  · obtain ⟨ci, hci, hname, hr⟩ := hreads₁ x hx
    exact ⟨ci, List.mem_append_left _ hci, hname, hr⟩
  · obtain ⟨ci, hci, hname⟩ := hx
    rcases List.mem_append.mp hci with hnew | hold
    · rcases hnames ci hnew with ⟨x', hx', hname'⟩ | ⟨k, s', haux⟩
      · have hxx : x = x' := Core.keyOf_inj htwf (hname.symm.trans hname')
        rw [hxx]
        exact Or.inr ⟨cA, hcA, hx'⟩
      · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s')
    · exact Or.inl ⟨ci, hold, hname⟩

/-- **The plain closure fold's result.** -/
theorem plainClosureFold_run
    (hC : PlainClosureCtx.{u} L ρ t g R R' R₁ env)
    (htwf : t.wf = true) (hunit : PlainClosureUnitSteps.{u} L ρ t g) :
    ∃ env₁ : Ix.Kernel.Env .anon, PlainClosureFoldInv.{u} L t g R₁ env env₁ ∧
      (∀ ci ∈ env.consts, ci ∈ env₁.consts) ∧
      Ix.Kernel.EnvExt env env₁ ∧
      (∀ A, IsPlainClosureUnit R R₁ A → ∀ x, PlainOwns R₁ A x →
        ∃ ci ∈ env₁.consts, ci.name = keyOf t x ∧ ∃ ci₀, Reads t R₁ x ci₀ ∧ StoredAs ci ci₀) ∧
      ∀ x, StoredAt t env₁ x → StoredAt t env x ∨
        ∃ A, IsPlainClosureUnit R R₁ A ∧ PlainOwns R₁ A x := by
  obtain ⟨us, hus⟩ := exists_list_of_records R₁ (IsPlainClosureUnit R R₁)
    (fun A hA => Option.isSome_iff_exists.mp hA.1.1)
  have hstart : PlainClosureFoldInv.{u} L t g R₁ env env := by
    obtain ⟨Reg, hR⟩ := hC.bnd.clause
    refine ⟨hC.bnd.shape.reading.nodup,
      ⟨Reg, fun E hE lim hc hl => hR E (recordsFor_R_of_closureStore hC.admits hE) lim hc hl⟩,
      fun ci hci => ?_, fun _ _ => rfl⟩
    rcases hC.bnd.shape.reading.provenance ci hci with h | h | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, keptIn_closureStore hC.admits h⟩)
  obtain ⟨s, hinv, hext, hdone, hframe⟩ :=
    (plainClosureFold.{u} L t g ρ.E₀ R₁ env (ρ.rank g)).run
      hstart
      (fun a _ b _ x hx hx' => plain_units_apart hC hx hx')
      (fun a ha x hx => plain_owned_not_stored hC htwf ((hus a).mp ha) hx)
      (plain_needsEarlier hC hus)
      (plain_steps hC htwf hunit hus)
  refine ⟨s, hinv, hext.1, hext.2, fun A hA x hx => (hdone A ((hus A).mpr hA)).2 x hx, fun x hx => ?_⟩
  rcases hframe x hx with h | ⟨A, hAu, hown⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, (hus A).mp hAu, hown⟩

set_option maxRecDepth 100000 in
private theorem prelude_not_unit :
    ∀ r ∈ preludeRoles, ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms) := by
  decide

/-- **The plain closure of group `g`** (`ClosureStepOverW`), from `PlainClosureUnitSteps` and
unit-level level/parameter coherence for newly checked units. -/
theorem closureStepOverW_of_plain
    (ht : t.check = .ok ()) (hg6 : 6 ≤ g) (hg : g < 77)
    (hnewLP : ∀ (E_b : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant),
      recordOf ρ.E₀ A = some c → InLogic c → ρ.checked A (valLimit g) →
      FamilyRecon.UnitLevelsAndParamsOk t E_b A c)
    (hunit : PlainClosureUnitSteps.{u} L ρ t g) :
    ClosureStepOverW.{u} L ρ t g := by
  intro R R' env hb hW hRS hLP hadm hrd hRF
  have htwf : t.wf = true := wf_of_check ht
  have hspec := closureStore_spec (t := t) (g := g) hadm
  have hclosed₁ : UsedClosed (closureStore t g R R') :=
    closureStore_usedClosed hadm hb.shape.usedClosed hRF.roleUnitForm
  have hLP₁ : StoreLevelsParams t (closureStore t g R R') := by
    refine hLP.extend hb.shape.usedClosed hclosed₁
      (fun y c hy => recordOf_of_loaded hspec.le₁.1 hy) (fun E_b a c hc₁ hRa hdm => ?_)
    have hc' : recordOf R' a = some c := recordOf_of_loaded hspec.le₂.1 hc₁
    have hnew : New R R' a := ⟨by rw [hc']; rfl, hRa⟩
    have hc₀ : recordOf ρ.E₀ a = some c := recordOf_of_loaded hadm.loaded hc'
    have hlog : InLogic c := hadm.logic a c hnew hc'
    have huk : UnitKind c := by
      rcases hdm with ⟨d, hd⟩ | ⟨ms, hms⟩
      · exact Or.inl ⟨d, hd⟩
      · exact Or.inr (Or.inr ⟨ms, hms⟩)
    exact hnewLP E_b a c hc₀ hlog (hRF.checked a c hnew hc' huk)
  have hC : PlainClosureCtx.{u} L ρ t g R R' (closureStore t g R R') env :=
    { bnd := hb, walked := hW, stored := hRS, admits := hadm, reads := hrd, facts := hRF,
      store := hspec,
      closed := hclosed₁,
      levelsParams := hLP₁,
      noUnit := fun a hu hn => closureStore_none ⟨hu, hn⟩ }
  obtain ⟨env₁, hI, hext, hextE, hdone, hframe⟩ := plainClosureFold_run hC htwf hunit
  have hfind : ∀ {k : Ix.Kernel.Key .anon} {c : ConstantInfo .anon},
      env.find? k = some c → env₁.find? k = some c :=
    fun h => find_of_ext hext hI.nodup h
  have hsomeFind : ∀ k, (env.find? k).isSome = true → (env₁.find? k).isSome = true := by
    intro k hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨c, hfind hc⟩
  have newStored : ∀ x cx, New R (closureStore t g R R') x →
      recordOf (closureStore t g R R') x = some cx → ¬ IsBlock cx →
      ∃ ci, env₁.find? (keyOf t x) = some ci ∧ ∃ ci₀,
        Reads t (closureStore t g R R') x ci₀ ∧ StoredAs ci ci₀ := by
    intro x cx hn hcx hnb
    obtain ⟨U, hU, hown, -⟩ := plain_unit_owner hC hn hcx hnb
    obtain ⟨ci, hci, hname, ci₀, hr, hst⟩ := hdone U hU x hown
    refine ⟨ci, ?_, ci₀, hr, hst⟩
    rw [← hname]
    exact find_of_mem_nodup hI.nodup hci
  refine ⟨closureStore t g R R', env₁, hspec.le₁, hspec.le₂, hspec.blobs, hspec.units, hext,
    ?bnd, ?kept, ?walked, ?stored, hLP₁⟩
  case bnd =>
    refine ⟨?shape, hI.clause, ?facts⟩
    case shape =>
      exact {
        needsClosed := hb.shape.needsClosed
        bound := hb.shape.bound
        prelude := hb.shape.prelude
        literals := hb.shape.literals
        hashed := closureStore_hashed hadm
        usedClosed := hC.closed
        committed := closureStore_committed hadm
        zeroFree := closureStore_zeroFree hadm
        kept := fun k r a hk hr hkr ha => by
          obtain ⟨ci, hci, hp⟩ := hb.shape.kept k r a hk hr hkr ha
          exact ⟨ci, hfind hci, hp.imp id (keptIn_closureStore hadm)⟩
        reading := ⟨hI.nodup, hI.prov, fun x hx => by
          obtain ⟨ci₀, hr⟩ := hx
          have hr' := hr
          obtain ⟨cx, hcx, hrr⟩ := hr'
          cases hRx : recordOf R x with
          | some c₀ =>
            have hrR := hRF.readsDown _ x ci₀ hspec (Option.isSome_iff_exists.mpr ⟨c₀, hRx⟩) hr
            obtain ⟨ci, hci, hp⟩ := hb.shape.reading.stored x ⟨ci₀, hrR⟩
            refine ⟨ci, hfind hci, hp.imp id ?_⟩
            rintro ⟨ci₁, hr₁, hst⟩
            exact ⟨ci₁, reads_closureStore_of_R hadm hr₁, hst⟩
          | none =>
            have hnb : ¬ IsBlock cx := by
              rintro ⟨ms, hms⟩
              rw [hms] at hrr
              exact hrr
            obtain ⟨ci, hci, ci₁, hr₁, hst⟩ :=
              newStored x cx ⟨Option.isSome_iff_exists.mpr ⟨cx, hcx⟩, hRx⟩ hcx hnb
            exact ⟨ci, hci, Or.inr ⟨ci₁, hr₁, hst⟩⟩⟩
        pins := fun kind ci hci => hext ci (hb.shape.pins kind ci hci)
        preludeKept := fun k r a hk hr hp ha => by
          obtain ⟨ci, hci, hq⟩ := hb.shape.preludeKept k r a hk hr hp ha
          exact ⟨ci, hfind hci, hq.imp id (keptIn_closureStore hadm)⟩
        model := by
          obtain ⟨E, hE⟩ := OpInstall.recordsFor_exists (closureStore_committed hadm)
          obtain ⟨Reg, hR⟩ := hI.clause
          exact claimedEnv_models_of_prefixInv
            (hR E hE (some (valLimit g)) (carried_valLimit g) (limWithin_below t g)).prefixInv
            hI.nodup hI.prov }
    case facts =>
      refine ⟨fun E hE a B c cb ms hfa hrec hown hne hrecB hmuts => ?_,
        plain_opsPinned_findExt hfind hb.facts.opsPinned (fun n hn hs => by
          rw [hI.ops n hn] at hs
          exact hs),
        fun r hr hs => hb.facts.opsAdmitted r hr (by
          have hn : (Ix.Kernel.Key.role r : Core.KKey) ∈ RoleOps.opNames := by
            rw [RoleOps.opNames_eq_map]
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          rw [hI.ops _ hn] at hs
          exact hs),
        plain_shapes_findExt hextE hb.facts.shapes⟩
      by_cases hsa : StoredAt t env a
      · have hbs := hb.facts.whole E (recordsFor_R_of_closureStore hadm hE) a B c cb ms
          (find_isSome_of_storedAt hsa) hrec hown hne hrecB hmuts
        intro i m hm
        obtain ⟨h1, h2⟩ := hbs i m hm
        exact ⟨hsomeFind _ h1, fun ind j hind hj => hsomeFind _ (h2 ind j hind hj)⟩
      · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfa
        rcases hframe a (storedAt_of_find hci) with h | ⟨U, hU, cU, hcU, haU⟩
        · exact absurd h hsa
        rcases constAddr_record hC.closed hcU haU with ⟨he, hs⟩ | ⟨_, P, hP, -, hPo⟩
        · exfalso
          rw [← he] at hcU
          have hca : Ix.Cert.recordAt E a = some cU := hE.2.1 a cU hcU
          rw [hca] at hrec
          have hcc : cU = c := Option.some.inj hrec
          rw [← hcc] at hown
          have hown' : Ix.Cert.ownerOf a cU = a := by
            rcases hs with ⟨d, hd⟩ | ⟨r', hd⟩ | ⟨ax, hd⟩ | ⟨q, hd⟩ <;>
              simp [Ix.Cert.ownerOf, hd]
          exact hne (hown.symm.trans hown')
        · have hPa : Ix.Cert.recordAt E a = some P := hE.2.1 a P hP
          rw [hPa] at hrec
          have hcc : P = c := Option.some.inj hrec
          rw [← hcc, hPo] at hown
          rw [← hown] at hrecB ⊢
          have hUE : Ix.Cert.recordAt E U = some cU := hE.2.1 U cU hcU
          rw [hUE] at hrecB
          have hcc' : cU = cb := Option.some.inj hrecB
          rw [← hcc'] at hmuts
          have hall : ∀ y, ConstAddrOf U cU y → StoredAt t env₁ y := by
            intro y hy
            obtain ⟨ci', hci', hname', -⟩ := hdone U hU y ⟨cU, hcU, hy⟩
            exact ⟨ci', hci', hname'⟩
          intro i m hm
          exact ⟨find_isSome_of_storedAt (hall _ (Or.inr ⟨ms, i, m, hmuts, hm, Or.inl rfl⟩)),
            fun ind j hind hj => find_isSome_of_storedAt
              (hall _ (Or.inr ⟨ms, i, m, hmuts, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩))⟩
  case kept =>
    have keptAt : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ preludeRoles) →
        ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
        ∃ ci, env₁.find? (Ix.Kernel.Key.role r) = some ci ∧
          (PinnedBasis ci ∨ KeptIn t (recordOf (closureStore t g R R'))
            (fun y => (closureStore t g R R').blobs.get? y) a ci) := by
      intro r hr hk hnu a ha
      have hkey : keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
      obtain ⟨c, hc, hnb, hlog, hlogB, hchk⟩ := hRF.keptRoles r hr hk hnu a ha
      have hnua : ¬ NewUnit t g R R' a := by
        rintro ⟨⟨r', hr', ha', hu⟩, -⟩
        have hs := roleGroup_unit hr' hu
        rw [hs, List.mem_singleton] at hr
        rw [hr] at hnu
        exact hnu hu
      have hc₁ : recordOf (closureStore t g R R') a = some c := by
        rw [recordOf_closureStore hnua]
        exact hc
      rw [← hkey]
      cases hRa : recordOf R a with
      | some c₀ =>
        have e : c₀ = c := rec_eq (recordOf_of_loaded hadm.mono hRa) hc
        rw [e] at hRa
        obtain ⟨n, hn⟩ := hchk (Option.isSome_iff_exists.mpr ⟨c, hRa⟩)
        have hsome := hW.1 a c n hRa hnb hlog
          (fun cb hcb => hlogB cb (recordOf_of_loaded hadm.mono hcb)) hn
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨ci, hfind hci, (plain_stored_keptIn htwf hb hci).imp id (keptIn_closureStore hadm)⟩
      | none =>
        have hnb' : ¬ IsBlock c := fun ⟨ms, hms⟩ => hnb ms hms
        have hnew : New R (closureStore t g R R') a :=
          ⟨Option.isSome_iff_exists.mpr ⟨c, hc₁⟩, hRa⟩
        obtain ⟨ci, hci, ci₀, hr₀, hst⟩ := newStored a c hnew hc₁ hnb'
        refine ⟨ci, hci, Or.inr ⟨fun c' ax hc' hi => ?_, ci₀, hr₀, hst⟩⟩
        exact (new₁_not_axiomLike hadm hnew hc' (Or.inl ⟨ax, hi⟩)).elim
    exact ⟨fun r hr hk hnu a ha => keptAt r hr (Or.inl hk) hnu a ha,
      fun r hr hp a ha => keptAt r hr (Or.inr hp) (prelude_not_unit r hp) a ha⟩
  case walked =>
    refine ⟨fun x c n hc hnb hlog hlogB hchk => ?_, fun r x hw hgr ha =>
      hsomeFind _ (hW.2 r x hw hgr ha)⟩
    cases hRx : recordOf R x with
    | some c₀ =>
      have e : c₀ = c := rec_eq (recordOf_closureStore_of_R hadm hRx) hc
      rw [e] at hRx
      exact hsomeFind _ (hW.1 x c n hRx hnb hlog
        (fun cb hcb => hlogB cb (recordOf_closureStore_of_R hadm hcb)) hchk)
    | none =>
      obtain ⟨ci, hci, -⟩ := newStored x c ⟨Option.isSome_iff_exists.mpr ⟨c, hc⟩, hRx⟩ hc
        (fun ⟨ms, hms⟩ => hnb ms hms)
      exact Option.isSome_iff_exists.mpr ⟨ci, hci⟩
  case stored =>
    intro x c hc hnb
    cases hRx : recordOf R x with
    | some c₀ =>
      have e : c₀ = c := rec_eq (recordOf_closureStore_of_R hadm hRx) hc
      rw [e] at hRx
      exact hsomeFind _ (hRS x c hRx hnb)
    | none =>
      obtain ⟨ci, hci, -⟩ := newStored x c ⟨Option.isSome_iff_exists.mpr ⟨c, hc⟩, hRx⟩ hc
        (fun ⟨ms, hms⟩ => hnb ms hms)
      exact Option.isSome_iff_exists.mpr ⟨ci, hci⟩

end PlainFold

end IxVM.Refinement.Binding
