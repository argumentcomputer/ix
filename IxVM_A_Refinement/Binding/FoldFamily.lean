import IxVM_A_Refinement.Binding.WalkedStored
import IxVM_A_Refinement.Binding.ClauseFold
import IxVM_A_Refinement.Binding.BitVecEqns
import IxVM_A_Refinement.Binding.StoreLevelsDef
import IxVM_A_Refinement.Assembly.PointTable

/-! # The binding fold with walked/stored record coverage

The binding fold over the fold's clause (`IxVM_A_Refinement.Binding.ClauseFold`) carries `BndOver`
from group to group. This module extends it with the two coverage predicates that the operations'
validation reads (`WalkedStored`, `RecordsStored`) without carrying any legacy family-selection
or model-advice map:

* `BndOverW L ρ t G R env`: `BndOver ∧ WalkedStored ρ ∧ RecordsStored`.
* `ClosureStepOverW L ρ t g`: the closure of group `g`, taking `BndOverW` before group `g`
  to the closure store `R₁` and environment `env₁` with `BndOver`, `GroupKept`, `WalkedStored`,
  and `RecordsStored`.
* `RoleUnitStepOverW P L ρ t g`: the step of a group whose one role is an operation or standard
  axiom, preserving `WalkedStored`.
* `GroupStepOverW L ρ t g`, `groupStepOverW_of_parts`, `fold_groups_overW`, `overW_of_bndOverW`,
  `BasisOverW`, and `binding_skeleton_overW`: **the binding half producing
  `BindingSpecOn (OverW L) calls d`**.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-! ## The invariant and the steps' interfaces -/

/-- **The non-block records of a store are stored**: every record of `R` that is no block is
stored at its key in `env`. -/
def RecordsStored (t : Ix.Kernel.RoleTable) (R : Ixon.Env) (env : Ix.Kernel.Env .anon) : Prop :=
  ∀ (x : _root_.Address) (c : Ixon.Constant), recordOf R x = some c →
    (∀ ms, c.info ≠ .muts ms) → (env.find? (keyOf t x)).isSome = true

/-- **The binding fold's invariant with walked, stored, and level/parameter coverage**
(module docstring). -/
structure BndOverW (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop) (ρ : BRun)
    (t : Ix.Kernel.RoleTable) (G : Nat → Prop) (R : Ixon.Env) (env : Ix.Kernel.Env .anon) :
    Prop where
  bnd : BndOver.{u} L t G R env
  walked : WalkedStored ρ t G R env
  stored : RecordsStored t R env
  levelsParams : StoreLevelsParams t R

/-- **The binding witness clause carrying `OverW L` and `StoreLevelsParams t R`**. -/
abbrev OverWLP (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (t : Ix.Kernel.RoleTable) (G : Nat → Prop) (R : Ixon.Env) (env : Ix.Kernel.Env .anon) : Prop :=
  OverW.{u} L t G R env ∧ StoreLevelsParams t R

/-- **The closure's store** `R₁` of group `g`: between `R` and `R'`, with every blob of `R'`,
lacking only records of the group's role units. -/
structure ClosureStore (t : Ix.Kernel.RoleTable) (g : Nat) (R R' R₁ : Ixon.Env) : Prop where
  le₁ : StoreLe R R₁
  le₂ : StoreLe R₁ R'
  blobs : ∀ x b, R'.blobs.get? x = some b → R₁.blobs.get? x = some b
  units : ∀ a, (R'.consts.get? a).isSome = true → R₁.consts.get? a = none → RoleUnitAt t g a

/-- **What the plain closure fold reads of the run's walk and stores at group `g`** (with zero
advice payload and zero family map). -/
structure PlainClosureFacts (ρ : BRun) (t : Ix.Kernel.RoleTable) (g : Nat)
    (R R' : Ixon.Env) : Prop where
  /-- No constant address of a new record is at the key of a pinned basis constant. -/
  noPinned : ∀ A c x ci, New R R' A → recordOf R' A = some c → ConstAddrOf A c x →
    PinnedBasis ci → ci.name ≠ keyOf t x
  /-- A new record of a role unit of group `g` is a definition or an axiom. -/
  roleUnitForm : ∀ a c, RoleUnitAt t g a → New R R' a → recordOf R' a = some c →
    (∃ d, c.info = .defn d) ∨ ∃ ax, c.info = .axio ax
  /-- Every kept or prelude role of group `g` that is no role unit has a non-block in-logic
  record in `R'`, checked if already in `R`. -/
  keptRoles : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ preludeRoles) →
    ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
    ∃ c, recordOf R' a = some c ∧ (∀ ms, c.info ≠ .muts ms) ∧ InLogic c ∧
      (∀ cb, recordOf R' (Ix.Cert.ownerOf a c) = some cb → InLogic cb) ∧
      ((recordOf R a).isSome = true → ∃ n, ρ.checked a n)
  /-- A reading over a closure store of an address held in `R` is a reading over `R`. -/
  readsDown : ∀ R₁ x ci₀, ClosureStore t g R R' R₁ → (recordOf R x).isSome = true →
    Reads t R₁ x ci₀ → Reads t R x ci₀
  /-- Every new unit of group `g` was checked at the group's validation limit. -/
  checked : ∀ A c, New R R' A → recordOf R' A = some c → UnitKind c → ρ.checked A (valLimit g)
  /-- No reference a new non-role-unit unit uses is an inert axiom's. -/
  notInert : ∀ A c x, New R R' A → recordOf R' A = some c → UnitKind c →
    ¬ RoleUnitAt t g A → UsedRef ρ.E₀ A x → ¬ InertAt t x
  /-- Every reference a new non-role-unit unit uses is `NeedOk`. -/
  needOk : ∀ A c x, New R R' A → recordOf R' A = some c → UnitKind c →
    ¬ RoleUnitAt t g A → UsedRef ρ.E₀ A x → NeedOk ρ.E₀ x
  /-- The member of a new single-inductive block is none of the four literal-support anchors. -/
  literals : ∀ A c ind, New R R' A → recordOf R' A = some c → c.info = .muts #[.indc ind] →
    keyOf t (IxVM.V05.memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.stringOfListName ∧
    keyOf t (IxVM.V05.memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.listNilName ∧
    keyOf t (IxVM.V05.memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.listConsName ∧
    keyOf t (IxVM.V05.memberAddr A 0 (.indc ind)) ≠ Ix.Kernel.charOfNatName

/-- **Plain closure facts across every group from 6 to 76.** -/
def PlainClosureFactsChain (Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop) : Prop :=
  ∀ t ρ Rs, Run t ρ Rs → ∀ g, 6 ≤ g → g < 77 → PlainClosureFacts ρ t g (Rs g) (Rs (g + 1))

/-- **The closure of group `g` with walked and stored record coverage**: steps every new unit
of group `g` (other than the group's role unit, if any) from `R` to the closure store `R₁` and
environment `env₁`, keeping `BndOver`, `GroupKept`, `WalkedStored`, and `RecordsStored`. -/
def ClosureStepOverW (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop) (ρ : BRun)
    (t : Ix.Kernel.RoleTable) (g : Nat) : Prop :=
  ∀ (R R' : Ixon.Env) (env : Ix.Kernel.Env .anon),
    BndOver.{u} L t (· < g) R env → WalkedStored ρ t (· < g) R env → RecordsStored t R env →
    StoreLevelsParams t R →
    Admits ρ t g R R' → AdmitsReads ρ t R R' → PlainClosureFacts ρ t g R R' →
    ∃ (R₁ : Ixon.Env) (env₁ : Ix.Kernel.Env .anon),
      StoreLe R R₁ ∧ StoreLe R₁ R' ∧
      (∀ a b, R'.blobs.get? a = some b → R₁.blobs.get? a = some b) ∧
      (∀ a, (R'.consts.get? a).isSome = true → R₁.consts.get? a = none →
        ∃ r ∈ roleGroup g, t.addressOf? r = some a ∧
          (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms)) ∧
      (∀ ci ∈ env.consts, ci ∈ env₁.consts) ∧
      BndOver.{u} L t (· < g) R₁ env₁ ∧ GroupKept t g R₁ env₁ ∧
      WalkedStored ρ t (· < g) R₁ env₁ ∧ RecordsStored t R₁ env₁ ∧
      StoreLevelsParams t R₁

/-- **The step of a group whose one role is a role unit** (module docstring); `P` is membership
in the operations or in the standard axioms. -/
def RoleUnitStepOverW (P : Ix.Kernel.Role → Prop)
    (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop) (ρ : BRun) (t : Ix.Kernel.RoleTable)
    (g : Nat) : Prop :=
  ∀ (r : Ix.Kernel.Role) (a : _root_.Address) (R R₁ R' : Ixon.Env) (env₁ : Ix.Kernel.Env .anon),
    roleGroup g = [r] → P r → t.addressOf? r = some a → Admits ρ t g R R' →
    AdmitsReads ρ t R R' → BndOver.{u} L t (· < g) R₁ env₁ → AddsAt R₁ R' a → StoreLe R R₁ →
    WalkedStored ρ t (· < g) R₁ env₁ → StoreLevelsParams t R₁ →
    ∃ env' : Ix.Kernel.Env .anon, (∀ ci ∈ env₁.consts, ci ∈ env'.consts) ∧
      BeforeRaise.{u} L t g R' env' ∧ WalkedStored ρ t (· < g + 1) R' env' ∧
      StoreLevelsParams t R'

/-- **The step of group `g`** (module docstring). -/
def GroupStepOverW (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (ρ : BRun) (t : Ix.Kernel.RoleTable) (g : Nat) : Prop :=
  ∀ (R R' : Ixon.Env) (env : Ix.Kernel.Env .anon),
    BndOverW.{u} L ρ t (· < g) R env → Admits ρ t g R R' → AdmitsReads ρ t R R' →
    PlainClosureFacts ρ t g R R' →
    ∃ env' : Ix.Kernel.Env .anon, (∀ ci ∈ env.consts, ci ∈ env'.consts) ∧
      BndOverW.{u} L ρ t (· < g + 1) R' env'

/-! ## Store congruence and role-unit record coverage -/

/-- **The walked records stored depend on the store only through its records.** -/
theorem walkedStored_storeCongr {ρ : BRun} {t : Ix.Kernel.RoleTable} {G : Nat → Prop}
    {R R' : Ixon.Env} {env : Ix.Kernel.Env .anon}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a) (h : WalkedStored ρ t G R env) :
    WalkedStored ρ t G R' env := by
  refine ⟨fun x c n hx hnb hlog hlogB hchk => ?_, h.2⟩
  rw [← recordOf_storeCongr hc] at hx
  exact h.1 x c n hx hnb hlog
    (fun cb hcb => hlogB cb (by rw [← recordOf_storeCongr hc]; exact hcb)) hchk

/-- **The non-block records stored depend on the store only through its records.** -/
theorem recordsStored_storeCongr {t : Ix.Kernel.RoleTable} {R R' : Ixon.Env}
    {env : Ix.Kernel.Env .anon} (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (h : RecordsStored t R env) : RecordsStored t R' env := by
  intro x c hx hnb
  rw [← recordOf_storeCongr hc] at hx
  exact h x c hx hnb

set_option maxRecDepth 100000 in
private theorem opRoles_walked : RoleOps.opRoles.all (fun r => walkedRole r) = true := by
  decide +kernel

/-- **The non-block records stored after a role unit's step.** -/
theorem recordsStored_roleUnit {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {g : Nat} {r : Ix.Kernel.Role} {a : _root_.Address}
    {R₁ R' : Ixon.Env} {env₁ env' : Ix.Kernel.Env .anon} (htwf : t.wf = true)
    (hr : r ∈ roleGroup g) (hk : r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms)
    (ha : t.addressOf? r = some a) (hadds : AddsAt R₁ R' a)
    (hext : ∀ ci ∈ env₁.consts, ci ∈ env'.consts) (hB : BeforeRaise.{u} L t g R' env')
    (h : RecordsStored t R₁ env₁) : RecordsStored t R' env' := by
  intro x c hx hnb
  cases h' : R'.consts.get? x with
  | none =>
    unfold recordOf at hx
    rw [h'] at hx
    cases hx
  | some lc =>
    rcases hadds.2.1 x lc h' with h₁ | hxa
    · have hx₁ : recordOf R₁ x = some c := by
        unfold recordOf at hx ⊢
        rw [h₁]
        rw [h'] at hx
        exact hx
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (h x c hx₁ hnb)
      exact Option.isSome_iff_exists.mpr ⟨ci, find_of_ext hext hB.shape.reading.nodup hci⟩
    · have hkr : keptRole r := by
        rcases hk with hop | hs
        · exact Or.inl (Or.inl (List.all_eq_true.mp opRoles_walked r hop))
        · exact Or.inr hs
      obtain ⟨ci, hci, -⟩ := hB.shape.kept g r a (Nat.lt_succ_self g) hr hkr ha
      have hkey : keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
      rw [hxa, hkey]
      exact Option.isSome_iff_exists.mpr ⟨ci, hci⟩

/-- **The walked records stored past a group with no role unit**, from `WalkedStored` below `g`
and every kept role of group `g` stored. -/
theorem walkedStored_succ_of_kept {ρ : BRun} {t : Ix.Kernel.RoleTable} {g : Nat}
    {R₁ : Ixon.Env} {env₁ : Ix.Kernel.Env .anon} (htwf : t.wf = true)
    (h : WalkedStored ρ t (· < g) R₁ env₁)
    (hkept : ∀ r ∈ roleGroup g, keptRole r → ∀ x, t.addressOf? r = some x →
      ∃ ci, env₁.find? (Ix.Kernel.Key.role r) = some ci) :
    WalkedStored ρ t (· < g + 1) R₁ env₁ := by
  refine ⟨h.1, fun r x hw hgr ha => ?_⟩
  by_cases hlt : Ix.SpecDigest.groupOf r < g
  · exact h.2 r x hw hlt ha
  · have hgr' : Ix.SpecDigest.groupOf r < g + 1 := hgr
    have e : Ix.SpecDigest.groupOf r = g := by omega
    have hr : r ∈ roleGroup g := by
      rw [← e]
      exact role_mem_roleGroup r
    obtain ⟨ci, hci⟩ := hkept r hr (Or.inl (Or.inl hw)) x ha
    have hkey : keyOf t x = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
    rw [hkey]
    exact Option.isSome_iff_exists.mpr ⟨ci, hci⟩

/-! ## The step of a group from its parts -/

private theorem literalRoles_anchors : ∀ r ∈ literalRoles, r ∈ shapeAnchors := by decide

set_option maxRecDepth 100000 in
private theorem literalRoles_groups_le : ∀ r ∈ literalRoles, Ix.SpecDigest.groupOf r ≤ 45 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem natRoles_below :
    Ix.SpecDigest.groupOf .nat < 41 ∧ Ix.SpecDigest.groupOf .natZero < 41 ∧
      Ix.SpecDigest.groupOf .natSucc < 41 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem valLimit_literalGroup : valLimit 45 = 41 := by decide

/-- **The invariant below `g + 1` at a group with no role unit.** -/
theorem bndOver_succ_of_noUnit {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {g : Nat} {R₁ : Ixon.Env} {env₁ : Ix.Kernel.Env .anon}
    (hall : AllBound t) (htwf : t.wf = true) (hg6 : 6 ≤ g) (hg : g < 77)
    (hnu : ∀ r ∈ roleGroup g, ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms))
    (hb₁ : BndOver.{u} L t (· < g) R₁ env₁) (hkept : GroupKept t g R₁ env₁)
    (hshapes : Shapes (· < g + 1) env₁) :
    BndOver.{u} L t (· < g + 1) R₁ env₁ := by
  have hfab := fabKeys_of_groupKept htwf hg6 hnu hkept
  have hlit : g = 45 → Ix.Kernel.strLitSupported env₁ = true ∧
      ∀ r ∈ literalRoles, Core.fabricatedRole r = true → ∀ a, t.addressOf? r = some a →
        ∃ ci, env₁.find? (Core.keyOf t a) = some ci := by
    intro h45
    refine ⟨?_, fun r hrl hf a ha => ?_⟩
    · obtain ⟨E, hE⟩ := OpInstall.recordsFor_exists hb₁.shape.committed
      obtain ⟨Reg, hR⟩ := hb₁.clause
      have hC := hR E hE (some (valLimit g)) (carried_valLimit g) (limWithin_below t g)
      obtain ⟨h1, h2, h3⟩ := natRoles_below
      have hlim : ∀ n, some (valLimit g) = some n → n = 41 := by
        intro n hn
        rw [h45, valLimit_literalGroup] at hn
        exact (Option.some.inj hn).symm
      have hnat : Ix.Kernel.natLitSupported env₁ = true :=
        hC.companions.natLit ⟨hall .nat, fun n hn => by rw [hlim n hn]; exact h1⟩
          ⟨hall .natZero, fun n hn => by rw [hlim n hn]; exact h2⟩
          ⟨hall .natSucc, fun n hn => by rw [hlim n hn]; exact h3⟩
      refine strLitSupported_of_shapes hnat hshapes (fun r hr => ?_)
      have hle := literalRoles_groups_le r hr
      show Ix.SpecDigest.groupOf r < g + 1
      omega
    · by_cases hlt : Ix.SpecDigest.groupOf r < g
      · obtain ⟨ci, hci, -⟩ := hb₁.shape.kept _ r a hlt (role_mem_roleGroup r)
          (Or.inl (Or.inr (literalRoles_anchors r hrl))) ha
        rw [Core.keyOf_of_addressOf htwf ha]
        exact ⟨ci, hci⟩
      · have hle : Ix.SpecDigest.groupOf r ≤ 45 := literalRoles_groups_le r hrl
        have hgr : Ix.SpecDigest.groupOf r = g := by omega
        have hmem : r ∈ roleGroup g := by
          rw [← hgr]
          exact role_mem_roleGroup r
        exact hfab r hmem hf a ha
  have htail : g = 76 → Core.PrimEqnEnv env₁ := fun h76 => by
    subst h76
    exact primEqnEnv_of_bndOver hall hb₁ hshapes
  have hraise : RaiseAt t env₁ g :=
    raiseAt_of_noOps hg6 (fun r hr hop' => hnu r hr (Or.inl hop')) hfab hlit htail
  have hB : BeforeRaise.{u} L t g R₁ env₁ :=
    beforeRaise_of_kept hall hb₁ (fun r hr hkr a ha => hkept.1 r hr hkr (hnu r hr) a ha)
      hkept.2 hshapes hraise
  exact bndOver_of_beforeRaise hall hg hB

/-- **The step of group `g`, from its parts.** -/
theorem groupStepOverW_of_parts {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {ρ : BRun}
    {t : Ix.Kernel.RoleTable} {g : Nat}
    (hall : AllBound t) (htwf : t.wf = true) (hg6 : 6 ≤ g) (hg : g < 77)
    (hcl : ClosureStepOverW.{u} L ρ t g) (hnone : RoleFreeShapes.{u} L ρ t g)
    (hop : RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L ρ t g)
    (hax : RoleUnitStepOverW.{u} (· ∈ standardAxioms) L ρ t g) :
    GroupStepOverW.{u} L ρ t g := by
  intro R R' env hW hadm hrd hcf
  obtain ⟨hb, hws, hrs, hlp⟩ := hW
  obtain ⟨R₁, env₁, hRR₁, hR₁R', hblobs, hunit, hext, hb₁, hkept, hws₁, hrs₁, hlp₁⟩ :=
    hcl R R' env hb hws hrs hlp hadm hrd hcf
  by_cases hu : ∃ r ∈ roleGroup g, r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms
  · obtain ⟨r, hr, hk⟩ := hu
    have hsingle : roleGroup g = [r] := roleGroup_unit hr hk
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hall r)
    have hadds : AddsAt R₁ R' a := by
      refine ⟨hR₁R'.1, fun x lc hx => ?_, fun x b => ⟨hblobs x b, hR₁R'.2 x b⟩⟩
      cases h₁ : R₁.consts.get? x with
      | some lc' =>
        have e : some lc' = some lc := (hR₁R'.1 x lc' h₁).symm.trans hx
        exact Or.inl e
      | none =>
        obtain ⟨r', hr', ha', -⟩ := hunit x (by rw [hx]; rfl) h₁
        rw [hsingle] at hr'
        have er : r' = r := List.mem_singleton.mp hr'
        rw [er, ha] at ha'
        exact Or.inr (Option.some.inj ha').symm
    rcases hk with hk' | hk'
    · obtain ⟨env', hext', hB', hws', hlp'⟩ :=
        hop r a R R₁ R' env₁ hsingle hk' ha hadm hrd hb₁ hadds hRR₁ hws₁ hlp₁
      exact ⟨env', fun ci h => hext' ci (hext ci h),
        ⟨bndOver_of_beforeRaise hall hg hB', hws',
          recordsStored_roleUnit htwf hr (Or.inl hk') ha hadds hext' hB' hrs₁, hlp'⟩⟩
    · obtain ⟨env', hext', hB', hws', hlp'⟩ :=
        hax r a R R₁ R' env₁ hsingle hk' ha hadm hrd hb₁ hadds hRR₁ hws₁ hlp₁
      exact ⟨env', fun ci h => hext' ci (hext ci h),
        ⟨bndOver_of_beforeRaise hall hg hB', hws',
          recordsStored_roleUnit htwf hr (Or.inr hk') ha hadds hext' hB' hrs₁, hlp'⟩⟩
  · have hnu : ∀ r ∈ roleGroup g, ¬ (r ∈ RoleOps.opRoles ∨ r ∈ standardAxioms) :=
      fun r hr hk => hu ⟨r, hr, hk⟩
    have hsame : ∀ x, R₁.consts.get? x = R'.consts.get? x := by
      intro x
      cases h₁ : R₁.consts.get? x with
      | some lc => exact (hR₁R'.1 x lc h₁).symm
      | none =>
        cases h' : R'.consts.get? x with
        | none => rfl
        | some lc =>
          obtain ⟨r', hr', -, hk'⟩ := hunit x (by rw [h']; rfl) h₁
          exact absurd hk' (hnu r' hr')
    have hrec' : ∀ x c, recordOf R' x = some c → (∀ ms, c.info ≠ .muts ms) →
        (env₁.find? (keyOf t x)).isSome = true := by
      intro x c hrc hnm
      rw [← recordOf_storeCongr hsame] at hrc
      exact hrs₁ x c hrc hnm
    have hshapes : Shapes (· < g + 1) env₁ := hnone hnu R R₁ R' env₁ hadm hrd hR₁R' hb₁ hkept hrec'
    have hb₂ : BndOver.{u} L t (· < g + 1) R₁ env₁ :=
      bndOver_succ_of_noUnit hall htwf hg6 hg hnu hb₁ hkept hshapes
    have hws₂ : WalkedStored ρ t (· < g + 1) R₁ env₁ :=
      walkedStored_succ_of_kept htwf hws₁ (fun r hr hkr a ha => by
        obtain ⟨ci, hci, -⟩ := hkept.1 r hr hkr (hnu r hr) a ha
        exact ⟨ci, hci⟩)
    have hsameB : ∀ x, R₁.blobs.get? x = R'.blobs.get? x := by
      intro x
      cases h₁ : R₁.blobs.get? x with
      | some b => exact (hR₁R'.2 x b h₁).symm
      | none =>
        cases h' : R'.blobs.get? x with
        | none => rfl
        | some b =>
          have := hblobs x b h'
          rw [h₁] at this
          cases this
    exact ⟨env₁, hext, ⟨bndOver_storeCongr hsame hsameB hb₂, walkedStored_storeCongr hsame hws₂,
      recordsStored_storeCongr hsame hrs₁, hlp₁.of_storeCongr hsame⟩⟩

/-! ## The fold and the witness -/

/-- **The invariant below every group from 6 to 77.** -/
theorem fold_groups_overW {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {ρ : BRun}
    {t : Ix.Kernel.RoleTable} {Rs : Nat → Ixon.Env} {env₆ : Ix.Kernel.Env .anon}
    (hbase : BndOverW.{u} L ρ t (· < 6) (Rs 6) env₆)
    (hadm : ∀ g, 6 ≤ g → g < 77 → Admits ρ t g (Rs g) (Rs (g + 1)))
    (hrd : ∀ g, 6 ≤ g → g < 77 → AdmitsReads ρ t (Rs g) (Rs (g + 1)))
    (hcf : ∀ g, 6 ≤ g → g < 77 → PlainClosureFacts ρ t g (Rs g) (Rs (g + 1)))
    (hstep : ∀ g, 6 ≤ g → g < 77 → GroupStepOverW.{u} L ρ t g) :
    ∀ g, 6 ≤ g → g ≤ 77 → ∃ env : Ix.Kernel.Env .anon,
      (∀ ci ∈ env₆.consts, ci ∈ env.consts) ∧ BndOverW.{u} L ρ t (· < g) (Rs g) env := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => exact fun _ => ⟨env₆, fun _ h => h, hbase⟩
  | succ g hg ih =>
    intro hg77
    obtain ⟨env, hext, hb⟩ := ih (by omega)
    obtain ⟨env', hext', hb'⟩ := hstep g hg (by omega) (Rs g) (Rs (g + 1)) env hb
      (hadm g hg (by omega)) (hrd g hg (by omega)) (hcf g hg (by omega))
    exact ⟨env', fun ci h => hext' ci (hext ci h), hb'⟩

/-- **The invariant on the 77 groups gives a table witness on every group**, for `OverWLP L`. -/
theorem overWLP_of_bndOverW {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {ρ : BRun}
    {t : Ix.Kernel.RoleTable} {R : Ixon.Env} {env : Ix.Kernel.Env .anon}
    (h : BndOverW.{u} L ρ t (· < 77) R env) :
    TableWitness.{u} (OverWLP.{u} L) t (fun _ => True) R env :=
  have hw := overW_of_bndOver h.bnd
  { shape := hw.shape, facts := ⟨hw.facts, h.levelsParams⟩ }

/-- **The invariant on the 77 groups gives a table witness on every group**, for `OverW L`. -/
theorem overW_of_bndOverW {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} {ρ : BRun}
    {t : Ix.Kernel.RoleTable} {R : Ixon.Env} {env : Ix.Kernel.Env .anon}
    (h : BndOverW.{u} L ρ t (· < 77) R env) :
    TableWitness.{u} (OverW.{u} L) t (fun _ => True) R env :=
  overW_of_bndOver h.bnd

/-- **The six basis groups with walked/stored coverage.** -/
def BasisOverW (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop) : Prop :=
  ∀ t ρ Rs, Run t ρ Rs → AllBound t → t.check = .ok () →
    ∃ env, BndOverW.{u} L ρ t (· < 6) (Rs 6) env

/-! ## The binding half -/

/-- **The binding half for `OverWLP L`**, carrying `WalkedStored`, `RecordsStored`, and
`StoreLevelsParams` through the 77 validation groups. -/
theorem binding_skeleton_overWLP {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    {calls : List (Call F)} {d : Digest}
    (bindingClaimExport : BindingClaimExportObs Run calls d)
    (basisGroups : BasisOverW.{u} L Run)
    (groupAdmissions : AdmitsChain Run) (groupAdmissionReads : AdmitsReadsChain Run)
    (groupClosureFacts : PlainClosureFactsChain Run)
    (groupClosure : AtGroups Run (ClosureStepOverW.{u} L))
    (groupWithoutRoleUnit : AtGroups Run (RoleFreeShapes.{u} L))
    (operationRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L))
    (standardAxiomRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L)) :
    BindingSpecOn.{u} (OverWLP.{u} L) calls d := by
  intro bytes spec a hde hdig V
  rcases bindingClaimExport bytes spec a hde hdig V with
    hcol | ⟨tb, t, htb, hadmt, hall, E₀, rank, Rs, hload, hrun⟩
  · exact Or.inl hcol
  · have ht : t.check = .ok () :=
      ((IxVM.V05.admitBinding_ok_iff _ t).mp hadmt).wellFormed
    have htwf : t.wf = true := wf_of_check ht
    obtain ⟨env₆, hb6⟩ := basisGroups t _ Rs hrun hall ht
    obtain ⟨env, -, hb⟩ :=
      fold_groups_overW hb6
      (groupAdmissions t _ Rs hrun) (groupAdmissionReads t _ Rs hrun)
      (groupClosureFacts t _ Rs hrun)
      (fun g hg6 hg => groupStepOverW_of_parts hall htwf hg6 hg
        (groupClosure t _ Rs hrun hall ht g hg6 hg)
        (groupWithoutRoleUnit t _ Rs hrun hall ht g hg6 hg)
        (operationRoleUnit t _ Rs hrun hall ht g hg6 hg)
        (standardAxiomRoleUnit t _ Rs hrun hall ht g hg6 hg)) 77 (by omega) (Nat.le_refl 77)
    have hlast := groupAdmissions t _ Rs hrun 76 (by omega) (by omega)
    exact Or.inr ⟨tb, t, Rs 77, env, htb, hadmt, hall,
      loadedBy_sub hload hlast.loaded hlast.loadedBlobs, overWLP_of_bndOverW hb⟩

/-- **The binding half for `OverW L`**, carrying `WalkedStored` and `RecordsStored` through the
77 validation groups. -/
theorem binding_skeleton_overW {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    {calls : List (Call F)} {d : Digest}
    (bindingClaimExport : BindingClaimExportObs Run calls d)
    (basisGroups : BasisOverW.{u} L Run)
    (groupAdmissions : AdmitsChain Run) (groupAdmissionReads : AdmitsReadsChain Run)
    (groupClosureFacts : PlainClosureFactsChain Run)
    (groupClosure : AtGroups Run (ClosureStepOverW.{u} L))
    (groupWithoutRoleUnit : AtGroups Run (RoleFreeShapes.{u} L))
    (operationRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L))
    (standardAxiomRoleUnit : AtGroups Run (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L)) :
    BindingSpecOn.{u} (OverW.{u} L) calls d := by
  intro bytes spec a hde hdig V
  rcases binding_skeleton_overWLP bindingClaimExport basisGroups groupAdmissions
    groupAdmissionReads groupClosureFacts groupClosure groupWithoutRoleUnit
    operationRoleUnit standardAxiomRoleUnit bytes spec a hde hdig V with
    hcol | ⟨tb, t, R, env, htb, hadmt, hall, hload, hw⟩
  · exact Or.inl hcol
  · exact Or.inr ⟨tb, t, R, env, htb, hadmt, hall, hload, ⟨hw.shape, hw.facts.1⟩⟩

end IxVM.Refinement.Binding
