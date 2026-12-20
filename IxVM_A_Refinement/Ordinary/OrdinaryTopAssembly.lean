import IxVM_A_Refinement.Ordinary.OrdinaryComposed
import IxVM_A_Refinement.Ordinary.OrdinaryBindingDischarge
import IxVM_A_Refinement.Ordinary.OrdinaryGroupSteps
import IxVM_A_Refinement.Ordinary.OrdinaryPlainTyping
import IxVM_A_Refinement.Ordinary.OrdinaryPlainRoles
import IxVM_A_Refinement.Ordinary.OrdinaryOpCertObs
import IxVM_A_Refinement.Ordinary.OrdinaryGraphsClosure
import IxVM_A_Refinement.Ordinary.OrdinaryTypingDischarge
import IxVM_A_Refinement.Binding.RunStepStores
import IxVM_A_Refinement.Binding.RegistryBasis
import IxVM_A_Refinement.Binding.Raise
import IxVM_A_Refinement.Binding.Close
import IxVM_A_Refinement.Binding.BitVecEqns
import IxVM_A_Refinement.Binding.OpRefine
import IxVM_A_Refinement.Binding.RunStepStores
import IxVM_A_Refinement.Assembly.NativeBlockTableOf
import IxVM_A_Refinement.Assembly.NativeBlockEtaFields
import IxVM_A_Refinement.Assembly.FoldClauseAlias
import IxVM_A_Refinement.Decl.EtaOpen
import IxCK.Kernel.Audit.Axioms

/-! # Top-Level Model-Free Ordinary Pipeline Assembly (`OrdinaryTopAssembly`)

Wires together all unconditional pieces of the model-free, channel-7-free `Ordinary` pipeline
into top-level consistency assembly theorems parameterized ONLY by a single modeled-family
step hook `OrdinaryFamilyStepHook.{u}`:

1. **Prefix-threaded invariants (`OrdinaryStepInv`, `OrdinaryPrefixFacts`)**:
   threads `UniformEnvInvReg`, `NativeCapsRegComplete`, `HashKeyed`, `Decl.UniformPrefixInv`,
   and `UniformNativeReg` alongside `OrdinaryFacts`, `Binding.Shapes`, and `opsPinned`.
2. **Unified modeled-family step hook (`OrdinaryFamilyStepHook`)**:
   receives `OrdinaryStepInv` (providing `Core.ScopedCoreFacts (Core.Ctx.stored ⟨Ec, env, t, lim⟩)`),
   `OrdinaryGateAt`, `OrdinaryFamRecRecord`, `FamilyCallAtLim`, `StepStore`, and freshness/coverage,
   and returns a clean `BlockRouteJ rulesJ` installation with `Reads`/`StoredAs`,
   `OrdinaryMemberLoaded`, and store-polymorphic `Decl.UniformPrefixInv` preservation.
3. **Unconditional plain-unit steps**: discharges all 6 plain unit kinds (standalone defn/thm/opaque,
   definition block, standalone late recursor, Route-1 telescope native inductive, Route-2 alias
   native inductive) plus `otherBlock` refusal while preserving `OrdinaryStepInv`.
4. **Unconditional twin recursor step**: discharges both in-run (`fam B = some rb`) and pre-stored
   (`fam B = none`) twin recursor blocks via `DeclRecTwinRunJ twinPosRulesJ` under `Clean env`
   (`w.model? = none`, zero `.model` companions), preserving `OrdinaryStepInv`.
5. **Unconditional binding-half fold (`ordinary_bindingSpecPrefix_of_familyStep` and
   `ordinary_bindingSpec_of_familyStep`)**: folds groups `6..79` over `OrdinaryBindingRun'`
   with unconditional closure graphs, plain/twin/role steps, stored shapes, and limit raises.
6. **Unconditional prefix-threaded typing-half fold (`ordinary_typingStepsPrefix_of_familyStep`
   and `ordinary_typingSpecPrefix_of_familyStep`)**: folds `WalkTop` over
   `ordinaryFamGraph_of_walkTop_uncond` threading `OrdinaryStepInv` through every step.
7. **Top-level `IxVM.Consistency.CircuitComposed.{u}` (`ordinary_circuitComposed_of_familyStep`)**:
   joins `ordinary_bindingSpecPrefix_of_familyStep` and `ordinary_typingSpecPrefix_of_familyStep`
   via `IxVM.Consistency.binding_discharge` and `IxVM.Consistency.circuitToSource`.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx ixAddr)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Prefix-Threaded Step Invariants, Basis Initialization, and Limit Raising -/

/-- Prefix-threaded model-free invariant on an intermediate environment `env` at a fixed
native-family registry `Reg`, store `Ec`, and role-enforcement limit `lim`. -/
structure OrdinaryStepInv (t : RoleTable) (Ec : Ixon.Env) (lim : Option Nat)
    (Reg : NativeFam .anon → Prop) (env : Env .anon) : Prop where
  envInvReg : UniformEnvInvReg.{u} t Reg env
  capsComp : NativeCapsRegComplete env Reg
  hashKeyed : HashKeyed t env
  prefixInv : Decl.UniformPrefixInv.{u} Ec t lim env
  nativeReg : UniformNativeReg t Ec env Reg

theorem OrdinaryStepInv.envInv {t : RoleTable} {Ec : Ixon.Env} {lim : Option Nat}
    {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (h : OrdinaryStepInv.{u} t Ec lim Reg env) : UniformEnvInv.{u} t env :=
  UniformEnvInv.ofReg h.envInvReg h.capsComp

/-- Store-level prefix-threaded witness facts extending `OrdinaryFacts` with a native-family
registry `Reg`, `HashKeyed`, carried-limit `Decl.UniformPrefixInv`, `Binding.Shapes`, and
pinned admitted operations. -/
structure OrdinaryPrefixFacts (t : RoleTable) (G : Nat → Prop) (R : Ixon.Env)
    (env : Env .anon) : Prop where
  facts : OrdinaryFacts.{u} t G R env
  reg : ∃ Reg : NativeFam .anon → Prop,
    UniformEnvInvReg.{u} t Reg env ∧
    NativeCapsRegComplete env Reg ∧
    ∀ E, RecordsFor R E → UniformNativeReg t E env Reg
  hashKeyed : HashKeyed t env
  prefixCarried : ∀ E, RecordsFor R E → ∀ lim, Binding.Carried lim → LimWithin G t lim →
    Decl.UniformPrefixInv.{u} E t lim env
  shapes : Binding.Shapes G env
  opsPinned : ∀ r ∈ RoleOps.opRoles, G (Ix.SpecDigest.groupOf r) →
    Ix.Kernel.natOpStoredOk env (.role r) = true
  natAddOk : G (Ix.SpecDigest.groupOf .natAdd) →
    Ix.Kernel.Rules.natAddTyOk (env.find? Ix.Kernel.natAddName) = true

/-- Project `OrdinaryPrefixFacts` onto `OrdinaryFacts`. -/
theorem OrdinaryPrefixFacts.toOrdinaryFacts {t : RoleTable} {G : Nat → Prop} {R : Ixon.Env}
    {env : Env .anon} (h : OrdinaryPrefixFacts.{u} t G R env) : OrdinaryFacts.{u} t G R env :=
  h.facts

/-- Extract `OrdinaryStepInv` at any record store `Ec` for `R` and carried limit `lim`. -/
theorem OrdinaryPrefixFacts.stepInvAt {t : RoleTable} {G : Nat → Prop} {R Ec : Ixon.Env}
    {lim : Option Nat} {env : Env .anon} (h : OrdinaryPrefixFacts.{u} t G R env)
    (hEc : RecordsFor R Ec) (hcar : Binding.Carried lim) (hlim : LimWithin G t lim) :
    ∃ Reg, OrdinaryStepInv.{u} t Ec lim Reg env := by
  obtain ⟨Reg, hreg, hcomp, hnat⟩ := h.reg
  exact ⟨Reg, hreg, hcomp, h.hashKeyed, h.prefixCarried Ec hEc lim hcar hlim, hnat Ec hEc⟩

/-- `EtaUseFacts` directly from `UniformStoreInv`, `UniformEtaExtra`, and the former's sort
telescope (zero `FoldStoreInv` or `RecK`). -/
theorem uniformEtaUseFacts {env : Env .anon} (hS : UniformStoreInv env)
    (hE : UniformEtaExtra env) {T kc : KKey} {cvT cvc : ConstantVal .anon}
    {caps : IndCaps .anon} {nP nF : Nat}
    (hT : env.find? T = some (.indInfo cvT caps)) (heta : caps.eta = true)
    (hctor : caps.etaCtor = some kc) (hkc : env.find? kc = some (.ctorInfo cvc nP nF))
    (hsort : ∃ bs l, cvT.type.stripPis caps.etaParams = some (bs, .sort l) ∧
      caps.sortZ = l.zeronessOf) :
    Core.EtaUseFacts env T kc cvT caps nP nF where
  towers := hS.etaTowers T cvT caps hT heta
  sort := hsort
  type := hE.etaStable T kc cvT cvc caps nP nF hT heta hctor hkc env (EnvExt.refl env)
  ctorHead := fun cvc' hkc' => by
    obtain ⟨cbs, hstrip⟩ := hE.etaCtorShape T kc cvT cvc' caps nP nF hT heta hctor hkc'
    exact ⟨_, Ix.Kernel.Model.family_of_residual hstrip⟩

/-- `HashKeyed` is preserved when every newly prepended constant is either at `keyOf t x` for
a 32-byte address `x`, at a `.role r` key, or at an `.aux` key. -/
theorem hashKeyed_append {t : RoleTable} {env : Env .anon} {new : List (ConstantInfo .anon)}
    (ht : t.check = .ok ()) (h : HashKeyed t env)
    (hnew : ∀ ci ∈ new, (∃ x : _root_.Address, ci.name = keyOf t x ∧ x.hash.size = 32) ∨
      (∃ r : Ix.Kernel.Role, ci.name = .role r ∧ ∀ y, Core.keyOf t y = .role r → y.hash.size = 32) ∨
      ∃ k s, ci.name = .aux k s) :
    HashKeyed t ⟨new ++ env.consts⟩ := by
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  intro ci hci y hy
  rcases List.mem_append.mp hci with hm | hold
  · rcases hnew ci hm with ⟨x, hnm, hsz⟩ | ⟨r, hnm, hr⟩ | ⟨k, s, hnm⟩
    · have hxy : x = y := Core.keyOf_inj htwf (hnm.symm.trans hy)
      exact hxy ▸ hsz
    · exact hr y (hy.symm.trans hnm)
    · exact (keyOf_nonAux t y k s (hy.symm.trans hnm)).elim
  · exact h ci hold y hy

/-- `HashKeyed` for a single newly prepended constant. -/
theorem hashKeyed_cons {t : RoleTable} {env : Env .anon} {ci : ConstantInfo .anon}
    (ht : t.check = .ok ()) (h : HashKeyed t env)
    (hci : (∃ x : _root_.Address, ci.name = keyOf t x ∧ x.hash.size = 32) ∨
      (∃ r : Ix.Kernel.Role, ci.name = .role r ∧ ∀ y, Core.keyOf t y = .role r → y.hash.size = 32) ∨
      ∃ k s, ci.name = .aux k s) :
    HashKeyed t ⟨ci :: env.consts⟩ :=
  hashKeyed_append (new := [ci]) ht h fun ci' hm => by
    rw [List.mem_singleton] at hm; subst hm; exact hci

/-- `UniformNativeReg` is preserved along any `EnvExt` that installs no new non-basis
native-route inductive constant. -/
theorem uniformNativeReg_of_noNewNativeInd {t : RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {Reg : NativeFam .anon → Prop}
    (hreg : UniformNativeReg t E env Reg) (hext : EnvExt env env₂)
    (hnoNew : ∀ P ip cv caps,
      env₂.find? (keyOf t P) = some (.indInfo cv caps) →
      env.find? (keyOf t P) = none →
      reservedBasisNames.contains (keyOf t P) = false →
      (∃ cm, Ix.Cert.recordAt E P = some cm ∧ cm.info = .iPrj ip) →
      NativeAt E ip.block → False) :
    UniformNativeReg t E env₂ Reg := by
  intro P ip ⟨⟨cv, caps, hf₂⟩, hres, hcm, hnat⟩
  cases hf₁ : env.find? (keyOf t P) with
  | none => exact (hnoNew P ip cv caps hf₂ hf₁ hres hcm hnat).elim
  | some ci =>
    have hf' := hext.find hf₁
    rw [hf₂] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨nfam, hR, hread, har, hlps⟩ := hreg P ip ⟨⟨cv, caps, hf₁⟩, hres, hcm, hnat⟩
    exact ⟨nfam, hR,
      ⟨hread.1.ext linkLaws_formerOpenTrace hext, hread.2⟩,
      har.mono hext.find, hlps⟩

/-- `UniformNativeReg` is preserved along any `EnvExt` that adds no new inductive constants at all. -/
theorem uniformNativeReg_of_noNewInd {t : RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {Reg : NativeFam .anon → Prop}
    (hreg : UniformNativeReg t E env Reg) (hext : EnvExt env env₂)
    (hnoInd : NewSat env env₂ (fun ci => ∀ cv caps, ci ≠ .indInfo cv caps)) :
    UniformNativeReg t E env₂ Reg :=
  uniformNativeReg_of_noNewNativeInd hreg hext fun P _ cv caps hf₂ hf₁ _ _ _ => by
    rcases hnoInd (keyOf t P) (.indInfo cv caps) hf₂ with hold | hne
    · rw [hf₁] at hold; exact nomatch hold
    · exact hne cv caps rfl

private theorem basisEnv_find_ind_reserved_top {k : Key .anon} {cv : ConstantVal .anon}
    {caps : IndCaps .anon}
    (hf : IxVM.Refinement.TableInhabit.basisEnv.find? k = some (.indInfo cv caps)) :
    reservedBasisNames.contains k = true := by
  have hmem := Env.find?_mem hf
  have hnm : cv.name = k := Env.find?_name hf
  rw [← hnm]
  have hall : IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci =>
      match ci with
      | .indInfo cv' _ => reservedBasisNames.contains cv'.name
      | _ => true) = true := by decide
  exact List.all_eq_true.mp hall (.indInfo cv caps) hmem

/-- `OrdinaryPrefixFacts` holds at `basisEnv` for any store congruent to `basisStore`. -/
theorem ordinaryPrefixFacts_basis_at {t : RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) (hall : AllBound t) {R : Ixon.Env}
    (hc : ∀ a, IxVM.Refinement.StoreInhabit.basisStore.consts.get? a = R.consts.get? a)
    (hb : ∀ a, IxVM.Refinement.StoreInhabit.basisStore.blobs.get? a = R.blobs.get? a) :
    OrdinaryPrefixFacts.{u} t (· < 6) R IxVM.Refinement.TableInhabit.basisEnv := by
  let basisEnv := IxVM.Refinement.TableInhabit.basisEnv
  have hbnd : OrdinaryBnd.{u} t (· < 6) R basisEnv := ordinaryBnd_basis_at ht hpre hall hc hb
  have hinvB := uniformEnvInv_basis.{u} ht
  have hregBasis : UniformEnvInvReg.{u} t (fun _ => False) basisEnv :=
    { uniformReg := fun V _ => InvReg.ofInv_empty (basisEnv_uniformInv V)
      storeInv := hinvB.storeInv
      clean := hinvB.clean
      nodup := hinvB.nodup
      tableWf := hinvB.tableWf
      etaExtra := hinvB.etaExtra
      auxSynced := hinvB.auxSynced
      lvClauses := hinvB.lvClauses }
  have hcompBasis : NativeCapsRegComplete basisEnv (fun _ => False) := by
    intro T cv caps hf hres _
    have htr := basisEnv_find_ind_reserved_top hf
    rw [htr] at hres; exact nomatch hres
  have hnatBasis : ∀ E, RecordsFor R E → UniformNativeReg t E basisEnv (fun _ => False) := by
    intro E _ P ip ⟨⟨cv, caps, hf⟩, hres, _, _⟩
    have htr := basisEnv_find_ind_reserved_top hf
    rw [htr] at hres; exact nomatch hres
  have hshapes6 : Binding.Shapes (· < 6) basisEnv :=
    { bool := fun h => by exfalso; exact absurd h (by decide)
      char := fun h => by exfalso; exact absurd h (by decide)
      string := fun h => by exfalso; exact absurd h (by decide)
      list := fun h => by exfalso; exact absurd h (by decide)
      charOfNat := fun h => by exfalso; exact absurd h (by decide)
      stringOfList := fun h => by exfalso; exact absurd h (by decide)
      iff := fun h => by exfalso; exact absurd h (by decide)
      nonempty := fun h => by exfalso; exact absurd h (by decide)
      eqns := fun _ h46 h6 => by omega }
  have hops6 : ∀ r ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r < 6 →
      Ix.Kernel.natOpStoredOk basisEnv (.role r) = true := by
    intro r hr hlt
    have hge : ∀ x ∈ RoleOps.opRoles, 6 ≤ Ix.SpecDigest.groupOf x := by decide
    have := hge r hr
    omega
  exact
    { facts := hbnd.facts
      reg := ⟨fun _ => False, hregBasis, hcompBasis, hnatBasis⟩
      hashKeyed := Binding.hashKeyed_basis_at ht hpre
      prefixCarried := fun E hE lim _ hlim =>
        uniformPrefixFacts_basis_at ht hpre hall E
          (Binding.recordsFor_storeCongr (fun a => (hc a).symm) (fun a => (hb a).symm) hE) lim hlim
      shapes := hshapes6
      opsPinned := hops6
      natAddOk := fun hlt => absurd hlt (by decide) }

/-! ### Raising the limit on `Decl.UniformPrefixInv` -/

/-- Replace the role-enforcement limit of `UniformPrefixInv` while keeping the same store, table,
and environment. -/
theorem uniformPrefixInv_withLim {E : Ixon.Env} {t : RoleTable} {env : Env .anon}
    {lim lim' : Option Nat} (h : Decl.UniformPrefixInv.{u} E t lim env)
    (hc : Decl.UniformCoreCompanions ⟨E, env, t, lim'⟩)
    (hr : Binding.RoleResAt (Core.Ctx.stored ⟨E, env, t, lim'⟩)) :
    Decl.UniformPrefixInv.{u} E t lim' env where
  envInv := h.envInv
  unresolved := h.unresolved
  companions := hc
  loads := Binding.scopedLoadFacts_withLim h.loads hr

/-- Raise `UniformCoreCompanions` from `lim` to `lim'` given companion facts for newly in-force
roles and `PrimEqnEnv` if any equation-block role (`≥ 46`) newly enters force. -/
theorem uniformCoreCompanions_raise {E : Ixon.Env} {t : RoleTable} {env : Env .anon}
    {lim lim' : Option Nat} (h : Decl.UniformCoreCompanions ⟨E, env, t, lim⟩)
    (hnew : ∀ r, Core.Ctx.inForce ⟨E, env, t, lim'⟩ r → ¬ Core.Ctx.inForce ⟨E, env, t, lim⟩ r →
      Binding.RaiseOk env r)
    (hprim : (∃ r, 46 ≤ Ix.SpecDigest.groupOf r ∧ Core.Ctx.inForce ⟨E, env, t, lim'⟩ r ∧
      ¬ Core.Ctx.inForce ⟨E, env, t, lim⟩ r) → Core.PrimEqnEnv env) :
    Decl.UniformCoreCompanions ⟨E, env, t, lim'⟩ where
  natLit := fun h1 h2 h3 => h.natLit (Binding.old_of_basic hnew (by decide) h1)
    (Binding.old_of_basic hnew (by decide) h2) (Binding.old_of_basic hnew (by decide) h3)
  strLit := fun h1 => by
    by_cases hold : Core.Ctx.inForce ⟨E, env, t, lim⟩ .string
    · exact h.strLit hold
    · rcases hnew _ h1 hold with hc | ⟨-, hs⟩ | ⟨hm, -⟩
      · exact absurd (Binding.mem_opRoles_of_opCompanion hc) (by decide)
      · exact hs
      · exact absurd (by decide : Ix.Kernel.Role.string ∈ Binding.companionRoles) hm
  natOps := fun r hr hm => by
    by_cases hold : Core.Ctx.inForce ⟨E, env, t, lim⟩ r
    · exact h.natOps r hold hm
    · rcases hnew r hr hold with hc | ⟨he, -⟩ | ⟨-, hnb⟩
      · exact hc.2.1
      · subst he; exact absurd hm (by decide)
      · exact absurd hm hnb
  natAdd := fun h1 => by
    by_cases hold : Core.Ctx.inForce ⟨E, env, t, lim⟩ .natAdd
    · exact h.natAdd hold
    · rcases hnew _ h1 hold with hc | ⟨he, -⟩ | ⟨hm, -⟩
      · exact hc.2.2 rfl
      · exact absurd he (by decide)
      · exact absurd (by decide : Ix.Kernel.Role.natAdd ∈ Binding.companionRoles) hm
  eqStored := fun h1 => h.eqStored (Binding.old_of_basic hnew (by decide) h1)
  primEqn := fun ⟨r, hge, hf⟩ => by
    by_cases hold : Core.Ctx.inForce ⟨E, env, t, lim⟩ r
    · exact h.primEqn ⟨r, hge, hold⟩
    · exact hprim ⟨r, hge, hf, hold⟩
  quotBasis := fun h1 => h.quotBasis (Binding.old_of_basic hnew (by decide) h1)
  recMajorRecord := h.recMajorRecord
  recRulesNodupAndProj := h.recRulesNodupAndProj

/-- Raise `UniformPrefixInv` from `lim` to `lim'`. -/
theorem uniformPrefixInv_raise {E : Ixon.Env} {t : RoleTable} {env : Env .anon}
    {lim lim' : Option Nat} (h : Decl.UniformPrefixInv.{u} E t lim env)
    (hnew : ∀ r, Core.Ctx.inForce ⟨E, env, t, lim'⟩ r → ¬ Core.Ctx.inForce ⟨E, env, t, lim⟩ r →
      Binding.RaiseOk env r ∧ (Core.fabricatedRole r = true → ∀ a, t.addressOf? r = some a →
        ∃ ci, env.find? (Core.keyOf t a) = some ci))
    (hprim : (∃ r, 46 ≤ Ix.SpecDigest.groupOf r ∧ Core.Ctx.inForce ⟨E, env, t, lim'⟩ r ∧
      ¬ Core.Ctx.inForce ⟨E, env, t, lim⟩ r) → Core.PrimEqnEnv env) :
    Decl.UniformPrefixInv.{u} E t lim' env :=
  uniformPrefixInv_withLim h
    (uniformCoreCompanions_raise h.companions (fun r hf hn => (hnew r hf hn).1) hprim)
    (Binding.roleResAt_raise (Binding.roleResAt_of_loads h.loads)
      fun r a hf hn hfab ha => (hnew r hf hn).2 hfab a ha)

/-- Lower `UniformPrefixInv` monotonically to any limit whose in-force roles are a subset of the
current limit's in-force roles. -/
theorem uniformPrefixInv_mono_lim {E : Ixon.Env} {t : RoleTable} {env : Env .anon}
    {lim lim' : Option Nat} (h : Decl.UniformPrefixInv.{u} E t lim env)
    (hsub : ∀ r, Core.Ctx.inForce ⟨E, env, t, lim'⟩ r → Core.Ctx.inForce ⟨E, env, t, lim⟩ r) :
    Decl.UniformPrefixInv.{u} E t lim' env :=
  uniformPrefixInv_raise h (fun r hf hn => absurd (hsub r hf) hn)
    (fun ⟨r, _, hf, hn⟩ => absurd (hsub r hf) hn)

/-- Raise `UniformPrefixInv` from `topLim g` to `topLim (g + 1)` using `Binding.RaiseAt`. -/
theorem uniformPrefixInv_top_succ {E : Ixon.Env} {t : RoleTable} {env : Env .anon}
    {g : Nat} (hg : g < 80) (h : Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env)
    (hr : Binding.RaiseAt t env g) :
    Decl.UniformPrefixInv.{u} E t (Binding.topLim (g + 1)) env := by
  by_cases h1 : g < 33
  · rw [Binding.topLim_le33 (Nat.le_of_lt h1)] at h
    rw [Binding.topLim_le33 (show g + 1 ≤ 33 by omega)]
    refine uniformPrefixInv_raise h (fun r hf hn => ?_) (fun ⟨r, hge, hf, _⟩ => by
      have := hf.2 (g + 1) rfl; omega)
    obtain ⟨hlo, hhi⟩ := Binding.inForce_new_some hf hn
    have hgr : Ix.SpecDigest.groupOf r = g := by omega
    have hmem : r ∈ roleGroup g := by
      rw [← hgr]; simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r
    exact hr.succ h1 r hmem hf.1
  by_cases h2 : g < 40
  · rw [Binding.topLim_wfBlock (show 33 ≤ g by omega) (show g ≤ 40 by omega)] at h
    rw [Binding.topLim_wfBlock (show 33 ≤ g + 1 by omega) (show g + 1 ≤ 40 by omega)]
    exact h
  by_cases h3 : g = 40
  · subst h3
    rw [Binding.topLim_wfBlock (show 33 ≤ 40 by omega) (show 40 ≤ 40 by omega)] at h
    rw [Binding.topLim_litBlock (show 41 ≤ 40 + 1 by omega) (show 40 + 1 ≤ 45 by omega)]
    refine uniformPrefixInv_raise h (fun r hf hn => ?_) (fun ⟨r, hge, hf, _⟩ => by
      have := hf.2 41 rfl; omega)
    obtain ⟨hlo, hhi⟩ := Binding.inForce_new_some hf hn
    have hwr := Binding.wf_block hlo hhi
    have hok := hr.wf rfl r hwr hf.1
    have hsub : r ∈ RoleOps.opRoles := by
      have : ∀ x ∈ Binding.wfOpRoles, x ∈ RoleOps.opRoles := by decide
      exact this r hwr
    have hneAdd : r ≠ .natAdd := by
      have : ∀ x ∈ Binding.wfOpRoles, x ≠ .natAdd := by decide
      exact this r hwr
    refine ⟨Or.inl (Binding.opCompanion_of_storedOk hsub hok hneAdd), fun _ a ha => ?_⟩
    obtain ⟨cv, v, hint, hfind, -, -⟩ := RoleOps.natOpStoredOk_inv hok
    have hk : Core.keyOf t a = .role r := Core.keyOf_of_addressOf h.envInv.tableWf ha
    rw [hk]; exact ⟨_, hfind⟩
  by_cases h4 : g < 45
  · rw [Binding.topLim_litBlock (show 41 ≤ g by omega) (show g ≤ 45 by omega)] at h
    rw [Binding.topLim_litBlock (show 41 ≤ g + 1 by omega) (show g + 1 ≤ 45 by omega)]
    exact h
  by_cases h5 : g = 45
  · subst h5
    rw [Binding.topLim_litBlock (show 41 ≤ 45 by omega) (show 45 ≤ 45 by omega)] at h
    rw [Binding.topLim_tailBlock (show 46 ≤ 45 + 1 by omega) (show 45 + 1 ≤ 79 by omega)]
    refine uniformPrefixInv_raise h (fun r hf hn => ?_) (fun ⟨r, hge, hf, _⟩ => by
      have := hf.2 46 rfl; omega)
    obtain ⟨hlo, hhi⟩ := Binding.inForce_new_some hf hn
    have hlr := Binding.literal_block hlo hhi
    refine ⟨?_, (hr.literal rfl).2 r hlr⟩
    by_cases hs : r = .string
    · exact Or.inr (Or.inl ⟨hs, (hr.literal rfl).1⟩)
    · have hfree : ∀ x ∈ Binding.literalRoles, x ≠ .string →
          x ∉ Binding.companionRoles ∧
            (Ix.Kernel.Key.role x : KKey) ∉ Ix.Kernel.natPredName :: Ix.Kernel.Rules.natBinOpNames := by
        decide
      exact Or.inr (Or.inr (hfree r hlr hs))
  by_cases h6 : g < 79
  · rw [Binding.topLim_tailBlock (show 46 ≤ g by omega) (show g ≤ 79 by omega)] at h
    rw [Binding.topLim_tailBlock (show 46 ≤ g + 1 by omega) (show g + 1 ≤ 79 by omega)]
    exact h
  · have h7 : g = 79 := by omega
    subst h7
    rw [Binding.topLim_tailBlock (show 46 ≤ 79 by omega) (show 79 ≤ 79 by omega)] at h
    rw [Binding.topLim_none (show 80 ≤ 79 + 1 by omega)]
    refine uniformPrefixInv_raise h (fun r hf hn => ?_) (fun _ => hr.tail rfl)
    obtain ⟨hc, hb, hfab⟩ := Binding.tail_free (Binding.inForce_new_ge hf hn)
    exact ⟨Or.inr (Or.inr ⟨hc, hb⟩), fun hf' => (Bool.false_ne_true (hfab.symm.trans hf')).elim⟩

/-- Derive carried-limit `Decl.UniformPrefixInv` below `n` from `Decl.UniformPrefixInv` at
`topLim n` over every record store for `R`. -/
theorem uniformPrefixCarried_of_topLim {t : RoleTable} {n : Nat} {R : Ixon.Env} {env : Env .anon}
    (hall : AllBound t)
    (htop : ∀ E, RecordsFor R E → Decl.UniformPrefixInv.{u} E t (Binding.topLim n) env) :
    ∀ E, RecordsFor R E → ∀ lim, Binding.Carried lim → LimWithin (· < n) t lim →
      Decl.UniformPrefixInv.{u} E t lim env :=
  fun E hE _lim hcar hlim =>
    uniformPrefixInv_mono_lim (htop E hE) (fun _ hf => Binding.inForce_top hall hcar hlim hf)

/-- At `G := fun _ => True`, carried-limit `Decl.UniformPrefixInv` gives `Decl.UniformPrefixInv`
at every limit `lim : Option Nat` (via `lim = none`). -/
theorem uniformPrefixFacts_of_carried_true {t : RoleTable} {R : Ixon.Env} {env : Env .anon}
    (h : ∀ E, RecordsFor R E → ∀ lim, Binding.Carried lim → LimWithin (fun _ => True) t lim →
      Decl.UniformPrefixInv.{u} E t lim env) :
    UniformPrefixFacts.{u} t (fun _ => True) R env :=
  fun E hE _ _ =>
    uniformPrefixInv_mono_lim (h E hE none (.inl rfl) (fun _ _ _ => trivial))
      (fun _ hf => ⟨hf.1, fun _ hnone => nomatch hnone⟩)

/-! ## Section 2: Single Unified Modeled-Family Step Hook (`OrdinaryFamilyStepHook`) -/

/-- Store agreement predicate for transport of `Decl.UniformPrefixInv` across a newly installed
modeled family `(A, c)` with recursor record `(rb, crb)`: `E` holds `A`, `rb`, all their
constant addresses and used references, and all blobs of `E₀`. -/
def FamStoreHolds (E₀ E : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  Ingress.EnvDecoded E ∧
  (∀ x cx,
    (x = A ∨ x = rb ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
      UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
    recordOf E₀ x = some cx → Ix.Cert.recordAt E x = some cx) ∧
  (∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)

/-- Store-level stored-family metadata for a newly installed modeled family `(A, c)` with
recursor block `(rb, crb)` inside any `UsedClosed` store `R₁` holding `A`, `rb`, and `E₀`'s
blobs. -/
def StoredOrdinaryFamData (t : RoleTable) (R₁ : Ixon.Env) (env₂ : Env .anon)
    (A : _root_.Address) (c : Ixon.Constant) (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∃ (ms rs : Array Ixon.MutConst) (es : List Binding.FamilyFlat.FlatEntry) (off : Nat),
    Binding.FamilyOf.FamilyOfBlock R₁ A c ms rb crb rs
      (es.map Binding.FamilyFlat.FlatEntry.addr) ∧
    Binding.FamilyFlat.RecordFlat t R₁ rb crb rs es ∧
    Binding.FamilyFlat.BlockDerivedFlat t R₁ A off es ∧
    Binding.FamilyRecon.RFormS t R₁ A rb ∧
    StoredOrdinaryFamilyRecs t R₁ env₂ A c rb crb

/-- **Single modeled-family step hook** shared by BOTH the binding-group closure fold and the
typing fold. Receives the full prefix-threaded invariant `OrdinaryStepInv` (providing
`Core.ScopedCoreFacts (Core.Ctx.stored ⟨Ec, env, t, lim⟩)` for Stage 1), the authenticated
`OrdinaryGateAt` and `CheckFamilyCallAt` observations, `OrdinaryFamRecRecord`, `StepStore`,
`CanonicalHashCoverage`, coverage, and freshness; produces a clean `BlockRouteJ rulesJ`
installation preserving `Decl.UniformPrefixInv` across every store holding the family and
delivering `Reads`/`StoredAs` and `StoredOrdinaryFamData`. -/
def OrdinaryFamilyStepHook : Prop :=
  ∀ {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {lim : Option Nat}
    {E₀ Ec : Ixon.Env} {A rb : _root_.Address} {c crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {Reg : NativeFam .anon → Prop} {env : Env .anon},
    t.check = .ok () →
    Bounded calls →
    CallObservedIn calls →
    FamCallsModeled calls →
    LoadedReads.RunStore calls E₀ →
    LoadedReads.HashedRecordsStored calls E₀ →
    StepStore calls t E₀ Ec →
    Ingress.CanonicalHashCoverage Ec calls →
    OrdinaryGateAt calls t E₀ A rb →
    OrdinaryFamRecRecord E₀ rb crb rs →
    CheckFamilyCallAt calls bAddr t E₀ lim A rb →
    recordOf E₀ A = some c →
    InLogic c →
    UnitKind c →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x)) →
    (∀ x, ConstAddrOf rb crb x → Decl.KeyFree (keyOf t x)) →
    ∃ (new block : List (ConstantInfo .anon)) (nP : Nat),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ ci ∈ block, Decl.NonAuxKey ci.name) ∧
      Ix.Kernel.basisPinHit block = none ∧
      BlockRouteJ rulesJ env block nP ⟨new ++ env.consts⟩ ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new,
        (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s) ∧
      (∀ R₁, UsedClosed R₁ → GroupStoreLe R₁ E₀ →
        recordOf R₁ A = some c → recordOf R₁ rb = some crb →
        (∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b) →
        StoredOrdinaryFamData t R₁ ⟨new ++ env.consts⟩ A c rb crb) ∧
      (∀ E lim', FamStoreHolds E₀ E A c rb crb →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩)

/-- Store agreement predicate for a single unit `(A, c)` (plain or twin). -/
def UnitStoreHolds (Ec E₀ E : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant) : Prop :=
  Ingress.EnvDecoded E ∧
  (∀ x cx, (x = A ∨ ConstAddrOf A c x ∨ UsedRef E₀ A x) →
    Ix.Cert.recordAt Ec x = some cx → Ix.Cert.recordAt E x = some cx) ∧
  (∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)

/-- Twin-slot observation hook matching `OrdinaryGraphsClosure.ordinaryTwinStep_uncond`:
supplies `ScopedTwinSlotBridge`, `hmajBind`, and store-polymorphic `Decl.UniformPrefixInv`
preservation for a twin recursor block `(A, c)` with canonical `(rb, crb)` stored in `env`. -/
def OrdinaryTwinSlotsHook : Prop :=
  ∀ {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {lim : Option Nat}
    {E₀ Ec : Ixon.Env} {B A rb : _root_.Address} {c crb : Ixon.Constant}
    {Reg : NativeFam .anon → Prop} {env : Env .anon},
    t.check = .ok () →
    Bounded calls →
    CallObservedIn calls →
    LoadedReads.RunStore calls E₀ →
    LoadedReads.HashedRecordsStored calls E₀ →
    StepStore calls t E₀ Ec →
    OrdinaryIndBlock E₀ B →
    CheckFamilyCallAt calls bAddr t E₀ lim B A →
    recordOf E₀ A = some c →
    InLogic c →
    recordOf Ec rb = some crb →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x)) →
    let cS := Core.Ctx.stored ⟨Ec, env, t, lim⟩
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F) (ws : List (TwinRecPart .anon)),
      Core.RCRep cS.t cS.lim hStart rc ∧
      ws ≠ [] ∧
      ((twinRecs ws).map (·.name)).Nodup ∧
      (∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
        ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
          ScopedTwinSlotBridge cS calls rc block recBlock originals flat own family count np bnl off
            hStart hEnd t E₀ A c ws j w slotAddr rnl tyA ∧
          ∃ (npN nmotN nminN niN : Nat) (tyM expectedM auxM argsM levelsM : SV)
            (hM hM' : Heap F),
            ScopedMajorFacts calls tyM (.field (npN : F)) (.field (nmotN : F)) (.field (nminN : F))
              (.field (niN : F)) expectedM auxM argsM levelsM hM hM' ∧
            w.rP = npN + nmotN + nminN ∧
            w.mI = npN + nmotN + nminN + niN ∧
            npN + nmotN + nminN + niN < 549755813888 ∧
            cS.tmk 0 Core.FireAux.Γ₀ 0 hM (Core.posOf w.cvW.levelParams tyA) tyM) ∧
      (∀ x, ConstAddrOf A c x →
        ∃ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w ∧ w.cvW.name = keyOf t x) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨twinRecs ws ++ env.consts⟩)

/-- The roles whose groups introduce a field of `Binding.Shapes`. -/
def shapeRolesTop : List Ix.Kernel.Role :=
  [.bool, .char, .string, .list, .charOfNat, .stringOfList, .iff, .nonempty]

/-- Whether group `g` holds a shape role (`{6, 16, 17, 41..45}`) or an equation-block role
(`46 ≤ g < 80`). Non-shape groups widen `Binding.Shapes` unconditionally via `shapes_widen_top`. -/
def ShapeGroupTop (g : Nat) : Prop :=
  (∃ X ∈ shapeRolesTop, Ix.SpecDigest.groupOf X = g) ∨ (46 ≤ g ∧ g < 80)

/-- Non-shape groups widen `Binding.Shapes (· < g)` to `Binding.Shapes (· < g + 1)` unconditionally. -/
theorem shapes_widen_top {g : Nat} {env : Env .anon} (hs : Binding.Shapes (· < g) env)
    (hno : ¬ ShapeGroupTop g) : Binding.Shapes (· < g + 1) env := by
  have below : ∀ X ∈ shapeRolesTop, Ix.SpecDigest.groupOf X < g + 1 →
      Ix.SpecDigest.groupOf X < g := by
    intro X hX hor
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hor) with h | h
    · exact h
    · exact absurd (Or.inl ⟨X, hX, h⟩) hno
  exact
    { bool := fun h => hs.bool (below .bool (by decide) h)
      char := fun h => hs.char (below .char (by decide) h)
      string := fun h => hs.string (below .string (by decide) h)
      list := fun h => hs.list (below .list (by decide) h)
      charOfNat := fun h => hs.charOfNat (below .charOfNat (by decide) h)
      stringOfList := fun h => hs.stringOfList (below .stringOfList (by decide) h)
      iff := fun h => hs.iff (below .iff (by decide) h)
      nonempty := fun h => hs.nonempty (below .nonempty (by decide) h)
      eqns := fun r h46 h => by
        have hlt80 := RoleVal.groupOf_lt_80 r
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (show Ix.SpecDigest.groupOf r < g + 1 from h))
          with hlt | heq
        · exact hs.eqns r h46 hlt
        · exact absurd (Or.inr ⟨by omega, by omega⟩) hno }

/-- `Binding.Shapes` is monotone along any `EnvExt`. -/
theorem shapes_mono_top {G : Nat → Prop} {env env' : Env .anon} (hext : EnvExt env env')
    (h : Binding.Shapes G env) : Binding.Shapes G env' where
  bool hg :=
    let ⟨hbp, hbc, hbt⟩ := h.bool hg
    ⟨by
      obtain ⟨ci, hci, h1, h2⟩ := hbp
      exact ⟨ci, hext.find hci, h1, h2⟩,
     ⟨by
      obtain ⟨ci, hci, hlp⟩ := hbc.1
      exact ⟨ci, hext.find hci, hlp⟩,
      by
      obtain ⟨ci, hci, hlp⟩ := hbc.2
      exact ⟨ci, hext.find hci, hlp⟩⟩,
     hbt.mono hext⟩
  char hg := hext.opt_mono (h.char hg) rfl
  string hg := hext.opt_mono (h.string hg) rfl
  list hg :=
    let ⟨h1, h2, h3⟩ := h.list hg
    ⟨hext.opt_mono h1 rfl, hext.opt_mono h2 rfl, hext.opt_mono h3 rfl⟩
  charOfNat hg := hext.opt_mono (h.charOfNat hg) rfl
  stringOfList hg := hext.opt_mono (h.stringOfList hg) rfl
  iff hg := by
    intro cvA hnm hm
    have h0 := h.iff hg cvA hnm hm
    simp only [Ix.Kernel.stdAxiomOk, hnm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
    refine ⟨⟨⟨⟨hext.find h0.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, h0.2⟩
    · rcases hf : env.find? Ix.Kernel.iffName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.1.1.2
    · rcases hf : env.find? Ix.Kernel.iffIntroName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.1.2
    · rcases hf : env.find? Ix.Kernel.iffRecName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.2
  nonempty hg := by
    intro cvA hnm hm
    have h0 := h.nonempty hg cvA hnm hm
    have hne : (Ix.Kernel.choiceName : KKey) ≠ Ix.Kernel.propextName := by decide
    simp only [Ix.Kernel.stdAxiomOk, hnm, hne, ↓reduceIte, Bool.and_eq_true] at h0 ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h0.2⟩
    · rcases hf : env.find? Ix.Kernel.nonemptyName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.1.1
    · rcases hf : env.find? Ix.Kernel.nonemptyIntroName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.1.2
    · rcases hf : env.find? Ix.Kernel.nonemptyRecName with _ | ci
      · simp [hf] at h0
      · rw [hext.find hf]; rw [hf] at h0; exact h0.1.2
  eqns r h46 hg := (h.eqns r h46 hg).weaken hext

/-- Stored-shape hook at shape groups (`ShapeGroupTop g`) after group `g`'s closure fold. -/
def OrdinaryGroupShapesHook : Prop :=
  ∀ {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {g : Nat} {env₀ env₁ : Env .anon},
    OrdinaryBindingRun' calls bAddr t E₀ Rs →
    6 ≤ g → g < 80 → ShapeGroupTop g →
    TableShape.{u} t (· < g) (Rs g) env₀ →
    OrdinaryPrefixFacts.{u} t (· < g) (Rs g) env₀ →
    ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁ →
    EnvExt env₀ env₁ →
    (∀ E, RecordsFor (closureStoreOf t g (Rs g) (Rs (g + 1))) E →
      Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₁) →
    Binding.Shapes (· < g + 1) env₁

/-- `Binding.Shapes` at every group `6 ≤ g < 80`: widens unconditionally on non-shape groups
and invokes `OrdinaryGroupShapesHook` only on shape groups. -/
theorem groupShapes_succ_of_hook (hShapes : OrdinaryGroupShapesHook.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {g : Nat} {env₀ env₁ : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hg6 : 6 ≤ g) (hg : g < 80)
    (hshape : TableShape.{u} t (· < g) (Rs g) env₀)
    (hpf : OrdinaryPrefixFacts.{u} t (· < g) (Rs g) env₀)
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁)
    (hext : EnvExt env₀ env₁)
    (hUp₁ : ∀ E, RecordsFor (closureStoreOf t g (Rs g) (Rs (g + 1))) E →
      Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₁) :
    Binding.Shapes (· < g + 1) env₁ := by
  by_cases hsg : ShapeGroupTop g
  · exact hShapes hrun hg6 hg hsg hshape hpf hclos hext hUp₁
  · exact shapes_widen_top (shapes_mono_top hext hpf.shapes) hsg

/-- Narrow 1-member native inductive block prefix-step hook (Route 1 telescope-former
`DeclNativeBlockNoRecRunJ` and Route 2 alias-former `DeclNativeNoRecRunJ` / `AliasInstallOut`):
supplies `new`, extended registry `Reg'`, `UniformEnvInvReg`, `NativeCapsRegComplete`,
`HashKeyed`, `Reads`/`StoredAs`, `UniformNativeReg` extension (including `FormerOpenTraceAt` for
alias formers and `nativeBlockCaps` compatibility), and store-polymorphic `Decl.UniformPrefixInv`
preservation. -/
def OrdinaryNativeBlockHook : Prop :=
  ∀ {calls : List (Call F)} {bAddr A : _root_.Address} {t : RoleTable} {E₀ Ec : Ixon.Env}
    {lim : Option Nat} {c : Ixon.Constant} {ind : Ixon.Inductive}
    {Reg : NativeFam .anon → Prop} {env : Env .anon},
    t.check = .ok () →
    LoadedReads.RunStore calls E₀ →
    StepStore calls t E₀ Ec →
    BlockUnitRecord E₀ A c ind →
    Claim.MemberCheckedLimAt calls bAddr t A #[.indc ind] 0 lim →
    NativeRouteAt calls A →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    Decl.UsedRefsStored t env c →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x)) →
    Ingress.CanonicalHashCoverage Ec calls →
    ∃ (new : List (ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      UniformEnvInvReg.{u} t Reg' ⟨new ++ env.consts⟩ ∧
      NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg' ∧
      HashKeyed t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg') ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩)

/-- Complete set of upstream hooks parameterizing top-level `Ordinary` assembly:
- `famStep`: modeled inductive family block installation (Stages 1–4);
- `twinSlots`: twin recursor slot extraction (`ScopedTwinSlotBridge` + `hmajBind`);
- `nativeBlk`: 1-member native inductive block prefix-step extension (Route 1 & Route 2);
- `groupShapes`: `Binding.Shapes` at shape groups (`{6, 16, 17, 41..45}` and `46..79`). -/
structure OrdinaryAssemblyHooks : Prop where
  famStep : OrdinaryFamilyStepHook.{u}
  twinSlots : OrdinaryTwinSlotsHook.{u}
  nativeBlk : OrdinaryNativeBlockHook.{u}
  groupShapes : OrdinaryGroupShapesHook.{u}

/-- A `BlockRouteJ rulesJ` installation preserves `UniformEnvInvReg` with the same registry `Reg`. -/
theorem uniformEnvInvReg_of_blockRoute {t : RoleTable} {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : UniformEnvInvReg.{u} t Reg env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hunpinned : Ix.Kernel.basisPinHit block = none)
    (hstep : BlockRouteJ rulesJ env block nP env₂)
    (hnd₂ : (env₂.consts.map (·.name)).Nodup) :
    UniformEnvInvReg.{u} t Reg env₂ where
  uniformReg := fun V _ => (h.uniformReg V).install hnames hunpinned hstep
  storeInv := h.storeInv.install hnames hunpinned hstep
  clean := h.clean.install hnames hstep
  nodup := hnd₂
  tableWf := h.tableWf
  etaExtra := h.etaExtra.of_blockRouteJ hstep
  auxSynced := auxRootSynced_of_blockRouteJ h.auxSynced hnames hstep
  lvClauses := ⟨thmLevels_blockRouteJ h.lvClauses.1 hstep,
    storeArR_blockRouteJ h.storeInv.store h.lvClauses.2 hstep⟩

private theorem find?_append_none_left {env : Env .anon} {new : List (ConstantInfo .anon)}
    {k : KKey} {ci : ConstantInfo .anon} (h : (⟨new ++ env.consts⟩ : Env .anon).find? k = some ci)
    (hnone : env.find? k = none) : ci ∈ new := by
  rcases Typing.find?_append_cases new h with hm | hold
  · exact hm
  · rw [hnone] at hold; exact nomatch hold

/-- `OrdinaryFamilyStepHook` preserves `UniformNativeReg` with the same registry `Reg` on any
store `E` where `A` is routed as modeled (so `¬ NativeAt E A`). -/
theorem uniformNativeReg_of_familyStep {t : RoleTable} {E₀ E : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {Reg : NativeFam .anon → Prop} {env : Env .anon} {new block : List (ConstantInfo .anon)}
    {nP : Nat}
    (ht : t.check = .ok ())
    (hR : OrdinaryFamRecRecord E₀ rb crb rs)
    (hA_rec : recordOf E₀ A = some c)
    (hA_members : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hA_notNative : ¬ NativeAt E A)
    (hholds : FamStoreHolds E₀ E A c rb crb)
    (hreg : UniformNativeReg t E env Reg)
    (hstep : BlockRouteJ rulesJ env block nP ⟨new ++ env.consts⟩)
    (hnames : ∀ ci ∈ new,
      (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
      ∃ k s, ci.name = .aux k s) :
    UniformNativeReg t E ⟨new ++ env.consts⟩ Reg := by
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  refine uniformNativeReg_of_noNewNativeInd hreg (blockRouteJ_envExt hstep)
    fun P ip cv caps hf₂ hf₁ _ hcm hnat => ?_
  have hmem : ConstantInfo.indInfo cv caps ∈ new := find?_append_none_left hf₂ hf₁
  have hnm : cv.name = keyOf t P := Env.find?_name hf₂
  obtain ⟨cm, hcmE, hinfo⟩ := hcm
  rcases hnames _ hmem with ⟨x, hxA | hxRb, hciNm⟩ | ⟨k, s, hciNm⟩
  · have hxP : x = P := Core.keyOf_inj htwf (hciNm.symm.trans hnm)
    subst hxP
    rcases hxA with ⟨rfl, hst⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · have hcm₀ := hholds.2.1 x c (Or.inl rfl) hA_rec
      rw [hcm₀] at hcmE
      obtain rfl := Option.some.inj hcmE
      rcases hst with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hinfo; cases hinfo)
    · obtain ⟨hmemA, hctorA⟩ := hA_members ms hms i m hm
      rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
      · have hcm₀ := hholds.2.1 _ _
          (Or.inr (Or.inr (Or.inl (Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩)))) hmemA
        rw [hcm₀] at hcmE
        obtain rfl := Option.some.inj hcmE
        cases m with
        | indc ind =>
          have hip : ip = ⟨i.toUInt64, A⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
          rw [hip] at hnat
          exact hA_notNative hnat
        | defn d => cases hinfo
        | recr rc => cases hinfo
      · have hcm₀ := hholds.2.1 _ _
          (Or.inr (Or.inr (Or.inl (Or.inr ⟨ms, i, .indc ind, hms, hm,
            Or.inr ⟨ind, j, rfl, hj, rfl⟩⟩)))) (hctorA ind j rfl hj)
        rw [hcm₀] at hcmE
        obtain rfl := Option.some.inj hcmE
        cases hinfo
  · have hxP : x = P := Core.keyOf_inj htwf (hciNm.symm.trans hnm)
    subst hxP
    rcases hxRb with ⟨_, hst⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · exact standalone_not_block hst ⟨rs, hR.muts⟩
    · have hrs : rs = ms := Ixon.ConstantInfo.muts.inj (hR.muts.symm.trans hms)
      subst hrs
      obtain ⟨rc, rfl⟩ := hR.recs m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
      rcases hxm with rfl | ⟨_, _, hc, -⟩
      · have hcm₀ := hholds.2.1 _ _
          (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rs, i, .recr rc, hR.muts, hm, Or.inl rfl⟩)))))
          (hR.members i (.recr rc) hm)
        rw [hcm₀] at hcmE
        obtain rfl := Option.some.inj hcmE
        cases hinfo
      · cases hc
  · exact keyOf_nonAux t P k s (hnm.symm.trans hciNm)

/-! ## Section 3: Registry-Explicit Step Preservation & Unconditional Plain-Unit Prefix Steps -/

/-- Preserves `UniformEnvInvReg` across a single non-auxiliary `DeclRunJ rulesJ` step. -/
theorem uniformEnvInvReg_of_plainStep {t : RoleTable} {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {d : Declaration .anon}
    (h : UniformEnvInvReg.{u} t Reg env)
    (hna : Decl.DeclNonAux d)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂)
    (hnd₂ : (env₂.consts.map (·.name)).Nodup) :
    UniformEnvInvReg.{u} t Reg env₂ where
  uniformReg := fun V _ => (h.uniformReg V).step hna hrun
  storeInv := h.storeInv.step hna hrun
  clean := (h.storeInv.step hna hrun).clean
  nodup := hnd₂
  tableWf := h.tableWf
  etaExtra := h.etaExtra.of_declRunJ hrun
  auxSynced := auxRootSynced_of_declRunJ h.auxSynced hna hrun
  lvClauses := ⟨thmLevels_declRunJU h.lvClauses.1 hrun,
    storeArR_declRunJU h.storeInv.store h.lvClauses.2 hrun⟩

/-- Preserves `UniformEnvInvReg` across a multi-declaration `DeclsRunJ rulesJ` fold. -/
theorem uniformEnvInvReg_of_declsRun {t : RoleTable} {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {ds : List (Declaration .anon)}
    (h : UniformEnvInvReg.{u} t Reg env)
    (hna : ∀ d ∈ ds, Decl.DeclNonAux d)
    (hrun : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env₂)
    (hnd₂ : (env₂.consts.map (·.name)).Nodup) :
    UniformEnvInvReg.{u} t Reg env₂ where
  uniformReg := fun V _ => (h.uniformReg V).fold hna hrun
  storeInv := h.storeInv.fold hna hrun
  clean := (h.storeInv.fold hna hrun).clean
  nodup := hnd₂
  tableWf := h.tableWf
  etaExtra := h.etaExtra.of_declsRunJ hrun
  auxSynced := auxRootSynced_of_declsRunJ h.auxSynced hna hrun
  lvClauses := ⟨thmLevels_declsRunJU hrun h.lvClauses.1,
    storeArR_declsRunJU hrun h.storeInv.store h.lvClauses.2⟩

/-- Preserves `UniformEnvInvReg` across a clean `DeclRecTwinRunJ rulesJ` step. -/
theorem uniformEnvInvReg_of_twinRun {t : RoleTable} {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)}
    (h : UniformEnvInvReg.{u} t Reg env)
    (hnames : ∀ ci ∈ blk, Decl.NonAuxKey ci.name)
    (hrun : DeclRecTwinRunJ rulesJ env blk env₂)
    (hnd₂ : (env₂.consts.map (·.name)).Nodup) :
    UniformEnvInvReg.{u} t Reg env₂ where
  uniformReg := fun V _ => (h.uniformReg V).installTwin hnames hrun
  storeInv := h.storeInv.installTwin hnames hrun
  clean := h.clean.installTwin hnames hrun
  nodup := hnd₂
  tableWf := h.tableWf
  etaExtra := h.etaExtra.of_declRecTwinRunJ hrun
  auxSynced := auxRootSynced_of_declRecTwinRunJ h.auxSynced hnames hrun
  lvClauses := ⟨thmLevels_twinRunJ h.lvClauses.1 hrun,
    storeArR_twinRunJ h.lvClauses.2 hrun⟩

private theorem nodup_append_fresh_top {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hndNew : (new.map (·.name)).Nodup) (hndEnv : (env.consts.map (·.name)).Nodup)
    (hfresh : ∀ ci ∈ new, env.find? ci.name = none) :
    ((new ++ env.consts).map (·.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hndNew, hndEnv, fun k hkNew k' hkEnv hEq => ?_⟩
  subst hEq
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hkNew
  obtain ⟨ci', hci', hname'⟩ := List.mem_map.mp hkEnv
  have hsome : (env.find? ci.name).isSome = true := by
    unfold Env.find?
    exact List.find?_isSome.mpr ⟨ci', hci', by simpa using hname'⟩
  rw [hfresh ci hci] at hsome
  cases hsome

private theorem nodup_cons_fresh_top {env : Env .anon} {cn : ConstantInfo .anon}
    (hndEnv : (env.consts.map (·.name)).Nodup) (hfresh : env.find? cn.name = none) :
    ((cn :: env.consts).map (·.name)).Nodup :=
  nodup_append_fresh_top (new := [cn]) (List.nodup_singleton _) hndEnv
    fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfresh

/-- **Unconditional prefix-threaded step for a standalone value unit** (definition, theorem, or
opaque): produces `cn`, preserves `UniformEnvInvReg`, `NativeCapsRegComplete`, `HashKeyed`,
`UniformNativeReg`, and store-polymorphic `Decl.UniformPrefixInv` across every store holding
`(A, c)` and `E₀`'s blobs. -/
theorem plainValue_prefixStep {calls : List (Call F)} {bAddr A : _root_.Address}
    {t : RoleTable} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition} {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (ht : t.check = .ok ())
    (hS : LoadedReads.RunStore calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hc : recordOf E₀ A = some c) (hinfo : c.info = .defn d) (hlog : InLogic c)
    (hchk : Claim.CheckedLimAt calls bAddr t A lim)
    (hkeyA : Decl.KeyFree (keyOf t A))
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfreshA : env.find? (keyOf t A) = none) :
    ∃ (cn ci₀ : ConstantInfo .anon),
      cn.name = keyOf t A ∧
      env.find? cn.name = none ∧
      EnvExt env ⟨cn :: env.consts⟩ ∧
      Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
      UniformEnvInvReg.{u} t Reg ⟨cn :: env.consts⟩ ∧
      NativeCapsRegComplete ⟨cn :: env.consts⟩ Reg ∧
      HashKeyed t ⟨cn :: env.consts⟩ ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨cn :: env.consts⟩ Reg) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨cn :: env.consts⟩) := by
  obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, hreload⟩ :=
    valueInstall_uniform ht hS hst hc hinfo hlog hchk hkeyA
      hstepInv.prefixInv.scopedCoreFacts hstored hfreshA
  obtain ⟨decl, hna, hrun⟩ :=
    valueConst_declRunJ_to_blockRoute_pt hname hfreshA hval hreads hsto
      (hrunAll (IndRoutesJ rulesJ env))
  have hfreshCn : env.find? cn.name = none := by rw [hname]; exact hfreshA
  have hnt : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T := fun T => by
    rw [hname]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t _)
  have hind : ∀ cv caps, cn ≠ .indInfo cv caps := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
  have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ h <;> cases h
  have hrecC : ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ _ h <;> cases h
  have hprojC : ∀ tbl, cn ≠ .projInfo tbl := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ h <;> cases h
  have hext : EnvExt env ⟨cn :: env.consts⟩ := EnvExt.cons hfreshCn (fun _ => hnt _)
  have hnd₂ : ((cn :: env.consts).map (·.name)).Nodup :=
    nodup_cons_fresh_top hstepInv.envInvReg.nodup hfreshCn
  refine ⟨cn, ci₀, hname, hfreshCn, hext, hreads, hsto,
    uniformEnvInvReg_of_plainStep hstepInv.envInvReg hna hrun hnd₂,
    hstepInv.capsComp.of_declRunJ hrun,
    hashKeyed_cons ht hstepInv.hashKeyed (Or.inl ⟨A, hname, address_size_of_record hS hc⟩),
    fun E hregE => uniformNativeReg_of_noNewInd hregE hext (NewSat.cons hind),
    fun E lim' hH hUpE => ?_⟩
  have hcE : recordOf E A = some c :=
    (recordOf_eq_recordAt_of_decoded hH.1 A).trans (hH.2.1 A c (Or.inl rfl) (hst.runRecord A c hc))
  exact hUpE.cons_value (a₀ := A)
    (hname.trans (LoadedReads.keyOf_eq t _).symm) hfreshCn hnt hind hctor hrecC hprojC hna hrun
    (hreload E hcE hH.2.2)

/-- **Unconditional prefix-threaded step for a definition block** (`c.info = .muts ms` with all
members definitions): folds `memberInstall_uniform` member-by-member, preserving
`UniformEnvInvReg`, `NativeCapsRegComplete`, `HashKeyed`, `UniformNativeReg`, and
store-polymorphic `Decl.UniformPrefixInv`. -/
theorem plainDefnBlock_prefixStep {calls : List (Call F)} {bAddr A : _root_.Address}
    {t : RoleTable} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (ht : t.check = .ok ())
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hc : recordOf E₀ A = some c) (hmuts : c.info = .muts ms) (hlog : InLogic c)
    (hdefs : ∀ (i : Nat) (m : Ixon.MutConst), ms[i]? = some m → ∃ d : Ixon.Definition, m = Ixon.MutConst.defn d)
    (hchk : ∀ i, i < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms i lim)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x))
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) :
    ∃ (new : List (ConstantInfo .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      UniformEnvInvReg.{u} t Reg ⟨new ++ env.consts⟩ ∧
      NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg ∧
      HashKeyed t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, ∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩) := by
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  have hbound : Bounded calls := (hst.good env none).2
  have hrecB : Ix.Cert.recordAt E₀ A = some c := (hS.recordOf_eq_recordAt A).symm.trans hc
  have hmem : ∀ i mi, ms[i]? = some mi → i < UInt64.size ∧
      Ix.Cert.recordAt E₀ (memberAddr A i mi) = some (memberProjection A i mi) :=
    fun i mi h => LoadedReads.memberCheckedLimAt_record hbound hS hcov
      (hchk i (Array.getElem?_eq_some_iff.mp h).1) h
  have hkeyM : ∀ i mi, ms[i]? = some mi → Decl.KeyFree (keyOf t (memberAddr A i mi)) :=
    fun i mi h => hkeys _ (Or.inr ⟨ms, i, mi, hmuts, h, Or.inl rfl⟩)
  have hfreshM : ∀ i mi, ms[i]? = some mi → env.find? (keyOf t (memberAddr A i mi)) = none :=
    fun i mi h => hfresh _ (Or.inr ⟨ms, i, mi, hmuts, h, Or.inl rfl⟩)
  have hdistinct : ∀ i j mi mj, ms[i]? = some mi → ms[j]? = some mj →
      keyOf t (memberAddr A i mi) = keyOf t (memberAddr A j mj) → i = j := by
    intro i j mi mj hi hj hk
    obtain ⟨di, rfl⟩ := hdefs i mi hi
    obtain ⟨dj, rfl⟩ := hdefs j mj hj
    obtain ⟨hi64, hri⟩ := hmem i _ hi
    obtain ⟨hj64, hrj⟩ := hmem j _ hj
    exact memberAddr_inj hi64 hj64 hri hrj (keyOf_inj hroles hk)
  have hfold : ∀ m, m ≤ ms.size →
      ∃ (acc : List (ConstantInfo .anon)),
        (acc.map (·.name)).Nodup ∧
        (∀ ci ∈ acc, env.find? ci.name = none) ∧
        EnvExt env ⟨acc ++ env.consts⟩ ∧
        UniformEnvInvReg.{u} t Reg ⟨acc ++ env.consts⟩ ∧
        NativeCapsRegComplete ⟨acc ++ env.consts⟩ Reg ∧
        HashKeyed t ⟨acc ++ env.consts⟩ ∧
        Decl.UniformPrefixInv.{u} Ec t lim ⟨acc ++ env.consts⟩ ∧
        (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨acc ++ env.consts⟩ Reg) ∧
        (∀ E lim', UnitStoreHolds Ec E₀ E A c →
          Decl.UniformPrefixInv.{u} E t lim' env →
          Decl.UniformPrefixInv.{u} E t lim' ⟨acc ++ env.consts⟩) ∧
        (∀ i mi, i < m → ms[i]? = some mi →
          ∃ ci ∈ acc, ∃ ci₀, ci.name = keyOf t (memberAddr A i mi) ∧
            Reads t E₀ (memberAddr A i mi) ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ acc, ∃ i mi, i < m ∧ ms[i]? = some mi ∧ ci.name = keyOf t (memberAddr A i mi)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), EnvExt.refl env,
        hstepInv.envInvReg, hstepInv.capsComp, hstepInv.hashKeyed, hstepInv.prefixInv,
        (fun _ h => h), (fun _ _ _ h => h),
        (fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)), (fun _ h => nomatch h)⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, hndAcc, hfrAcc, hextAcc, hregAcc, hcompAcc, hhkAcc, hUpAcc, hnatAcc,
        hUpAllAcc, hdoneAcc, hnamedAcc⟩ := ih (by omega)
      have hlt : m < ms.size := by omega
      obtain ⟨mi, hmi⟩ : ∃ mi, ms[m]? = some mi := ⟨ms[m], Array.getElem?_eq_getElem hlt⟩
      obtain ⟨d, rfl⟩ := hdefs m mi hmi
      have hnotacc : ∀ ci ∈ acc, ci.name ≠ keyOf t (memberAddr A m (.defn d)) := by
        intro ci hci he
        obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci
        have hieq := hdistinct i m mj (.defn d) hmj hmi (hn.symm.trans he)
        omega
      have hfreshCur : (⟨acc ++ env.consts⟩ : Env .anon).find?
          (keyOf t (memberAddr A m (.defn d))) = none := by
        apply find_none_of_not_storedAt
        rintro ⟨ci, hci, hn⟩
        rcases List.mem_append.mp hci with hca | hce
        · exact hnotacc ci hca hn
        · have hs := find_isSome_of_storedAt (t := t) (env := env)
            (x := memberAddr A m (.defn d)) ⟨ci, hce, hn⟩
          rw [hfreshM m _ hmi] at hs; simp at hs
      obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, hreload⟩ :=
        memberInstall_uniform ht hS hcov hst hrecB hmuts hlog hmi (hchk m hlt) (hkeyM m _ hmi)
          hUpAcc.scopedCoreFacts (usedRefsStored_append hstored acc) hfreshCur
      obtain ⟨decl, hnaDecl, hrunDecl⟩ :=
        valueConst_declRunJ_to_blockRoute_pt hname hfreshCur hval hreads hsto
          (hrunAll (IndRoutesJ rulesJ ⟨acc ++ env.consts⟩))
      have hfreshCn : (⟨acc ++ env.consts⟩ : Env .anon).find? cn.name = none := by
        rw [hname]; exact hfreshCur
      have hnt : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T := fun T => by
        rw [hname]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      have hind : ∀ cv caps, cn ≠ .indInfo cv caps := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
      have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ h <;> cases h
      have hrecC : ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ _ h <;> cases h
      have hprojC : ∀ tbl, cn ≠ .projInfo tbl := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ h <;> cases h
      have hextStep : EnvExt ⟨acc ++ env.consts⟩ ⟨(cn :: acc) ++ env.consts⟩ :=
        EnvExt.cons hfreshCn (fun _ => hnt _)
      have hndNext : (((cn :: acc) ++ env.consts).map (·.name)).Nodup :=
        nodup_cons_fresh_top hregAcc.nodup hfreshCn
      have hproj₀ : recordOf E₀ (memberAddr A m (.defn d)) = some (memberProjection A m (.defn d)) :=
        hS.recordOf_of_recordAt (hmem m _ hmi).2
      have hcaM : ConstAddrOf A c (memberAddr A m (.defn d)) :=
        Or.inr ⟨ms, m, .defn d, hmuts, hmi, Or.inl rfl⟩
      refine ⟨cn :: acc, ?_, ?_, hextAcc.trans hextStep,
        uniformEnvInvReg_of_plainStep hregAcc hnaDecl hrunDecl hndNext,
        hcompAcc.of_declRunJ hrunDecl,
        hashKeyed_cons ht hhkAcc (Or.inl ⟨memberAddr A m (.defn d), hname,
          address_size_of_record hS hproj₀⟩),
        hUpAcc.cons_value (a₀ := memberAddr A m (.defn d))
          (hname.trans (LoadedReads.keyOf_eq t _).symm) hfreshCn hnt hind hctor hrecC hprojC
          hnaDecl hrunDecl (hreload Ec (hst.held hproj₀) (hst.held hc) hst.runBlob),
        fun E hregE => uniformNativeReg_of_noNewInd (hnatAcc E hregE) hextStep (NewSat.cons hind),
        fun E lim' hH hUpE => ?_,
        ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmemn => ?_, hndAcc⟩
        obtain ⟨ci, hci, he⟩ := List.mem_map.mp hmemn
        exact hnotacc ci hci (he.trans hname)
      · intro ci hci
        rcases List.mem_cons.mp hci with rfl | hci'
        · rw [hname]; exact hfreshM m _ hmi
        · exact hfrAcc ci hci'
      · have hUpMid := hUpAllAcc E lim' hH hUpE
        have hprojE : recordOf E (memberAddr A m (.defn d)) =
            some (memberProjection A m (.defn d)) :=
          (recordOf_eq_recordAt_of_decoded hH.1 _).trans
            (hH.2.1 _ _ (Or.inr (Or.inl hcaM)) (hst.runRecord _ _ hproj₀))
        have hcE : recordOf E A = some c :=
          (recordOf_eq_recordAt_of_decoded hH.1 A).trans
            (hH.2.1 A c (Or.inl rfl) (hst.runRecord A c hc))
        exact hUpMid.cons_value (a₀ := memberAddr A m (.defn d))
          (hname.trans (LoadedReads.keyOf_eq t _).symm) hfreshCn hnt hind hctor hrecC hprojC
          hnaDecl hrunDecl (hreload E hprojE hcE hH.2.2)
      · intro i mj hi hmj
        by_cases hi' : i < m
        · obtain ⟨ci, hci, ci₀', h1, h2, h3⟩ := hdoneAcc i mj hi' hmj
          exact ⟨ci, List.mem_cons_of_mem _ hci, ci₀', h1, h2, h3⟩
        · have hieq : i = m := by omega
          rw [hieq] at hmj; rw [hmi] at hmj
          rw [hieq, ← Option.some.inj hmj]
          exact ⟨cn, List.mem_cons_self, ci₀, hname, hreads, hsto⟩
      · intro ci hci
        rcases List.mem_cons.mp hci with rfl | hci'
        · exact ⟨m, _, Nat.lt_succ_self m, hmi, hname⟩
        · obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci'
          exact ⟨i, mj, Nat.lt_succ_of_lt hi, hmj, hn⟩
  obtain ⟨acc, hnd, hfr, hext, hreg, hcomp, hhk, -, hnat, hUpAll, hdone, hnamed⟩ :=
    hfold ms.size (Nat.le_refl _)
  refine ⟨acc, hnd, hfr, hext, hreg, hcomp, hhk, ?_, ?_, hnat, hUpAll⟩
  · intro x hx
    rcases hx with ⟨_, hst'⟩ | ⟨ms', i, mi, hms', hmi, hxm⟩
    · exact (standalone_not_block hst' ⟨ms, hmuts⟩).elim
    · have hmsEq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hmuts)
      subst hmsEq
      rcases hxm with rfl | ⟨_, _, h1, _⟩
      · exact hdone i mi (Array.getElem?_eq_some_iff.mp hmi).1 hmi
      · obtain ⟨d, rfl⟩ := hdefs i mi hmi; cases h1
  · intro ci hci
    obtain ⟨i, mi, _, hmi, hn⟩ := hnamed ci hci
    exact ⟨memberAddr A i mi, Or.inr ⟨ms, i, mi, hmuts, hmi, Or.inl rfl⟩, hn⟩

private theorem keyIn_of_liftLooseBVars_top {k : Key .anon} (amt : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      Binding.KeyIn k (Ix.Kernel.Expr.liftLooseBVars amt c e) → Binding.KeyIn k e
  | .bvar _, _, h => by rw [Ix.Kernel.Expr.liftLooseBVars] at h; split at h <;> cases h
  | .fvar _ _, _, h => by rw [Ix.Kernel.Expr.liftLooseBVars] at h; exact h
  | .sort _, _, h => by rw [Ix.Kernel.Expr.liftLooseBVars] at h; cases h
  | .const _ _, _, h => by rw [Ix.Kernel.Expr.liftLooseBVars] at h; exact h
  | .lit _, _, h => by rw [Ix.Kernel.Expr.liftLooseBVars] at h; cases h
  | .app f a, c, h => by
    rw [Ix.Kernel.Expr.liftLooseBVars] at h
    cases h with
    | appFn h => exact .appFn (keyIn_of_liftLooseBVars_top amt f c h)
    | appArg h => exact .appArg (keyIn_of_liftLooseBVars_top amt a c h)
  | .lam ty b _, c, h => by
    rw [Ix.Kernel.Expr.liftLooseBVars] at h
    cases h with
    | lamTy h => exact .lamTy (keyIn_of_liftLooseBVars_top amt ty c h)
    | lamBody h => exact .lamBody (keyIn_of_liftLooseBVars_top amt b (c + 1) h)
  | .forallE ty b _, c, h => by
    rw [Ix.Kernel.Expr.liftLooseBVars] at h
    cases h with
    | allTy h => exact .allTy (keyIn_of_liftLooseBVars_top amt ty c h)
    | allBody h => exact .allBody (keyIn_of_liftLooseBVars_top amt b (c + 1) h)
  | .letE ty v b _, c, h => by
    rw [Ix.Kernel.Expr.liftLooseBVars] at h
    cases h with
    | letTy h => exact .letTy (keyIn_of_liftLooseBVars_top amt ty c h)
    | letVal h => exact .letVal (keyIn_of_liftLooseBVars_top amt v c h)
    | letBody h => exact .letBody (keyIn_of_liftLooseBVars_top amt b (c + 1) h)
  | .proj _ _ e, c, h => by
    rw [Ix.Kernel.Expr.liftLooseBVars] at h
    cases h with
    | proj => exact .proj _ _
    | projBody h => exact .projBody (keyIn_of_liftLooseBVars_top amt e c h)

private theorem keyIn_of_instantiate1Lift_top {k : Key .anon} {v : Expr .anon} :
    ∀ (e : Expr .anon) (d : Nat),
      Binding.KeyIn k (Ix.Kernel.Expr.instantiate1Lift e v d) → Binding.KeyIn k e ∨ Binding.KeyIn k v
  | .bvar _, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    split at h
    · exact Or.inr (keyIn_of_liftLooseBVars_top d v 0 h)
    · split at h <;> cases h
  | .fvar _ _, _, h => by rw [Ix.Kernel.Expr.instantiate1Lift] at h; exact Or.inl h
  | .sort _, _, h => by rw [Ix.Kernel.Expr.instantiate1Lift] at h; cases h
  | .const _ _, _, h => by rw [Ix.Kernel.Expr.instantiate1Lift] at h; exact Or.inl h
  | .lit _, _, h => by rw [Ix.Kernel.Expr.instantiate1Lift] at h; cases h
  | .app f a, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    cases h with
    | appFn h => exact (keyIn_of_instantiate1Lift_top f d h).imp (fun h => .appFn h) id
    | appArg h => exact (keyIn_of_instantiate1Lift_top a d h).imp (fun h => .appArg h) id
  | .lam ty b _, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    cases h with
    | lamTy h => exact (keyIn_of_instantiate1Lift_top ty d h).imp (fun h => .lamTy h) id
    | lamBody h => exact (keyIn_of_instantiate1Lift_top b (d + 1) h).imp (fun h => .lamBody h) id
  | .forallE ty b _, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    cases h with
    | allTy h => exact (keyIn_of_instantiate1Lift_top ty d h).imp (fun h => .allTy h) id
    | allBody h => exact (keyIn_of_instantiate1Lift_top b (d + 1) h).imp (fun h => .allBody h) id
  | .letE ty val b _, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    cases h with
    | letTy h => exact (keyIn_of_instantiate1Lift_top ty d h).imp (fun h => .letTy h) id
    | letVal h => exact (keyIn_of_instantiate1Lift_top val d h).imp (fun h => .letVal h) id
    | letBody h => exact (keyIn_of_instantiate1Lift_top b (d + 1) h).imp (fun h => .letBody h) id
  | .proj _ _ e, d, h => by
    rw [Ix.Kernel.Expr.instantiate1Lift] at h
    cases h with
    | proj => exact Or.inl (.proj _ _)
    | projBody h => exact (keyIn_of_instantiate1Lift_top e d h).imp (fun h => .projBody h) id

private theorem keyIn_of_annotates_top {k : Key .anon} {e' e : Expr .anon}
    (h : Annotates e' e) : Binding.KeyIn k e' → Binding.KeyIn k e := by
  induction h with
  | bvar => intro h; cases h
  | fvar _ ih => intro h; cases h with | fvarTy h => exact .fvarTy (ih h)
  | sort => intro h; cases h
  | const => intro h; exact h
  | lit => intro h; cases h
  | app _ _ ihf iha =>
    intro h; cases h with
    | appFn h => exact .appFn (ihf h)
    | appArg h => exact .appArg (iha h)
  | lam _ _ iht ihb =>
    intro h; cases h with
    | lamTy h => exact .lamTy (iht h)
    | lamBody h => exact .lamBody (ihb h)
  | forallE _ _ iht ihb =>
    intro h; cases h with
    | allTy h => exact .allTy (iht h)
    | allBody h => exact .allBody (ihb h)
  | proj _ ih =>
    intro h; cases h with
    | proj => exact .proj _ _
    | projBody h => exact .projBody (ih h)
  | letE _ ih =>
    intro h
    rcases keyIn_of_instantiate1Lift_top _ 0 (ih h) with hb | hv
    · exact .letBody hb
    · exact .letVal hv

/-- **Unconditional prefix-threaded step for a standalone late recursor** (`c.info = .recr rc`):
invokes `TypingRecLateRegistered.recLate_uniform` and `OrdinaryPlainTyping.uniformPrefixInv_of_recLate`,
preserving `UniformEnvInvReg`, `NativeCapsRegComplete`, `HashKeyed`, `UniformNativeReg`, and
store-polymorphic `Decl.UniformPrefixInv`. -/
theorem plainRecLate_prefixStep {calls : List (Call F)} {A : _root_.Address}
    {t : RoleTable} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {envT : Env .anon} {c : Ixon.Constant} {rc : Ixon.Recursor}
    {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (harm : RecArmRun calls t A lim)
    (hc : recordOf E₀ A = some c) (hlog : InLogic c) (hinfo : c.info = .recr rc)
    (ht : t.check = .ok ())
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hinert : InertClause t c)
    (hcover : ∀ env', HandedRefs t envT E₀ A c env' → CoverAt t env' c)
    (hkeyA : Decl.KeyFree (keyOf t A))
    (hres : RecMajorFreshNotBasis.{u} t envT E₀ Ec lim A c rc)
    (hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hrefs : ∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x)
    (hfreshA : env.find? (keyOf t A) = none) :
    ∃ (cn ci₀ : ConstantInfo .anon),
      cn.name = keyOf t A ∧
      env.find? cn.name = none ∧
      EnvExt env ⟨cn :: env.consts⟩ ∧
      Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
      UniformEnvInvReg.{u} t Reg ⟨cn :: env.consts⟩ ∧
      NativeCapsRegComplete ⟨cn :: env.consts⟩ Reg ∧
      HashKeyed t ⟨cn :: env.consts⟩ ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨cn :: env.consts⟩ Reg) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨cn :: env.consts⟩) := by
  have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
    intro x hx
    rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
    · exact hfreshA
    · rw [hinfo] at hms; cases hms
  have hstep : StepAt.{u} t envT E₀ Ec lim A c env :=
    StepAt.ofCore hextT hstepInv.envInvReg.nodup hstepInv.prefixInv.scopedCoreFacts hrefs hfreshAll
  obtain ⟨P, ip, hpar, htie⟩ :=
    recParent_of_arm_tied ht hS hst hc hinfo harm hinert hcover hres env hstep
  obtain ⟨nfam, hfamReg, hread, harRes, hlps⟩ := hstepInv.nativeReg P ip hpar
  have hall :=
    recLateOutAll_of_arm ht hS hcov hst hc hinfo hlog harm hkeyA
      hinert hcover hstep hstepInv.envInvReg.lvClauses hpar htie hread
  obtain ⟨cvR, mI, rP, rules, cn, ci₀, hrun, hname, hreads, hsto, hreloadAll⟩ := hall
  have hcnR : cn.name = cvR.name := (late_head hrun).2.2.1
  have hfreshCn : env.find? cn.name = none := (late_head hrun).1
  have hntCn : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T := (late_head hrun).2.1
  have hnaR : Decl.NonAuxKey cvR.name := by
    rw [← hcnR, hname]; exact keyOf_nonAux t A
  have hext : EnvExt env ⟨cn :: env.consts⟩ := EnvExt.cons hfreshCn (fun _ => hntCn _)
  have hnotInd : ∀ cv caps, cn ≠ .indInfo cv caps := by
    obtain ⟨_, _, _, _, _, _, _, hcnEq⟩ := late_head hrun
    rw [hcnEq]; intro _ _ h; cases h
  obtain ⟨⟨cmEc, hcmEc, hcmiEc⟩, hnatEc⟩ := hpar.2.2
  refine ⟨cn, ci₀, hname, hfreshCn, hext, hreads, hsto,
    uniformEnvInvReg_of_nativeRecLate hstepInv.envInvReg hfamReg harRes hlps hnaR hrun,
    hstepInv.capsComp.of_nativeRecLate hrun,
    hashKeyed_cons ht hstepInv.hashKeyed (Or.inl ⟨A, hname, address_size_of_record hS hc⟩),
    fun E hregE => uniformNativeReg_of_noNewInd hregE hext (NewSat.cons hnotInd),
    fun E lim' hH hUpE => ?_⟩
  have hcE : recordOf E A = some c :=
    (recordOf_eq_recordAt_of_decoded hH.1 A).trans (hH.2.1 A c (Or.inl rfl) (hst.runRecord A c hc))
  -- Transport `MatchedAt` and `cm` to `E`: `P` is a used ref of `A` (major premise carrier).
  have hUpE' : Decl.UniformPrefixInv.{u} E t lim' ⟨cn :: env.consts⟩ := by
    have hinv' : UniformEnvInv.{u} t ⟨cn :: env.consts⟩ :=
      UniformEnvInv.ofReg
        (uniformEnvInvReg_of_nativeRecLate hstepInv.envInvReg hfamReg harRes hlps hnaR hrun)
        (hstepInv.capsComp.of_nativeRecLate hrun)
    have htwf : t.wf = true := hUpE.envInv.tableWf
    have hunres' : (⟨cn :: env.consts⟩ : Env .anon).find? Core.unresolvedKey = none := by
      have hne : cn.name ≠ Core.unresolvedKey := by
        rw [hname.trans (LoadedReads.keyOf_eq t A).symm]; exact Core.Resolved.ne
      rw [Env.find?_cons, ite_eq_right hne]; exact hUpE.unresolved
    have hrun0 := hrun
    obtain ⟨elim, large, pR, cvRa, rhss, hpR, -, -, -, -, hstN, -, -, hRec, henv⟩ := hrun0
    obtain ⟨hfT, -, hlenA, hk⟩ := hstN.atRec hpR
    injection henv with h1; injection h1 with hcnRa _
    have hcnEq' : cn = .recInfo cvRa pR.majorIdx pR.rulePrefix
        (Ix.Kernel.sumRules env.find? cvRa.name pR.nP pR.majorIdx pR.rulePrefix
          cvRa.type nfam.ctorsA rhss) := hcnRa
    obtain ⟨bs, B, m, hmaj⟩ := hRec.majorOf ⟨nfam.cvS, _, hfT⟩ hk hlenA
    have hdom : Core.piDomAt pR.majorIdx cvRa.type = some (Ix.Kernel.structFamI pR.cvT.name
        pR.cvT.levelParams pR.nP pR.nIdx (pR.ctors.length + 1) 0) :=
      (Decl.piDomAt_eq_some_iff _ _ _).mpr ⟨bs, B, m, hmaj⟩
    obtain ⟨hat, hTP, _, _, _, -, -, -, -, -, -, hnames⟩ := hread
    have hT : pR.cvT.name = Core.keyOf t P := by
      rw [hpR]; exact hTP.trans (LoadedReads.keyOf_eq t P).symm
    have hhead : ∀ (T : KKey) (us : List KLevel),
        (Core.piDomAt pR.majorIdx cvRa.type).map (·.getAppFn) = some (.const T us) →
        T = pR.cvT.name := by
      intro T us h
      rw [hdom] at h
      have h2 := Option.some.inj h
      dsimp only at h2
      rw [Ix.Kernel.Semantics.structFamI_getAppFn] at h2
      injection h2 with hT' _; exact hT'.symm
    have hparent : ∀ (p : _root_.Address) (us : List KLevel),
        (Core.piDomAt pR.majorIdx cvRa.type).map (·.getAppFn) =
          some (.const (Core.keyOf t p) us) → p = P :=
      fun p us h => Core.keyOf_inj htwf ((hhead _ us h).trans hT)
    -- `P` is a used reference of `A` (or `A` itself) via `htie`, so `E` holds `cmEc` at `P`.
    have hPA : P = A ∨ UsedRef E₀ A P := by
      obtain ⟨tyP, E', hrd, hann, hmaj⟩ := htie
      have hk : Binding.KeyIn (keyOf t P) tyP :=
        keyIn_of_annotates_top hann (Binding.keyIn_of_majorKey hmaj)
      have hkeys := Binding.read_keys ht
        (P := fun k => ∃ y, (y = A ∨ UsedRef E₀ A y) ∧ k = keyOf t y)
        (fun i hi a ha => ⟨a, Or.inr (usedRef_of_idx hc hi (by rw [Array.getElem?_toList]; exact ha)), rfl⟩)
        (fun i k hs => by
          unfold soloSelf at hs
          split at hs
          · cases Except.ok.inj (Option.some.inj hs)
            exact ⟨A, Or.inl rfl, rfl⟩
          · cases hs)
        (fun i hi => by simp [usedRefIdxs, hinfo, hi]) hrd
      obtain ⟨y, hy, hky⟩ := hkeys _ hk
      have e : P = y := Core.keyOf_inj htwf hky
      rw [e]; exact hy
    have hcmE : Ix.Cert.recordAt E P = some cmEc :=
      hH.2.1 P cmEc (by rcases hPA with rfl | hU; exact Or.inl rfl; exact Or.inr (Or.inr hU)) hcmEc
    have hcomp' : Decl.UniformCoreCompanions ⟨E, ⟨cn :: env.consts⟩, t, lim'⟩ := by
      refine hUpE.companions.of_nativeRecLate hrun ?_ ?_
      · intro k cv' mI' rP' rls' p us hf hnone _ hdom'
        rw [hcnEq', Env.find?_cons] at hf
        split at hf
        · injection hf with hf'; injection hf' with e1 e2 _ _; subst e1 e2
          rw [hparent p us hdom']; exact ⟨cmEc, hcmE⟩
        · rw [hnone] at hf; cases hf
      · intro k cv' mI' rP' rls' hf hnone
        rw [hcnEq', Env.find?_cons] at hf
        split at hf
        · injection hf with hf'; injection hf' with e1 e2 e3 e4; subst e1 e2 e3 e4
          refine ⟨List.Nodup.sublist sumRules_ctors_sublist hat.nodup, ?_⟩
          intro p cm' ip' us hdom' hcm' hcmi' j rl hrl
          have hpP : p = P := hparent p us hdom'
          rw [hpP, hcmE] at hcm'
          have hcc : cm' = cmEc := (Option.some.inj hcm').symm
          rw [hcc, hcmiEc] at hcmi'
          have hii : ip' = ip := (Ixon.ConstantInfo.iPrj.inj hcmi').symm
          subst hii
          obtain ⟨cA, hcA, hrc⟩ := sumRules_ctor_getElem? hrl
          rw [hrc, hnames j cA hcA]
          exact (LoadedReads.keyOf_eq t _).symm
        · rw [hnone] at hf; cases hf
    have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by rw [hcnEq']; intro _ _ _ h; cases h
    have hproj : ∀ tbl, cn ≠ .projInfo tbl := by rw [hcnEq']; intro _ h; cases h
    have hloads' := Decl.storedLoads_cons_value (c := ⟨E, env, t, lim'⟩) hUpE.loads
      (hname.trans (LoadedReads.keyOf_eq t A).symm) hfreshCn hntCn hnotInd hctor hproj
      hUpE.etaStable (hreloadAll E hcE hH.2.2)
    exact ⟨hinv', hunres', hcomp', hloads'⟩
  exact hUpE'

/-! ### Section 3B: Route-1 Unconditional Run and Unconditional `otherBlock` Refusal -/

/-- Preserves `UniformEnvInvReg` across a Route-1 (`DeclNativeBlockNoRecRunJ`) native inductive
block installation, extending `Reg` with the registered family `fam` from
`nativeBlockNoRec_reg_exists`. -/
theorem uniformEnvInvReg_of_nativeBlockNoRec_fam {t : RoleTable} {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)} {nP nIdx : Nat}
    {p₀ : Ix.Kernel.NativeParts .anon}
    (h : UniformEnvInvReg.{u} t Reg env)
    (hComp : NativeCapsRegComplete env Reg)
    (hdp : nativePartsAt? nP nIdx blk = some p₀)
    (hnames : ∀ ci ∈ blk, Decl.NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    ∃ fam : NativeFam .anon,
      fam.p.cvT.name = p₀.cvT.name ∧
      UniformEnvInvReg.{u} t (fun f => Reg f ∨ f = fam) env₂ ∧
      NativeCapsRegComplete env₂ (fun f => Reg f ∨ f = fam) := by
  obtain ⟨fam, hnm, -, hInv⟩ := Decl.Uniform.nativeBlockNoRec_reg_exists hdp hnames hrun
  exact ⟨fam, hnm,
    { uniformReg := fun V _ => hInv V (h.uniformReg V)
      storeInv := h.storeInv.nativeBlockNoRec hdp hnames hrun
      clean := h.clean.nativeBlockNoRec hdp hnames hrun
      nodup := Decl.Uniform.nodup_nativeBlockNoRec h.nodup hrun
      tableWf := h.tableWf
      etaExtra := Decl.Uniform.uniformEtaExtra_of_nativeBlockNoRec h.etaExtra hdp hrun
      auxSynced := Decl.Uniform.auxRootSynced_of_nativeBlockNoRec h.auxSynced hdp hnames hrun
      lvClauses := Decl.Uniform.lvClauses_nativeBlockNoRec h.lvClauses hrun },
    hComp.of_nativeBlockNoRec hrun⟩

/-- Unconditional Route-1 (`DeclNativeBlockNoRecRunJ`) kernel installation for a 1-member
telescope-former native inductive block, preserving `UniformEnvInvReg`, `NativeCapsRegComplete`,
`HashKeyed`, `Reads`/`StoredAs`, and `new` names. -/
theorem plainNativeTele_run_uncond {calls : List (Call F)} {bAddr A : _root_.Address}
    {t : RoleTable} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {ind : Ixon.Inductive}
    {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (ht : t.check = .ok ())
    (hS : LoadedReads.RunStore calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hrec : BlockUnitRecord E₀ A c ind)
    (hchk : Claim.MemberCheckedLimAt calls bAddr t A #[.indc ind] 0 lim)
    (hnat : NativeRouteAt calls A)
    (htele : IsFormerTelescope t E₀ A c ind)
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x))
    (hcanonCov : Ingress.CanonicalHashCoverage Ec calls) :
    ∃ (blk new : List (ConstantInfo .anon)) (nIdx : Nat) (p₀' : Ix.Kernel.NativeParts .anon)
      (fam : NativeFam .anon),
      nativePartsAt? ind.params.toNat nIdx blk = some p₀' ∧
      (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      DeclNativeBlockNoRecRunJ rulesJ env p₀' ⟨new ++ env.consts⟩ ∧
      UniformEnvInvReg.{u} t (fun f => Reg f ∨ f = fam) ⟨new ++ env.consts⟩ ∧
      NativeCapsRegComplete ⟨new ++ env.consts⟩ (fun f => Reg f ∨ f = fam) ∧
      HashKeyed t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) := by
  have hbound : Bounded calls := (hst.good env none).2
  have hP : HashedBlockProjectionsHeld Ec := hashedBlockProjectionsHeld_of_decoded hst.decoded
  obtain ⟨ty₀, bs, s, hty₀, hpb⟩ := htele
  have hfreshT : env.find? (Core.keyOf t (Core.iprjAddr A 0)) = none :=
    hfresh _ (Or.inr ⟨_, 0, .indc ind, hrec.muts, rfl, Or.inl rfl⟩)
  have hlen := formerTele_length_core ht hst hstepInv.prefixInv.scopedCoreFacts hrec hchk hnat
    hstored hfreshT hty₀ hpb
  have hfat : FormerAtTele t E₀ A c ind := fun ty₀' hty₀' => by
    cases Except.ok.inj (hty₀.symm.trans hty₀')
    exact ⟨bs, s, hlen ▸ Decl.stripPis_of_piBinders_sort ty₀ hpb⟩
  obtain ⟨ty₀r, csr, -, -, -, hall⟩ := blockReads_of_member_lim ht hbound hS hrec hchk
  obtain ⟨hblk, -, -⟩ := hall {}
  obtain ⟨p₀, hp₀, -⟩ := nativeParts_of_member_lim ht hbound hS hrec hchk hfat hblk hkeys
  obtain ⟨new, p₀', hp₀', hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
    nativeBlockNoRec_of_member_uniform ht hS hst hrec hchk hnat hfat hblk hp₀
      hstepInv.prefixInv.scopedCoreFacts hstepInv.prefixInv.etaStable hstored hP
      hstepInv.hashKeyed hfresh hkeys hcanonCov hstepInv.envInvReg.auxSynced
      hstepInv.envInvReg.nodup
  obtain ⟨fam, -, -, hInv⟩ := Decl.Uniform.nativeBlockNoRec_reg_exists hp₀' hna hrun
  refine ⟨_, new, p₀.nIdx, p₀', fam, hp₀', hna, hndNew, hfrNew, declNativeBlockNoRecRunJ_envExt hrun, hrun,
    { uniformReg := fun V _ => hInv V (hstepInv.envInvReg.uniformReg V)
      storeInv := hstepInv.envInvReg.storeInv.nativeBlockNoRec hp₀' hna hrun
      clean := hstepInv.envInvReg.clean.nativeBlockNoRec hp₀' hna hrun
      nodup := Decl.Uniform.nodup_nativeBlockNoRec hstepInv.envInvReg.nodup hrun
      tableWf := hstepInv.envInvReg.tableWf
      etaExtra := Decl.Uniform.uniformEtaExtra_of_nativeBlockNoRec hstepInv.envInvReg.etaExtra hp₀' hrun
      auxSynced := Decl.Uniform.auxRootSynced_of_nativeBlockNoRec hstepInv.envInvReg.auxSynced hp₀' hna hrun
      lvClauses := Decl.Uniform.lvClauses_nativeBlockNoRec hstepInv.envInvReg.lvClauses hrun },
    hstepInv.capsComp.of_nativeBlockNoRec hrun,
    hashKeyed_append ht hstepInv.hashKeyed ?_,
    hreads, hnamed⟩
  intro ci hci
  rcases hnamed ci hci with ⟨x, hx, hnm⟩ | ⟨k, s', haux⟩
  · obtain ⟨_, _, ci₀, -, hrd, -⟩ := hreads x hx
    obtain ⟨cx, hcx, -⟩ := hrd
    exact Or.inl ⟨x, hnm, address_size_of_record hS hcx⟩
  · exact Or.inr (Or.inr ⟨k, s', haux⟩)

/-- **Unconditional refusal of `otherBlock` units**: any mutual block `(A, c)` that is neither a
definition block nor a 1-member inductive block is either a modeled inductive block (`fam A ≠ none`)
or a twin recursor block (`twin A ≠ none`), so the unclaimed plain branch (`fam A = none ∧ twin A = none`)
is vacuously impossible. -/
theorem plainOtherBlock_refusal {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {envT env : Env .anon} {IsTwinOf : _root_.Address → _root_.Address → Prop}
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hOrd : OrdinaryTop calls bAddr t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hst : StepStore calls t E₀ Ec)
    (hTwinOf : ∀ B rb', OrdinaryIndBlock E₀ B → PlainCheckFamilyCallAt calls bAddr t E₀ lim B rb' →
      IsTwinOf B rb')
    (hT : Top A)
    (hU : Unclaimed (ordinaryFam calls bAddr t envT E₀ lim Top) A)
    (hc : recordOf E₀ A = some c) (hlog : InLogic c) (hmuts : c.info = .muts ms)
    (hnd : ¬ (∀ (i : Nat) m, ms[i]? = some m → ∃ d : Ixon.Definition, m = Ixon.MutConst.defn d))
    (hone : ∀ ind : Ixon.Inductive, ms ≠ #[.indc ind])
    (hfa : ordinaryFam calls bAddr t envT E₀ lim Top A = none)
    (htw : ordinaryTwin E₀ Top (ordinaryFam calls bAddr t envT E₀ lim Top) IsTwinOf A = none)
    (hext : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) :
    False := by
  let fam := ordinaryFam calls bAddr t envT E₀ lim Top
  let twin := ordinaryTwin E₀ Top fam IsTwinOf
  have hW := hOrd.1
  have ht : t.check = .ok () := hW.check_ok
  have hbound : Bounded calls := (hst.good Env.empty none).2
  have hns_of_fresh : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
    intro x hx hst'
    obtain ⟨ci, hci, hname⟩ := hst'
    have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext ci hci, hname⟩
    rw [hfresh x hx] at hs; cases hs
  obtain ⟨c', hc', hchk⟩ := hW.checked A hT
  rw [Option.some.inj (hc'.symm.trans hc)] at hchk
  rcases hW.otherBlock_cases hT hc hmuts hnd hone with ⟨hsize, hallInd⟩ | ⟨hpos, hallRec⟩
  · have hmod : ModeledRouteAt calls A :=
      (modeledRouteAt_of_multi ht hst hc hmuts hsize hallInd).1
    obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 := ⟨ms[0], Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ind0, rfl⟩ := hallInd m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
    have hmem0 := hG.members A c ms hT hc hmuts 0 (.indc ind0) hm0
    have hchk0 : Claim.MemberCheckedLimAt calls bAddr t A ms 0 lim :=
      memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by omega)
    obtain ⟨rb, hcall⟩ := modeledCallAt_of_memberInd_lim hOrd hbound hc hmuts hlog hm0 hmem0.1
      hchk0 hmod
    have hx0 : ConstAddrOf A c (memberAddr A 0 (.indc ind0)) :=
      Or.inr ⟨ms, 0, .indc ind0, hmuts, hm0, Or.inl rfl⟩
    have hns0 : ¬ StoredAt t envT (memberAddr A 0 (.indc ind0)) := hns_of_fresh _ hx0
    have hMod : IsModeledUnit calls bAddr t envT E₀ lim Top A :=
      ⟨hT, ⟨c, ms, hc, hmuts, by omega, hallInd⟩, ⟨c, hc, hlog, _, hx0, hns0⟩, ⟨rb, hcall⟩⟩
    have hsome : fam A = some (Classical.choose hMod.2.2.2) := by
      dsimp only [fam, ordinaryFam]; exact dite_eq_left hMod
    exact nomatch hfa.symm.trans hsome
  · have hchk0 : Claim.MemberCheckedLimAt calls bAddr t A ms 0 lim :=
      memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 hpos
    obtain ⟨B, hIndB, hcf⟩ := recBlock_checkFamilyObs_of_member hW hbound hc hmuts hpos
      hallRec hchk0
    have hRecR : OrdinaryFamRecRecord E₀ A c ms :=
      ⟨hc, hmuts, hallRec, fun i m hm => (hG.members A c ms hT hc hmuts i m hm).1⟩
    have hTwP : Top A ∧ Unclaimed fam A ∧
        (∃ crb' rs', OrdinaryFamRecRecord E₀ A crb' rs' ∧ rs'.size ≠ 0) ∧
        (∃ B, IsTwinOf B A) :=
      ⟨hT, hU, ⟨c, ms, hRecR, by omega⟩, ⟨B, hTwinOf B A hIndB hcf⟩⟩
    have hsome : twin A = some (Classical.choose hTwP.2.2.2) := by
      dsimp only [twin, ordinaryTwin]; exact dite_eq_left hTwP
    exact nomatch htw.symm.trans hsome

/-! ## Section 4: Unconditional Twin Recursor Prefix Step from `OrdinaryTwinSlotsHook` -/

/-- **Twin recursor block prefix-threaded step** from `OrdinaryTwinSlotsHook`: wires
`OrdinaryGraphsClosure.ordinaryTwinSlotObsPerm_of_bridge_ogc` and
`OrdinaryGraphs.declRecTwinRunJ_of_scopedRecSlots_perm` into `UniformEnvInvReg`,
`NativeCapsRegComplete`, `HashKeyed`, `UniformNativeReg`, and store-polymorphic
`Decl.UniformPrefixInv` preservation (zero channel-7, zero `.model` companions). -/
theorem ordinaryTwinPrefixStep_of_slots (hTwinSlots : OrdinaryTwinSlotsHook.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {lim : Option Nat}
    {E₀ Ec : Ixon.Env} {B A rb : _root_.Address} {c crb : Ixon.Constant}
    {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (ht : t.check = .ok ())
    (hbd : Bounded calls)
    (hobs : CallObservedIn calls)
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hIndB : OrdinaryIndBlock E₀ B)
    (hcall : CheckFamilyCallAt calls bAddr t E₀ lim B A)
    (hc : recordOf E₀ A = some c) (hlog : InLogic c)
    (hcrb : recordOf Ec rb = some crb)
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hrefs : ∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x)
    (hrbStored : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x)) :
    ∃ (new : List (ConstantInfo .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      UniformEnvInvReg.{u} t Reg ⟨new ++ env.consts⟩ ∧
      NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg ∧
      HashKeyed t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩) := by
  let cS := Core.Ctx.stored ⟨Ec, env, t, lim⟩
  have hsc : Core.ScopedCoreFacts cS := hstepInv.prefixInv.scopedCoreFacts
  have hgood : Core.CoreGood cS calls :=
    Core.CoreGood.ofRaw (hst.good env lim) (fun _ _ => trivial)
  obtain ⟨rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, ws, hrc, hne, hnd, hslotBs, hcover, hUpAll⟩ :=
    hTwinSlots ht hbd hobs hS hH hst hIndB hcall hc hlog hcrb hstepInv hrefs hrbStored hfresh hkeys
  let declBlock : List (ConstantInfo .anon) :=
    ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW)
  have hpermSlots : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        OrdinaryTwinSlotObsPerm cS calls rc block recBlock originals flat own family count np bnl off
          hStart hEnd t E₀ A c ws j w slotAddr rnl tyA := by
    intro j w hj
    obtain ⟨slotAddr, rnl, tyA, hB, hmajBind⟩ := hslotBs j w hj
    exact ⟨slotAddr, rnl, tyA, ordinaryTwinSlotObsPerm_of_bridge_ogc hsc.1 hsc.2 hgood hB hmajBind⟩
  have hnonAux : ∀ ci ∈ declBlock, Decl.NonAuxKey ci.name := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    obtain ⟨x, _, hname, _⟩ := hs.keyFromConst
    change Decl.NonAuxKey w.cvW.name
    rw [hname]; exact keyOf_nonAux t x
  have hnone : ∀ w ∈ ws, w.model? = none := by
    intro w hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    exact hs.modelNone
  have hfreshNew : ∀ ci ∈ twinRecs ws, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    change env.find? w.cvW'.name = none
    rw [hs.cvW'Eq]; change env.find? w.cvW.name = none
    rw [hname]; exact hfresh x hx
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
    obtain ⟨slotAddr, rnl, tyA, hs⟩ := hpermSlots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    have hfr : cS.env.find? w.cvW.name = none := by change env.find? _ = none; rw [hname]; exact hfresh x hx
    exact ⟨slotAddr, rnl, tyA, hs.cvW'Eq, hs.rnlLt, hs.lpsPerm, hfr, hs.unres, hs.nproj, hs.lb,
      hs.nfv, hs.ann, hs.resA, hs.slotFacts, hs.slotRep, hs.letFreeTy, hs.canonFind, hs.lpsCanon,
      hs.majorAgree, hs.typeWrap, hs.rulesLen, hs.rulesTwin⟩
  have hrun : DeclRecTwinRunJ rulesJ env declBlock ⟨twinRecs ws ++ env.consts⟩ :=
    declRecTwinRunJ_of_scopedRecSlots_perm (c := cS) (declBlock := declBlock)
      (f := twinRenameOf ws)
      hstepInv.envInvReg.clean hstepInv.envInvReg.storeInv.store
      hstepInv.envInvReg.lvClauses.1 (Typing.LvClauses.storeAr hstepInv.envInvReg.lvClauses)
      hrc hsc.1 hsc.2 hgood hne rfl hnone hnd (twinRenameOf_spec ws) hslots'
  have hext : EnvExt env ⟨twinRecs ws ++ env.consts⟩ := declRecTwinRunJ_envExt hrun
  have hnd₂ : ((twinRecs ws ++ env.consts).map (·.name)).Nodup :=
    nodup_append_fresh_top hnd hstepInv.envInvReg.nodup hfreshNew
  have hnoInd : NewSat env ⟨twinRecs ws ++ env.consts⟩ (fun ci => ∀ cv caps, ci ≠ .indInfo cv caps) :=
    Ix.Kernel.Model.twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) hrun
  refine ⟨twinRecs ws, hnd, hfreshNew, hext,
    uniformEnvInvReg_of_twinRun hstepInv.envInvReg hnonAux hrun hnd₂,
    hstepInv.capsComp.of_declRecTwinRunJ hrun,
    hashKeyed_append ht hstepInv.hashKeyed ?_,
    ?_, ?_,
    fun E hregE => uniformNativeReg_of_noNewInd hregE hext hnoInd,
    hUpAll⟩
  · intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    obtain ⟨x, hx, hname, ci₀, hreads, -⟩ := hs.keyFromConst
    obtain ⟨cx, hcx, -⟩ := hreads
    refine Or.inl ⟨x, ?_, address_size_of_record hS hcx⟩
    change w.cvW'.name = keyOf t x
    rw [hs.cvW'Eq]; exact hname
  · intro x hx
    obtain ⟨j, w, hj, hname⟩ := hcover x hx
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    obtain ⟨x', _, hname', ci₀, hreads, hsto⟩ := hs.keyFromConst
    have hxx : x' = x := Core.keyOf_inj hstepInv.envInvReg.tableWf (hname'.symm.trans hname)
    subst hxx
    refine ⟨.recInfo w.cvW' w.mI w.rP w.rulesW',
      List.mem_map.mpr ⟨w, List.mem_of_getElem? hj, rfl⟩, ci₀, ?_, hreads, hsto⟩
    change w.cvW'.name = keyOf t x'
    rw [hs.cvW'Eq]; exact hname
  · intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, _, hs⟩ := hpermSlots j w hj
    obtain ⟨x, hx, hname, _⟩ := hs.keyFromConst
    refine Or.inl ⟨x, hx, ?_⟩
    change w.cvW'.name = keyOf t x
    rw [hs.cvW'Eq]; exact hname

/-- **Unconditional pre-stored twin recursor step** (`fam B = none`): looks up the canonical
recursor block `rb` in `OrdinaryFacts.storedFams` (`StoredOrdinaryFamilies`) and dispatches
directly to `ordinaryTwinPrefixStep_of_slots`. -/
theorem ordinaryTwinStoredPrefixStep_of_slots (hTwinSlots : OrdinaryTwinSlotsHook.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {G : Nat → Prop}
    {R E₀ Ec : Ixon.Env} {envT : Env .anon} {lim : Option Nat}
    {B A : _root_.Address} {cb c : Ixon.Constant}
    {Reg : NativeFam .anon → Prop} {env : Env .anon}
    (ht : t.check = .ok ())
    (hbd : Bounded calls)
    (hobs : CallObservedIn calls)
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hF : OrdinaryFacts.{u} t G R envT)
    (_hagree : StoresAgree R E₀)
    (hRB : recordOf R B = some cb)
    (hroute : Route.blockRoute R B = some true)
    (hBstored : ∀ x, ConstAddrOf B cb x → StoredAt t envT x)
    (hIndB : OrdinaryIndBlock E₀ B)
    (hcall : CheckFamilyCallAt calls bAddr t E₀ lim B A)
    (hc : recordOf E₀ A = some c) (hlog : InLogic c)
    (hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env)
    (hrefs : ∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x))
    (hRecEc : RecordsFor R Ec) :
    ∃ (new : List (ConstantInfo .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      UniformEnvInvReg.{u} t Reg ⟨new ++ env.consts⟩ ∧
      NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg ∧
      HashKeyed t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) ∧
      (∀ E, UniformNativeReg t E env Reg → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg) ∧
      (∀ E lim', UnitStoreHolds Ec E₀ E A c →
        Decl.UniformPrefixInv.{u} E t lim' env →
        Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩) := by
  obtain ⟨famOf, hsf⟩ := hF.storedFams
  obtain ⟨rb, hfb⟩ := hsf.selected B cb hRB hroute hBstored
  obtain ⟨_, _, crb, _, _, hfam⟩ := hsf.family B rb hfb
  have hcrbR : recordOf R rb = some crb := hfam.record.record
  have hcrbEc : recordOf Ec rb = some crb :=
    (recordOf_eq_recordAt_of_decoded hRecEc.1 rb).trans (hRecEc.2.1 rb crb hcrbR)
  have hrbStored : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true := by
    intro x hx
    obtain ⟨ci, hci, hnm⟩ := hsf.recStored B rb crb hfb hcrbR x hx
    exact find_isSome_of_storedAt ⟨ci, hextT ci hci, hnm⟩
  exact ordinaryTwinPrefixStep_of_slots hTwinSlots ht hbd hobs hS hH hst hIndB hcall hc hlog
    hcrbEc hstepInv hrefs hrbStored hfresh hkeys

/-! ## Section 5: Prefix-Threaded Binding-Group Fold (`6..79`), Role Steps, and Binding Export -/

/-- Prefix-threaded binding invariant carried across groups `6..80`: combines `TableShape` and
`OrdinaryPrefixFacts`. -/
structure OrdinaryPrefixBnd (t : RoleTable) (G : Nat → Prop) (R : Ixon.Env)
    (env : Env .anon) : Prop where
  shape : TableShape.{u} t G R env
  facts : OrdinaryPrefixFacts.{u} t G R env

theorem OrdinaryPrefixBnd.toOrdinaryBnd {t : RoleTable} {G : Nat → Prop} {R : Ixon.Env}
    {env : Env .anon} (h : OrdinaryPrefixBnd.{u} t G R env) : OrdinaryBnd.{u} t G R env :=
  ⟨h.shape, h.facts.toOrdinaryFacts⟩

/-! ### Section 5A: `erasePw`/`Annotates` Helpers, `WfPrefix`, `RaiseAt`, and Store-Polymorphic Role Steps -/

private theorem annotates_of_erasePw_eq_top :
    ∀ {e₂ e : Expr .anon}, Annotates e₂ e → ∀ {e₁ : Expr .anon},
      e₁.erasePw = e₂.erasePw → Annotates e₁ e
  | _, _, .bvar, e₁, h => by
    cases e₁ with
    | bvar j => simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hi; subst hi; exact .bvar
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .fvar ht, e₁, h => by
    cases e₁ with
    | fvar j ty =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hi hty; subst hi
      exact .fvar (annotates_of_erasePw_eq_top ht hty)
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .sort, e₁, h => by
    cases e₁ with
    | sort l => simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hl; subst hl; exact .sort
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .const, e₁, h => by
    cases e₁ with
    | const n us =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hn hus; subst hn hus; exact .const
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .lit, e₁, h => by
    cases e₁ with
    | lit l => simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hl; subst hl; exact .lit
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .app hf ha, e₁, h => by
    cases e₁ with
    | app f a =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hf' ha'
      exact .app (annotates_of_erasePw_eq_top hf hf') (annotates_of_erasePw_eq_top ha ha')
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .lam ht hb, e₁, h => by
    cases e₁ with
    | lam ty b _ =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with ht' hb' _
      exact .lam (annotates_of_erasePw_eq_top ht ht') (annotates_of_erasePw_eq_top hb hb')
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .forallE ht hb, e₁, h => by
    cases e₁ with
    | forallE ty b _ =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with ht' hb' _
      exact .forallE (annotates_of_erasePw_eq_top ht ht') (annotates_of_erasePw_eq_top hb hb')
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .proj he, e₁, h => by
    cases e₁ with
    | proj s i e' =>
      simp only [Ix.Kernel.Expr.erasePw] at h; injection h with hs hi he'; subst hs hi
      exact .proj (annotates_of_erasePw_eq_top he he')
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | _, _, .letE hb, e₁, h => .letE (annotates_of_erasePw_eq_top hb h)

private theorem annotates_const_eq_top :
    ∀ {e₁ e₂ e : Expr .anon} {nm : KKey},
      Annotates e₁ e → Annotates e₂ e → e₁ = .const nm [] → e₂ = .const nm [] := by
  intro e₁ e₂ e nm h1 h2 heq
  induction h1 generalizing e₂ with
  | const =>
    injection heq with hnm hus; subst hnm hus
    cases h2; rfl
  | letE _ ih =>
    cases h2 with
    | letE h2' => exact ih h2' heq
  | _ => cases heq

private theorem annotates_forallE_inv_top :
    ∀ {e₁ e₂ e : Expr .anon} {d₁ b₁ : Expr .anon} {m₁ : BinderMeta},
      Annotates e₁ e → Annotates e₂ e → e₁ = .forallE d₁ b₁ m₁ →
      ∃ d₂ b₂ m₂, e₂ = .forallE d₂ b₂ m₂ ∧
        (∃ de, Annotates d₁ de ∧ Annotates d₂ de) ∧
        (∃ be, Annotates b₁ be ∧ Annotates b₂ be) := by
  intro e₁ e₂ e d₁ b₁ m₁ h1 h2 heq
  induction h1 generalizing e₂ with
  | forallE hd hb =>
    injection heq with e1 e2 e3; subst e1 e2 e3
    cases h2 with
    | forallE hd2 hb2 => exact ⟨_, _, _, rfl, ⟨_, hd, hd2⟩, ⟨_, hb, hb2⟩⟩
  | letE _ ih =>
    cases h2 with
    | letE h2' => exact ih h2' heq
  | _ => cases heq

private theorem opTyShape_of_annotates_top {k : KKey} {t₁ t₂ ty₀ : KExpr}
    (h : RoleOps.OpTyShape k t₁) (h1 : Annotates t₁ ty₀) (h2 : Annotates t₂ ty₀) :
    RoleOps.OpTyShape k t₂ := by
  unfold RoleOps.OpTyShape at h ⊢
  by_cases hp : k = Ix.Kernel.natPredName
  · simp only [hp, ↓reduceIte] at h ⊢
    obtain ⟨mb, rfl⟩ := h
    obtain ⟨d₂, b₂, m₂, rfl, ⟨de, hd1, hd2⟩, ⟨be, hb1, hb2⟩⟩ :=
      annotates_forallE_inv_top h1 h2 rfl
    rw [annotates_const_eq_top hd1 hd2 rfl, annotates_const_eq_top hb1 hb2 rfl]
    exact ⟨m₂, rfl⟩
  · simp only [hp, ↓reduceIte] at h ⊢
    obtain ⟨mb₁, mb₂, rfl⟩ := h
    obtain ⟨d₂, inner₂, m₂, rfl, ⟨de, hd1, hd2⟩, ⟨ie, hi1, hi2⟩⟩ :=
      annotates_forallE_inv_top h1 h2 rfl
    obtain ⟨d₂', b₂, m₂', rfl, ⟨de', hd1', hd2'⟩, ⟨be, hb1, hb2⟩⟩ :=
      annotates_forallE_inv_top hi1 hi2 rfl
    rw [annotates_const_eq_top hd1 hd2 rfl, annotates_const_eq_top hd1' hd2' rfl,
      annotates_const_eq_top hb1 hb2 rfl]
    exact ⟨m₂, m₂', rfl⟩

private theorem find?_of_mem_nodup_top {env : Env .anon} {ci : ConstantInfo .anon}
    (hnd : (env.consts.map (·.name)).Nodup) (hmem : ci ∈ env.consts) :
    env.find? ci.name = some ci := by
  rcases env with ⟨consts⟩
  unfold Env.find?
  dsimp only at hnd hmem ⊢
  induction consts with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp
    · have hne : (a.name == ci.name) = false := by
        refine beq_false_of_ne fun heq => hnd.1 ?_
        rw [heq]; exact List.mem_map_of_mem hmem'
      simp [hne, ih hnd.2 hmem']

private theorem natLitSupported_mono_top {env env' : Env .anon} (hext : EnvExt env env')
    (h : Ix.Kernel.natLitSupported env = true) : Ix.Kernel.natLitSupported env' = true := by
  unfold Ix.Kernel.natLitSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨hext.opt_mono h.1.1 rfl, hext.opt_mono h.1.2 rfl⟩, hext.opt_mono h.2 rfl⟩

private theorem op_deps_lt_group_top : ∀ r ∈ ordinaryOpRoles,
    Ix.SpecDigest.groupOf Ix.Kernel.Role.bool < Ix.SpecDigest.groupOf r ∧
    ∀ (n : KKey), n ∈ Ix.Kernel.natOpDeps (.role r) → n ≠ (.role r : KKey) →
      ∃ r' ∈ RoleOps.opRoles, n = .role r' ∧ Ix.SpecDigest.groupOf r' < Ix.SpecDigest.groupOf r := by
  decide

private theorem basic_roles_lt_six_top :
    Ix.SpecDigest.groupOf Ix.Kernel.Role.nat < 6 ∧
    Ix.SpecDigest.groupOf Ix.Kernel.Role.natZero < 6 ∧
    Ix.SpecDigest.groupOf Ix.Kernel.Role.natSucc < 6 := by
  decide

/-- Unconditionally builds `RoleOps.WfPrefix env₁ (.role r)` for any operation role
`r ∈ ordinaryOpRoles` of group `g` (`6 ≤ g < 80`) from `OrdinaryPrefixBnd` below `g` and
`EnvExt env₀ env₁` with `opsAdmitted`. -/
theorem wfPrefix_of_prefixFacts_top {t : RoleTable} {R E : Ixon.Env} {g : Nat}
    {env₀ env₁ : Env .anon} {r : Ix.Kernel.Role}
    (hall : AllBound t) (hg6 : 6 ≤ g) (hg : g < 80)
    (hrg : r ∈ roleGroup g) (hop : r ∈ ordinaryOpRoles)
    (hpb : OrdinaryPrefixBnd.{u} t (· < g) R env₀)
    (hE : RecordsFor R E)
    (hext : EnvExt env₀ env₁) (_hnd₁ : (env₁.consts.map (·.name)).Nodup)
    (hopsAdm : ∀ r' ∈ RoleOps.opRoles, (env₁.find? (.role r')).isSome = true →
      Ix.SpecDigest.groupOf r' < g) :
    RoleOps.WfPrefix env₁ (.role r) := by
  have hgr : Ix.SpecDigest.groupOf r = g :=
    IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hrg
  have hfresh : env₁.find? (.role r) = none := by
    cases hf : env₁.find? (.role r) with
    | none => rfl
    | some ci =>
      have hlt := hopsAdm r hop (by rw [hf]; rfl)
      omega
  have hUp₀ : Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₀ := by
    have hcar : Binding.Carried (Binding.topLim g) := by
      rw [Binding.topLim_valLimit hg]
      exact Or.inr (Or.inr ⟨g, rfl⟩)
    have hlim : LimWithin (· < g) t (Binding.topLim g) := by
      rw [Binding.topLim_valLimit hg]
      intro r' _ hlt
      have hle : RoleVal.groupValLimit g ≤ g := by
        unfold RoleVal.groupValLimit
        split
        · omega
        · split
          · omega
          · split <;> omega
      have hlt' := hlt (RoleVal.groupValLimit g) rfl
      omega
    exact hpb.facts.prefixCarried E hE (Binding.topLim g) hcar hlim
  have hinF : ∀ r' : Ix.Kernel.Role, Ix.SpecDigest.groupOf r' < 6 →
      Core.Ctx.inForce ⟨E, env₀, t, Binding.topLim g⟩ r' := by
    intro r' hlt
    refine ⟨hall r', fun n hn => ?_⟩
    rw [Binding.topLim_valLimit hg] at hn
    obtain rfl := Option.some.inj hn
    have h6le : 6 ≤ Binding.valLimit g := by
      unfold Binding.valLimit RoleVal.groupValLimit
      split
      · omega
      · split
        · omega
        · split <;> omega
    omega
  have hnatLit₁ : Ix.Kernel.natLitSupported env₁ = true :=
    natLitSupported_mono_top hext (hUp₀.companions.natLit
      (hinF .nat basic_roles_lt_six_top.1)
      (hinF .natZero basic_roles_lt_six_top.2.1)
      (hinF .natSucc basic_roles_lt_six_top.2.2))
  obtain ⟨hboolLt, hdeps⟩ := op_deps_lt_group_top r hop
  have hbool₁ := (shapes_mono_top hext hpb.facts.shapes).bool (by omega)
  have heq₁ : env₁.find? Ix.Kernel.eqName = some Ix.Kernel.eqA := by
    have hmem₀ : (Ix.Kernel.eqA : ConstantInfo .anon) ∈ env₀.consts :=
      hpb.shape.pins .eqK _ (List.Mem.head _)
    have hfind₀ : env₀.find? Ix.Kernel.eqName = some Ix.Kernel.eqA :=
      find?_of_mem_nodup_top hpb.facts.toOrdinaryFacts.envInv.nodup hmem₀
    exact hext.find hfind₀
  exact
    { op :=
        { fresh := hfresh
          natLit := hnatLit₁
          deps := fun n hn hne => by
            obtain ⟨r', hr'Op, rfl, hr'Lt⟩ := hdeps n hn hne
            exact RoleOps.natOpStoredOk_mono hext (hpb.facts.opsPinned r' hr'Op (by omega))
          boolCtors := fun _ => hbool₁.2.1
          bool := fun _ => hbool₁.1 }
      eq := heq₁
      boolCtorsTyped := hbool₁.2.2 }

private theorem wfOpRoles_sub_opRoles_top :
    ∀ r ∈ Binding.wfOpRoles, r ∈ RoleOps.opRoles ∧ Ix.SpecDigest.groupOf r < 41 := by
  decide

private theorem nonOp_nonComp_lt33_top :
    ∀ r : Ix.Kernel.Role, 6 ≤ Ix.SpecDigest.groupOf r → Ix.SpecDigest.groupOf r < 33 →
      r ∉ RoleOps.opRoles →
      r ∉ Binding.companionRoles ∧
        (Ix.Kernel.Key.role r : KKey) ∉ Ix.Kernel.natPredName :: Ix.Kernel.Rules.natBinOpNames := by
  intro r; cases r <;> decide

private theorem fabricated_kept_or_prelude_top :
    ∀ r : Ix.Kernel.Role, Core.fabricatedRole r = true →
      keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles := by
  intro r h
  cases r <;>
    first
    | exact absurd h (by decide)
    | exact Or.inl (by unfold keptRole IxVM.Consistency.modelRead; decide)
    | exact Or.inr (by decide)

private theorem literalRoles_lt46_top :
    ∀ r ∈ Binding.literalRoles, Ix.SpecDigest.groupOf r < 46 := by
  decide

private theorem natBinOpNames_opRoles_top :
    ∀ r : Ix.Kernel.Role, (.role r : KKey) ∈ Ix.Kernel.Rules.natBinOpNames →
      r ∈ RoleOps.opRoles ∧ Ix.SpecDigest.groupOf r < 80 := by
  intro r; cases r <;> decide

/-- Unconditionally builds `IxVM.Refinement.Binding.BaseKit env` at `g = 79` (`< 80`) from
`TableShape`, `UniformEnvInv`, `Binding.Shapes (· < 80)`, `opsPinned`, and `natLitSupported`. -/
theorem baseKit_of_prefixBnd_top {t : RoleTable} {R : Ixon.Env} {env : Env .anon}
    (hshape : TableShape.{u} t (· < 80) R env)
    (hinv : UniformEnvInv.{u} t env)
    (hclosed : Ix.Kernel.StoreClosed env)
    (hshapes : Binding.Shapes (· < 80) env)
    (hops : ∀ r ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r < 80 →
      Ix.Kernel.natOpStoredOk env (.role r) = true)
    (hnatLit : Ix.Kernel.natLitSupported env = true) :
    IxVM.Refinement.Binding.BaseKit env where
  storeClosed := hclosed
  wf := hinv.storeInv.store.wf
  eqStored := find?_of_mem_nodup_top hinv.nodup (hshape.pins .eqK _ (List.Mem.head _))
  eqReflStored := find?_of_mem_nodup_top hinv.nodup
    (hshape.pins .eqK _ (List.Mem.tail _ (List.Mem.head _)))
  natStored := find?_of_mem_nodup_top hinv.nodup (hshape.pins .natK _ (List.Mem.head _))
  natZeroStored := find?_of_mem_nodup_top hinv.nodup
    (hshape.pins .natK _ (List.Mem.tail _ (List.Mem.head _)))
  natSuccStored := find?_of_mem_nodup_top hinv.nodup
    (hshape.pins .natK _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  natLit := hnatLit
  natPredOk := hops .natPred (by decide) (by decide)
  natOpsOk r hr :=
    let ⟨h1, h2⟩ := natBinOpNames_opRoles_top r hr
    hops r h1 h2
  boolPinned := (hshapes.bool (by decide)).1
  boolCtorsStored := (hshapes.bool (by decide)).2.1
  boolCtorsTyped := (hshapes.bool (by decide)).2.2

/-- Unconditionally builds `Binding.RaiseAt t env' g` for any `6 ≤ g < 80` from `TableShape`,
`UniformEnvInv`, `Binding.Shapes (· < g + 1)`, `opsPinned`, `natAddOk`, and `natLitSupported`. -/
theorem raiseAt_of_prefixBnd_top {t : RoleTable} {R' : Ixon.Env} {g : Nat} {env' : Env .anon}
    (hg6 : 6 ≤ g) (hg : g < 80)
    (hshape : TableShape.{u} t (· < g + 1) R' env')
    (hinv : UniformEnvInv.{u} t env')
    (hclosed : Ix.Kernel.StoreClosed env')
    (hshapes : Binding.Shapes (· < g + 1) env')
    (hops : ∀ r ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r < g + 1 →
      Ix.Kernel.natOpStoredOk env' (.role r) = true)
    (hnatAdd : Ix.SpecDigest.groupOf .natAdd < g + 1 →
      Ix.Kernel.Rules.natAddTyOk (env'.find? Ix.Kernel.natAddName) = true)
    (hnatLit : Ix.Kernel.natLitSupported env' = true) :
    Binding.RaiseAt t env' g where
  succ hg33 r hr _ := by
    have hgr : Ix.SpecDigest.groupOf r = g :=
      IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hr
    refine ⟨?_, fun hfab a ha => ?_⟩
    · by_cases hop : r ∈ RoleOps.opRoles
      · have hok := hops r hop (by omega)
        by_cases hadd : r = .natAdd
        · subst hadd
          refine Or.inl ⟨?_, RoleOps.natOpStored_of_storedOk hok, fun _ => hnatAdd (by omega)⟩
          rw [RoleOps.opNames_eq_map]
          exact List.mem_map.mpr ⟨.natAdd, hop, rfl⟩
        · exact Or.inl (Binding.opCompanion_of_storedOk hop hok hadd)
      · exact Or.inr (Or.inr (nonOp_nonComp_lt33_top r (by omega) (by omega) hop))
    · have hk : Core.keyOf t a = .role r := Core.keyOf_of_addressOf hinv.tableWf ha
      rw [hk]
      rcases fabricated_kept_or_prelude_top r hfab with hkp | hpr
      · obtain ⟨ci, hfind, -⟩ := hshape.kept g r a (by omega) hr hkp ha
        exact ⟨ci, hfind⟩
      · obtain ⟨ci, hfind, -⟩ := hshape.preludeKept g r a (by omega) hr hpr ha
        exact ⟨ci, hfind⟩
  wf hg40 r hwr _ := by
    subst hg40
    obtain ⟨hop, hlt⟩ := wfOpRoles_sub_opRoles_top r hwr
    exact hops r hop hlt
  literal hg45 := by
    subst hg45
    refine ⟨Binding.strLitSupported_of_shapes hnatLit hshapes
        (fun r hr => literalRoles_lt46_top r hr), fun r hlr hfab a ha => ?_⟩
    have hlt := literalRoles_lt46_top r hlr
    have hrg : r ∈ roleGroup (Ix.SpecDigest.groupOf r) := by
      simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r
    have hk : Core.keyOf t a = .role r := Core.keyOf_of_addressOf hinv.tableWf ha
    rw [hk]
    rcases fabricated_kept_or_prelude_top r hfab with hkp | hpr
    · obtain ⟨ci, hfind, -⟩ := hshape.kept _ r a hlt hrg hkp ha
      exact ⟨ci, hfind⟩
    · obtain ⟨ci, hfind, -⟩ := hshape.preludeKept _ r a hlt hrg hpr ha
      exact ⟨ci, hfind⟩
  tail hg79 := by
    subst hg79
    have bk := baseKit_of_prefixBnd_top hshape hinv hclosed hshapes hops hnatLit
    have hstr : Ix.Kernel.strLitSupported env' = true :=
      Binding.strLitSupported_of_shapes hnatLit hshapes
        (fun r hr => Nat.lt_trans (literalRoles_lt46_top r hr) (by decide))
    exact Binding.primEqnEnv_of_shapes bk hstr hshapes

private theorem checkedLimAt_defn_canon_top {t : RoleTable} {calls : List (Call F)} {E₀ : Ixon.Env}
    (ht : t.check = .ok ()) (hbound : Bounded calls) (hS : LoadedReads.RunStore calls E₀)
    {bAddr a : _root_.Address} {c : Ixon.Constant} {d : Ixon.Definition}
    (hrec : Ix.Cert.recordAt E₀ a = some c) (hinfo : c.info = .defn d) (hlogic : InLogic c)
    (hkind : d.kind = .defn) {lim : Option Nat} (hchk : Claim.CheckedLimAt calls bAddr t a lim)
    (Ecore : Ixon.Env) {env : Env .anon} (hstored : Decl.UsedRefsStored t env c) :
    ∃ (ty₀ val₀ ty' val' : Expr .anon),
      (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty₀ ∧
      (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range d.lvls.toNat) = true ∧
      val₀.looseBVarsBounded 0 = true ∧
      val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true ∧
      LoadedReads.canonAnn c (List.range d.lvls.toNat) 0 d.typ ty₀ = some ty' ∧
      LoadedReads.canonAnn c (List.range d.lvls.toNat) (0 + 1) d.value val₀ = some val' ∧
      Annotates ty' ty₀ ∧ Annotates val' val₀ ∧
      ∀ hn : ReducibilityHint,
        Decl.CheckedDefnAtLim (Core.Ctx.stored ⟨Ecore, env, t, lim⟩).κ lim calls t
          bAddr Ecore []
          (LoadedReads.defnDecl d.kind ⟨Core.keyOf t a, List.range d.lvls.toNat, ty₀⟩ val₀ hn)
          (LoadedReads.defnDecl d.kind ⟨Core.keyOf t a, List.range d.lvls.toNat, ty'⟩ val'
            hn) := by
  have hsafe : Ix.Kernel.Reader.safetyDecline d = none := by
    have hl := hlogic; unfold InLogic at hl; rw [hinfo] at hl; exact hl
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    hrc_pre, hrc_m, ha_pre, ha_m, ev_ld, hcl_ld, hsub_ld, hld, ev_chk, hcl_chk, hsub_chk⟩ := hchk
  obtain ⟨a', ha'_ref, rfl⟩ := ha_pre
  obtain ⟨rawBytes, c', hh, hba, hex, hres⟩ := Ingress.get_ci_trace_spec ha'_ref ev_ld
  have hc : c = c' := (hS.record_eq hrec (Core.hashed_mono hsub_ld hh) hba hex).symm
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v', hhp, built, hld', htr⟩ := hres
  rw [hld] at hld'; injection hld' with hvv; subst hvv
  have hblob : ∀ x bs, (x, bs) ∈ blobs → E₀.blobs.get? x = some bs := by
    intro x bs hm
    obtain ⟨hhx, hxa⟩ := hhp (x, bs) hm
    have hrun := hS.blobs bs (Core.hashed_mono hsub_ld hhx)
    rw [hxa] at hrun; exact hrun
  obtain ⟨raw', ty₀, val₀, hty, hval, -, -⟩ :=
    LoadedReads.defn_reading (store := recordOf E₀) (blob := fun x => E₀.blobs.get? x) ht
      (hS.recordOf_of_recordAt hrec) hinfo hlogic hblob htr.toRaw
  obtain ⟨h1, h2, h3, h4⟩ :=
    LoadedReads.checkedDefn_scope_lim ht hbound hkind hsafe hblob raw' hty hval ev_chk hsub_chk
  have hrecur : Ingress.defnRecurAddrs d (ixAddr a') = [] := by
    have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d).mpr hsafe
    simp [Ingress.defnRecurAddrs, hf]
  rw [hrecur] at htr
  obtain ⟨hnlvls, tyPtr, valPtr, hint, planT, planV, hv, rty, rval, hpT, hpV, hlT, hlV⟩ := htr
  subst hv
  have hagree : Ingress.BlobReadAgreement (readCtx t (fun x => E₀.blobs.get? x)).blob blobs :=
    Ingress.BlobReadAgreement.of_mem hblob
  obtain ⟨ty', hcT, hannT, htmT⟩ :=
    LoadedReads.annotation_canon ht hnlvls hagree rty built hpT hlT hty h1 h2
  obtain ⟨val', hcV, hannV, htmV⟩ :=
    LoadedReads.annotation_canon ht hnlvls hagree rval built hpV hlV hval h3 h4
  have heT : ∀ i, i ∈ exprRefIdxs d.typ → i ∈ usedRefIdxs c := by
    intro i hi; unfold usedRefIdxs; rw [hinfo]; exact List.mem_append_right _ (List.mem_append_left _ hi)
  have heV : ∀ i, i ∈ exprRefIdxs d.value → i ∈ usedRefIdxs c := by
    intro i hi; unfold usedRefIdxs; rw [hinfo]; exact List.mem_append_right _ (List.mem_append_right _ hi)
  have htmT' := Decl.tmC_stored_of_usedRefs (E₀ := Ecore) (lim := lim) rty heT hstored htmT
  have htmV' := Decl.tmC_stored_of_usedRefs (E₀ := Ecore) (lim := lim) rval heV hstored htmV
  refine ⟨ty₀, val₀, ty', val', hty, hval, h1, h2, h3, h4, hcT, hcV, hannT, hannV, fun hn => ?_⟩
  exact LoadedReads.checkedDefn_at_lim (E := Ecore) (order_role := [])
    (decl_addr := ixAddr a') (by simp) hkind hsafe hrc_m.toRCRep hnlvls h1 h2 h3 h4 hannT
    hannV htmT' htmV' ev_chk hsub_chk hn

private theorem op_walked_top : ∀ r ∈ ordinaryOpRoles, IxVM.Consistency.walkedRole r = true := by
  decide

private theorem op_in_natOp_or_divMod_top : ∀ r ∈ ordinaryOpRoles,
    ((Ix.Kernel.natOpNames : List KKey).contains (.role r) = true ∨
      (Ix.Kernel.natDivModNames : List KKey).contains (.role r) = true) ∧
    (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpDeps (.role r) := by
  decide

private theorem natOpStoredOk_of_declDefnRunJ_top {env : Env .anon} {r : Ix.Kernel.Role}
    {ty val : Expr .anon} {hint : ReducibilityHint}
    (hop : r ∈ ordinaryOpRoles)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env (.defnDecl ⟨.role r, [], ty⟩ val hint)
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env.consts⟩) :
    Ix.Kernel.natOpStoredOk ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env.consts⟩ (.role r) = true := by
  obtain ⟨type', value', _, _, henv, hnat, hdm⟩ := hrun
  obtain ⟨hmem_nd, hself⟩ := op_in_natOp_or_divMod_top r hop
  have hall : (Ix.Kernel.natOpDeps (.role r)).all
      (Ix.Kernel.natOpStoredOk ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env.consts⟩) = true := by
    rcases hmem_nd with h1 | h2
    · exact (hnat h1).2.1
    · have hg := (hdm h2).1
      unfold Ix.Kernel.divModEnvGuard at hg
      simp only [Bool.and_eq_true] at hg
      exact hg.1.1.1.2
  exact List.all_eq_true.mp hall _ hself

private theorem opTyShape_of_natOpTyPinned_top {env : Env .anon} {r : Ix.Kernel.Role} {ty : KExpr}
    (hp : Ix.Kernel.natOpTyPinned env (.role r) ty = true) :
    RoleOps.OpTyShape (.role r) ty := by
  unfold Ix.Kernel.natOpTyPinned at hp
  unfold RoleOps.OpTyShape
  by_cases hpred : (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natPredName
  · simp only [hpred, ↓reduceIte] at hp ⊢
    cases ty with
    | forallE dom body mb =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hcod := hp.2
      unfold Ix.Kernel.natOpCod at hcod
      have hne1 : (Ix.Kernel.natPredName : KKey) ≠ Ix.Kernel.natBeqName := by decide
      have hne2 : (Ix.Kernel.natPredName : KKey) ≠ Ix.Kernel.natBleName := by decide
      simp only [hne1, hne2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        beq_iff_eq] at hcod
      rw [hp.1, hcod]; exact ⟨mb, rfl⟩
    | _ => exact nomatch hp
  · simp only [hpred, ↓reduceIte] at hp ⊢
    cases ty with
    | forallE dom inner mb₁ =>
      cases inner with
      | forallE dom2 body mb₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have hcod := hp.2
        unfold Ix.Kernel.natOpCod at hcod
        unfold RoleOps.opCod
        by_cases hcmp : (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBeqName ∨
            (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBleName
        · have hb : ((Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBeqName ||
              (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBleName) = true := by
            rcases hcmp with h1 | h2
            · simp [h1]
            · simp [h2]
          simp only [hb, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcod
          rw [ite_eq_left hcmp, hp.1.1, hp.1.2, hcod.1]; exact ⟨mb₁, mb₂, rfl⟩
        · have hb : ((Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBeqName ||
              (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natBleName) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨fun h1 => hcmp (Or.inl h1), fun h2 => hcmp (Or.inr h2)⟩
          simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcod
          rw [ite_eq_right hcmp, hp.1.1, hp.1.2, hcod]; exact ⟨mb₁, mb₂, rfl⟩
      | _ => exact nomatch hp
    | _ => exact nomatch hp

private theorem opTyShape_of_declDefnRunJ_top {env : Env .anon} {r : Ix.Kernel.Role}
    {ty val : Expr .anon} {hint : ReducibilityHint}
    (hop : r ∈ ordinaryOpRoles)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env (.defnDecl ⟨.role r, [], ty⟩ val hint)
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env.consts⟩) :
    RoleOps.OpTyShape (.role r) ty := by
  have hok := natOpStoredOk_of_declDefnRunJ_top hop hrun
  unfold Ix.Kernel.natOpStoredOk at hok
  simp only [Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte,
    Bool.and_eq_true] at hok
  exact opTyShape_of_natOpTyPinned_top hok.2

/-- **Store-polymorphic operation role-unit step** (`r ∈ ordinaryOpRoles`): produces a single
`(ty, val)` satisfying BOTH `OrdinaryOpRoleStep` (including `DeclRunJ`, `Reads`, `StoredAs`,
`natOpStoredOk`) AND `Decl.UniformPrefixInv E t (Binding.topLim g)` for EVERY `E` with
`RecordsFor (Rs (g + 1)) E`. -/
theorem opRoleStep_prefix_allStores {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {R₁ Ec : Ixon.Env} {env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hop : r ∈ ordinaryOpRoles) (ha : t.addressOf? r = some a)
    (hEc : RecordsFor (Rs (g + 1)) Ec)
    (hst : StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (Binding.topLim g) env₁)
    (hpre : RoleOps.WfPrefix env₁ (.role r))
    (hstored : ∀ c, recordOf E₀ a = some c → Decl.UsedRefsStored t env₁ c)
    (hcertRef : ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      UsedRef E₀ thm x → x ≠ a →
      (Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
        ∃ (cx : Ixon.Constant) (r' : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          recordOf E₀ x = some cx ∧ (∀ ms, cx.info ≠ .muts ms) ∧ InLogic cx ∧
          (∀ cb, recordOf E₀ (Ix.Cert.ownerOf x cx) = some cb → InLogic cb) ∧
          r'.addr = x ∧ r'.c = cx) →
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hrecR' : recordOf (Rs (g + 1)) a = recordOf E₀ a)
    (hblobsR' : (Rs (g + 1)).blobs = E₀.blobs) :
    ∃ (ty val : Expr .anon),
      env₁.find? (.role r) = none ∧
      Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val .opaque) ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
        (.defnDecl ⟨.role r, [], ty⟩ val .opaque)
        ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ ∧
      (∃ ci₀, Reads t (Rs (g + 1)) a ci₀ ∧
        StoredAs (.defnInfo ⟨.role r, [], ty⟩ val .opaque) ci₀) ∧
      (∃ c d, recordOf (Rs (g + 1)) a = some c ∧ c.info = .defn d) ∧
      Ix.Kernel.natOpStoredOk ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ (.role r) = true ∧
      (r = .natAdd → Ix.Kernel.Rules.natAddTyOk
        ((⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ : Env .anon).find?
          Ix.Kernel.natAddName) = true) ∧
      (∀ E, RecordsFor (Rs (g + 1)) E →
        Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₁ →
        Decl.UniformPrefixInv.{u} E t (Binding.topLim g)
          ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩) := by
  have hlimEq : Binding.topLim g = some (RoleVal.groupValLimit g) := Binding.topLim_valLimit hg80
  rw [hlimEq] at hUp ⊢
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  -- Step 1: Run `ordinaryOpRoleStep_of_uniformPrefix` to obtain `(c, d)` and `OpTyShape (.role r) ty₁`.
  have hOpStep := ordinaryOpRoleStep_of_uniformPrefix (R₁ := R₁) hrun h6 hg80 hgrp hop ha hEc hst
    hUp hpre hstored hcertRef
  obtain ⟨ty₁, val₁, hint₁, hfresh₁, -, hrun₁, ⟨ci₁, hreads₁, hsto₁⟩, ⟨c, d, hcR', hinfo⟩⟩ :=
    hOpStep hUp.envInv
  have hsh₁ : RoleOps.OpTyShape (.role r) ty₁ := opTyShape_of_declDefnRunJ_top hop hrun₁
  have hcE : recordOf E₀ a = some c := hrecR'.symm.trans hcR'
  have hcEc : recordOf Ec a = some c :=
    (recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
  -- Extract `d.kind = .defn`, `d.lvls.toNat = 0`, `InLogic c`, `ty₀`, `val₀`, `Annotates ty₁ ty₀`.
  obtain ⟨c₁, hc₁, hrr₁⟩ := hreads₁
  have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hcR')
  rw [hcc₁, hinfo] at hrr₁
  obtain ⟨hlogic, ty₀₁, val₀₁, hty₀₁, hvl₀₁, hdsh₁⟩ := hrr₁
  have hkind : d.kind = .defn := by
    cases hk : d.kind with
    | defn => rfl
    | thm =>
      rw [hk] at hdsh₁; simp [IxVM.Consistency.DefnShape] at hdsh₁
      subst hdsh₁; exact absurd hsto₁.2 (by simp)
    | opaq =>
      rw [hk] at hdsh₁; simp [IxVM.Consistency.DefnShape] at hdsh₁
      subst hdsh₁; exact absurd hsto₁.2 (by simp)
  rw [hkind] at hdsh₁
  obtain ⟨hint₀₁, rfl⟩ := hdsh₁
  obtain ⟨⟨-, hlp0₁, hannT₁⟩, _, _⟩ := hsto₁
  have hlv0 : d.lvls.toNat = 0 := by
    have hlen := congrArg List.length hlp0₁
    dsimp only [ConstantInfo.toConstantVal] at hlen
    simp only [List.length_nil, List.length_range] at hlen
    exact hlen.symm
  -- Step 2: Obtain `CheckedLimAt` from `hval.lim_walks` and canonically annotate `(ty, val)`.
  have hwr : RoleVal.roleWalksBound r = true := by
    rw [← Claim.walkedRole_eq_roleWalksBound]; exact op_walked_top r hop
  obtain ⟨a₂, recs, ha₂, -, hmem⟩ := RoleVal.ValidateRoleIn.lim_walks hval (Or.inl hwr)
  have e₂ : a₂ = a := Option.some.inj (ha₂.symm.trans ha)
  rw [e₂] at hmem
  obtain ⟨ra, _, hraA⟩ := List.mem_map.mp hmem
  have hraE : recordOf E₀ a = some ra.c := by
    have h1 := Claim.recordOf_hashed hS hH ra.hhashed ra.hsz ra.hde ra.hdeExact
    rw [ra.hblake, hraA] at h1; exact h1
  have hrac : ra.c = c := Option.some.inj (hraE.symm.trans hcE)
  have hchk : Claim.CheckedLimAt calls bAddr t a (some (RoleVal.groupValLimit g)) := by
    rcases ra.hchecked with ⟨ms, hms, -⟩ | hc
    · rw [hrac, hinfo] at hms; cases hms
    · rw [← hraA]; exact hc
  have hrecA : Ix.Cert.recordAt E₀ a = some c := by
    rw [← hS.recordOf_eq_recordAt]; exact hcE
  have hstC : Decl.UsedRefsStored t env₁ c := hstored c hcE
  obtain ⟨ty₀, val₀, ty, val, hty, hvl, h1, h2, h3, h4, hcT, hcV, hannT, hannV, hcheck⟩ :=
    checkedLimAt_defn_canon_top ht hrun.bounded hS hrecA hinfo hlogic hkind hchk Ec hstC
  have htyEq : ty₀ = ty₀₁ := by
    rw [hblobsR'] at hty₀₁
    exact Except.ok.inj (hty.symm.trans hty₀₁)
  subst htyEq
  have hsh : RoleOps.OpTyShape (.role r) ty :=
    opTyShape_of_annotates_top hsh₁ hannT₁ hannT
  have hrange : List.range d.lvls.toNat = [] := by rw [hlv0]; rfl
  have hgood : Core.Good ⟨Ec, env₁, t, none⟩ calls := hst.good env₁ none
  have hfront : RoleOps.OpFront env₁ ty val ty val :=
    IxVM.Refinement.Binding.OpRefine.opFront_of_checkedLim_core (k := Ix.Kernel.Key.role r)
      (ty₀ := ty₀) (val₀ := val₀) (ty := ty) (val := val) (hn := .opaque) hUp.scopedCoreFacts
      (hcheck .opaque) hgood
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
  have hblobEc : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b :=
    fun x b hx => hEc.2.2.1 x b (by rw [hblobsR']; exact hx)
  have h4' : val₀.allLevelParamsDefined [] = true := by rw [hrange] at h4; exact h4
  have hcV' : LoadedReads.canonAnn c [] (0 + 1) d.value val₀ = some val := by
    rw [hrange] at hcV; exact hcV
  have hstruct : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames →
      ∀ eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey),
        IxVM.Refinement.Binding.OpRefine.EqObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val eq :=
    fun hmem eq heq =>
      eqObs_of_validateRole ht hval hop ha hcEc hblobEc hgood hinfo hlv0 hlogic hvl h3 h4'
        hcV' hstC hpre hmem eq heq
  have hwf : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames →
      ∃ proofs : List KExpr, List.Forall₂ (fun st P =>
        P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧ Decl.noLetExpr P = true ∧
          P.allLevelParamsDefined [] = true ∧
          IxVM.Refinement.Binding.OpRefine.CertObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val st P)
        (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)) proofs :=
    fun hmem =>
      certObs_of_validateRole ht hS hH hval hop ha hcEc hblobEc hgood hUp.envInv.storeInv.store
        hinfo hlv0 hlogic hvl h3 h4' hcV' hstC hpre hcertRef hmem
  have hdefnRun : DeclDefnRunJ rulesJ env₁ ⟨.role r, [], ty⟩ val .opaque
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    IxVM.Refinement.Binding.OpRefine.opChecked_declDefnRunJ_of_obs_core hop hpre hUp.scopedCoreFacts
      hfront hsh hstruct hwf .opaque
  have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
      (.defnDecl ⟨.role r, [], ty⟩ val .opaque)
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    declDefnRunJ_self_of_annot hdefnRun
  have hreads : Reads t (Rs (g + 1)) a (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque) := by
    refine ⟨c, hcR', ?_⟩
    rw [hinfo]
    show InLogic c ∧ ∃ ty_r val_r,
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty_r ∧
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.value = .ok val_r ∧
      IxVM.Consistency.DefnShape d.kind ⟨keyOf t a, List.range d.lvls.toNat, ty_r⟩ val_r
        (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque)
    refine ⟨hlogic, ty₀, val₀, by rw [hblobsR']; exact hty, by rw [hblobsR']; exact hvl, ?_⟩
    have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
    rw [hkind, hrange, hkeya']; exact ⟨.opaque, rfl⟩
  have hsto : StoredAs (.defnInfo ⟨.role r, [], ty⟩ val .opaque)
      (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque) :=
    ⟨⟨rfl, rfl, hannT⟩, hannV, rfl⟩
  obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux (Or.inl ⟨_, _, _, rfl⟩) hreads
  have hna : Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val .opaque) := by
    refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton.mp hci]
    exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hannT hrT, annotates_refsIn hannV hrV⟩
  have hnt : ∀ T : KKey, (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName T := fun T => by
    rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a)
  refine ⟨ty, val, hfresh₁, hna, hrun', ⟨_, hreads, hsto⟩, ⟨c, d, hcR', hinfo⟩,
    natOpStoredOk_of_declDefnRunJ_top hop hrun',
    fun hadd => by
      subst hadd
      exact RoleOps.natAddTyOk_installed hpre.op.natLit hfront hsh .opaque,
    fun E hE hUpE => ?_⟩
  have hcE' : recordOf E a = some c :=
    (recordOf_eq_recordAt_of_decoded hE.1 a).trans (hE.2.1 a c hcR')
  have hblobE : ∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b :=
    fun x b hx => hE.2.2.1 x b (by rw [hblobsR']; exact hx)
  have hrl := LoadedReads.reloadsAs_defn_cons (E := E₀) (E' := E) (env := env₁) ht hcE' hinfo
    hlogic hblobE hty hvl h1 h2 h3 h4 hstC
    (LoadedReads.canonDefn_eq (key := keyOf t a) (hn := .opaque) hcT hcV)
  have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
  rw [hkind, hrange, hkeya'] at hrl
  exact hUpE.cons_value (a₀ := a) hkeya.symm hfresh₁ hnt
    (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (fun _ h => nomatch h) hna hrun' hrl

private theorem stdAxiom_pin_eq_top {env : Env .anon} {r : Ix.Kernel.Role}
    {lps₁ lps₂ : List LevelParam} {ty₁ ty₂ : Expr .anon}
    (hstd : r ∈ standardAxioms)
    (h1 : Ix.Kernel.stdAxiomOk env ⟨.role r, lps₁, ty₁⟩ = true)
    (h2 : Ix.Kernel.stdAxiomOk env ⟨.role r, lps₂, ty₂⟩ = true) :
    lps₁ = lps₂ ∧ ty₁.erasePw = ty₂.erasePw := by
  have hcases : r = .propext ∨ r = .choice := by
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hstd; exact hstd
  rcases hcases with rfl | rfl
  · simp only [Ix.Kernel.stdAxiomOk, ↓reduceIte, Bool.and_eq_true] at h1 h2
    have hp1 := h1.2; have hp2 := h2.2
    unfold Ix.Kernel.ConstantVal.matchesPin at hp1 hp2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp1 hp2
    exact ⟨hp1.1.2.trans hp2.1.2.symm, hp1.2.trans hp2.2.symm⟩
  · have hne : (Ix.Kernel.choiceName : KKey) ≠ Ix.Kernel.propextName := by decide
    simp only [Ix.Kernel.stdAxiomOk, hne, ↓reduceIte, Bool.and_eq_true] at h1 h2
    have hp1 := h1.2; have hp2 := h2.2
    unfold Ix.Kernel.ConstantVal.matchesPin at hp1 hp2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp1 hp2
    exact ⟨hp1.1.2.trans hp2.1.2.symm, hp1.2.trans hp2.2.symm⟩

private theorem stdAxiomOk_of_declAxiomRunJ_top {env : Env .anon} {r : Ix.Kernel.Role}
    {lps : List LevelParam} {ty : Expr .anon}
    (_hstd : r ∈ standardAxioms)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env (.axiomDecl ⟨.role r, lps, ty⟩)
      ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env.consts⟩) :
    Ix.Kernel.stdAxiomOk env ⟨.role r, lps, ty⟩ = true := by
  have hneLen : (⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env.consts⟩ : Env .anon) ≠ env := by
    intro h; have hlen := congrArg (fun e : Env .anon => e.consts.length) h; simp at hlen
  rcases hrun with ⟨-, heq⟩ | ⟨type', hcv, hArm⟩
  · exact absurd heq hneLen
  · rcases hArm with ⟨hok, henv⟩ | ⟨-, -, -, -, heq⟩
    · injection henv with h1; injection h1 with h2 _
      injection h2 with hcvEq
      injection hcvEq with _ _ htyEq
      rw [htyEq]; exact hok
    · exact absurd heq hneLen

private theorem erasePw_eq_of_annotates_top :
    ∀ {e₁ e₂ e : Expr .anon}, Annotates e₁ e → Annotates e₂ e → e₁.erasePw = e₂.erasePw
  | _, _, _, .bvar, .bvar => rfl
  | _, _, _, .fvar h1, .fvar h2 => by
    simp only [Ix.Kernel.Expr.erasePw, erasePw_eq_of_annotates_top h1 h2]
  | _, _, _, .sort, .sort => rfl
  | _, _, _, .const, .const => rfl
  | _, _, _, .lit, .lit => rfl
  | _, _, _, .app hf1 ha1, .app hf2 ha2 => by
    simp only [Ix.Kernel.Expr.erasePw, erasePw_eq_of_annotates_top hf1 hf2,
      erasePw_eq_of_annotates_top ha1 ha2]
  | _, _, _, .lam (m' := m1) ht1 hb1, .lam (m' := m2) ht2 hb2 => by
    simp only [Ix.Kernel.Expr.erasePw, erasePw_eq_of_annotates_top ht1 ht2,
      erasePw_eq_of_annotates_top hb1 hb2, Subsingleton.elim m1.display m2.display]
  | _, _, _, .forallE (m' := m1) ht1 hb1, .forallE (m' := m2) ht2 hb2 => by
    simp only [Ix.Kernel.Expr.erasePw, erasePw_eq_of_annotates_top ht1 ht2,
      erasePw_eq_of_annotates_top hb1 hb2, Subsingleton.elim m1.display m2.display]
  | _, _, _, .proj h1, .proj h2 => by
    simp only [Ix.Kernel.Expr.erasePw, erasePw_eq_of_annotates_top h1 h2]
  | _, _, _, .letE h1, .letE h2 => erasePw_eq_of_annotates_top h1 h2

private theorem stdAxiomOk_of_erasePw_eq_top {env : Env .anon} {r : Ix.Kernel.Role}
    {lps : List LevelParam} {ty₁ ty₂ : Expr .anon}
    (h1 : Ix.Kernel.stdAxiomOk env ⟨.role r, lps, ty₁⟩ = true)
    (heq : ty₂.erasePw = ty₁.erasePw) :
    Ix.Kernel.stdAxiomOk env ⟨.role r, lps, ty₂⟩ = true := by
  unfold Ix.Kernel.stdAxiomOk Ix.Kernel.ConstantVal.matchesPin at h1 ⊢
  simp only [heq] at h1 ⊢
  exact h1

private theorem get_ci_axio_canon_raw_top {t : RoleTable} (ht : t.check = .ok ()) {E : Ixon.Env}
    {cs : List (Call F)} (hnc : ¬ View.HashedCollision { env := E } [] cs)
    {a : Aiur.Library.Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Aiur.Library.Bytes.RepAddressRef Core.addrTy h a addr)
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs) {c : Ixon.Constant}
    {ax : Ixon.Axiom} (hrec : recordOf E (Core.ixAddr a) = some c)
    (hinfo : c.info = .axio ax) {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) c id (fun _ => none)).read ax.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ax.lvls.toNat) = true) :
    ∃ (ty' : Expr .anon) (tyPtr : SourceValue F)
      (blobs : List (_root_.Address × ByteArray)),
      LoadedReads.canonAnn c (List.range ax.lvls.toNat) 0 ax.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      (∃ u, loadValue h' ptr =
        .ok (.construct Core.kciEnum "Axiom" [.field (ax.lvls.toNat : F), tyPtr, u])) ∧
      ax.lvls.toNat < 4294967296 ∧
      Ingress.RawConvExpr c.refs.toList [] c.univs.toList c.sharing.toList blobs h' 4294967295
        ax.typ tyPtr ∧
      Decl.TmCExact (Core.keyOf t) h' ty' tyPtr := by
  obtain ⟨rawBytes, c', hh, haddr, hex, hres⟩ := Ingress.get_ci_trace_spec ha ev
  obtain ⟨lc, hget, hdec⟩ : ∃ lc, E.consts.get? (Core.ixAddr a) = some lc ∧
      Ixon.deConstantExact lc.rawBytes = .ok c := by
    unfold recordOf at hrec
    cases hg : E.consts.get? (Core.ixAddr a) with
    | none => rw [hg] at hrec; cases hrec
    | some lc =>
      rw [hg] at hrec
      dsimp only [Option.bind] at hrec
      cases hd : Ixon.deConstantExact lc.rawBytes with
      | error e => rw [hd] at hrec; cases hrec
      | ok c0 =>
        rw [hd] at hrec
        have hc0 : c0 = c := Option.some.inj hrec
        exact ⟨lc, rfl, by rw [← hc0]; exact hd⟩
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
  obtain ⟨hnlvls, tyPtr, plan, hv, rty, hp, hl⟩ := htr
  subst hv
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  obtain ⟨ty', hcT, hannT, htmT⟩ :=
    LoadedReads.annotation_canon_exact ht hnlvls (fun _ _ _ _ h => by cases h) hagree rty built hp
      hl hty hty_lbb hty_def
  rw [Decl.posOf_range] at htmT
  exact ⟨ty', tyPtr, blobs, hcT, hannT, ⟨_, hld⟩, hnlvls, rty, htmT⟩

private theorem stdAxiom_specs_top :
    ∀ r ∈ standardAxioms,
      (Ix.Kernel.reservedBasisNames : List KKey).contains (.role r) = false ∧
      IxVM.Consistency.inertKey (.role r) = false ∧
      ∃ T₀, IxVM.Refinement.Binding.specTypeRaw r = some T₀ ∧
        T₀.constsResolveBy (fun k => (stdAxiomNeeds r).any fun r' => decide (k = .role r')) = true := by
  decide

/-- **Store-polymorphic standard-axiom role-unit step** (`r ∈ standardAxioms`): produces a single
`(lps, ty)` (when fresh) satisfying BOTH `OrdinaryAxiomRoleStep` (including `DeclRunJ`, `Reads`,
`StoredAs`) AND `Decl.UniformPrefixInv E t (Binding.topLim g)` for EVERY `E` with
`RecordsFor (Rs (g + 1)) E`. -/
theorem axiomRoleStep_prefix_allStores {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {Ec : Ixon.Env} {env₀ env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hstd : r ∈ standardAxioms) (ha : t.addressOf? r = some a)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env₀)
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁)
    (hadds : GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a)
    (hEc : RecordsFor (Rs (g + 1)) Ec)
    (hst : StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (Binding.topLim g) env₁)
    (hshapes : Binding.Shapes (· < g) env₁)
    (hneeds : ∀ r' ∈ stdAxiomNeeds r, (env₁.find? (.role r')).isSome = true)
    (hrecR' : recordOf (Rs (g + 1)) a = recordOf E₀ a)
    (hblobsR' : (Rs (g + 1)).blobs = E₀.blobs) :
    (∃ c ax, recordOf (Rs (g + 1)) a = some c ∧ c.info = .axio ax) ∧
    (env₁.find? (.role r) = none →
      ∃ (lps : List LevelParam) (ty : Expr .anon),
        Decl.DeclNonAux (.axiomDecl ⟨.role r, lps, ty⟩) ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
          (.axiomDecl ⟨.role r, lps, ty⟩)
          ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ ∧
        (∃ ci₀, Reads t (Rs (g + 1)) a ci₀ ∧
          StoredAs (.axiomInfo ⟨.role r, lps, ty⟩) ci₀) ∧
        (∀ E, RecordsFor (Rs (g + 1)) E →
          Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₁ →
          Decl.UniformPrefixInv.{u} E t (Binding.topLim g)
            ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩)) ∧
    (∀ ci, env₁.find? (.role r) = some ci →
      PinnedBasis ci ∨ ∃ ci₀, Reads t (Rs (g + 1)) a ci₀ ∧ StoredAs ci ci₀) := by
  have hlimEq : Binding.topLim g = some (RoleVal.groupValLimit g) := Binding.topLim_valLimit hg80
  rw [hlimEq] at hUp ⊢
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  have hAxStep := ordinaryAxiomRoleStep_of_bnd hrun h6 hg80 hgrp hstd ha hb hclos hadds
    hEc hst hUp hshapes
  obtain ⟨hrecAx, hfreshAx, holdAx⟩ := hAxStep hUp.envInv
  refine ⟨hrecAx, fun hfresh => ?_, holdAx⟩
  obtain ⟨lps₁, ty₁, -, hrun₁, ⟨ci₁, hreads₁, hsto₁⟩⟩ := hfreshAx hfresh
  have hstdOk₁ : Ix.Kernel.stdAxiomOk env₁ ⟨.role r, lps₁, ty₁⟩ = true :=
    stdAxiomOk_of_declAxiomRunJ_top hstd hrun₁
  obtain ⟨hres, hinert, T₀, hT, hstdNamed⟩ := stdAxiom_specs_top r hstd
  obtain ⟨a', raw0, c, ax, had', hsz, hh, hblk, hde, hdeE, hinfo, hsafe⟩ :=
    RoleVal.ValidateRoleIn.axiom_record hval ((RoleVal.specKind_three_iff r).mpr hstd)
  have ea : a = a' := Option.some.inj (ha.symm.trans had')
  subst ea
  have hcE : recordOf E₀ a = some c := by
    rw [← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
  have hcR' : recordOf (Rs (g + 1)) a = some c := hrecR'.trans hcE
  have hlogic : InLogic c := by unfold InLogic; rw [hinfo]; exact hsafe
  have hcEc : recordOf Ec a = some c :=
    (recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
  have htblR : Core.TableRep t h x_tbl := htbl.toTableRep
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n3 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs288
      ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev290 hc323 =>
    have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
    have hsub288 : ∀ cl ∈ cs288, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
    obtain ⟨ext_ba, a'', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
    have ea'' : a = a'' := Option.some.inj (ha.symm.trans had)
    subst ea''
    obtain ⟨b, hbr, hba⟩ := ha_m2
    have hbound45 : Bounded cs45 := RomBound.bounded_mono hrun.bounded hsub45
    obtain ⟨-, bytes, E_ld, hhash, hblake, hloadedLd, hL1⟩ :=
      Ingress.get_ci_loadedRecords_spec hbound45 hbr ev47
    have hrecA : Ix.Cert.recordAt E₀ (ixAddr b) = some c := by
      rw [← hS.recordOf_eq_recordAt, hba]; exact hcE
    obtain ⟨-, -, v, hld, hraw⟩ :=
      LoadedReads.loadedRecords_record hS hsub45 hhash hblake hL1 hrecA
    have hvv31 : v = v31 := Except.ok.inj (hld.symm.trans ld41)
    unfold Ingress.RawCIRep at hraw
    rw [hinfo] at hraw
    obtain ⟨blobs, hbt, hrawV⟩ := hraw
    have hblobR : ∀ x bs, (x, bs) ∈ blobs → (Rs (g + 1)).blobs.get? x = some bs :=
      fun x bs hm => by
        rw [hblobsR']; exact hS.blob_of_table hloadedLd hsub45 hbt x bs hm
    obtain ⟨ty₀, hty, hreads, -⟩ :=
      LoadedReads.axio_reading ht (store := recordOf (Rs (g + 1)))
        (blob := fun x => (Rs (g + 1)).blobs.get? x) hcR' hinfo hlogic
        (by have e : keyOf t a = .role r := hkeya; rw [e]; exact hinert) hblobR hrawV
    obtain ⟨hnl, tyPtr, hvV, rawT⟩ := hrawV
    match Obs.«KernelRoles::validate_standard_axiom».obs ev290 with
    | .run (m60 := b60) (m97 := b97) (cs107 := cs_es) (m128 := b128) (m164 := b164)
        (hv15 := hci) (ev72 := e72) (hm136 := hm) (ev109 := e109) (ev174 := e174)
        (ev153 := e153) (hc388 := hca) .. =>
      have hcia := (Aiur.Value.construct.inj (hvV.symm.trans (hvv31.trans hci))).2.2
      injection hcia with hnlE hcia2
      injection hcia2 with htyE hcia3
      subst hnlE
      rw [← htyE] at e72 e109 e153 hca
      have hsubW : (⟨"KernelCheck::validate_expr_well_scoped",
          [tyPtr, .field 0, .field (ax.lvls.toNat : F)], m111⟩ : Call F) ∈ calls :=
        hsub288 _ (by rw [hca]; simp)
      have hsubES : ∀ cl ∈ cs_es, cl ∈ calls := fun cl hm' =>
        hsub288 cl (by rw [hca]; simp [hm'])
      have ext32 : Heap.Extends m32 m111 :=
        ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)
      have ext60 : Heap.Extends m32 b60 := ext32.trans e72.heap_extends
      have ext128 : Heap.Extends m32 b128 := by
        rw [hm]; exact ext60.trans (Heap.Extends.snoc b60 _)
      have ext97 : Heap.Extends m32 b97 := ext128.trans e109.heap_extends
      have ext164 : Heap.Extends m32 b164 := ext97.trans e174.heap_extends
      have hhm32 : Heap.Extends h m32 := ext_ba.trans ev47.heap_extends
      obtain ⟨-, hlbb, hdef⟩ :=
        Assembly.validate_expr_well_scoped_spec hrun.bounded hnl rawT ext32 hty e72 hsubW
      have hgE : Core.Good ⟨Ec, env₁, t, none⟩ cs45 := (hst.good env₁ none).sub hsub45
      have htyEc : (exprReader t (fun x => Ec.blobs.get? x) c id (fun _ => none)).read ax.typ =
          .ok ty₀ :=
        ReaderReads.exprReader_mono (fun x b' h₁ => hEc.2.2.1 x b' h₁) hty
      obtain ⟨ty', tyPtrV, blobsV, hcanon, hann, ⟨uV, hldV⟩, -, rtyV, htm⟩ :=
        get_ci_axio_canon_raw_top ht hgE.1 hbr ev47 (by rw [hba]; exact hcEc) hinfo htyEc
          hlbb hdef
      have hvvl := (Aiur.Value.construct.inj ((Except.ok.inj (hldV.symm.trans ld41)).trans
        (hvv31.symm.trans hvV))).2.2
      injection hvvl with _ hvvl2
      injection hvvl2 with hptr _
      rw [hptr] at rtyV htm
      have htbl97 : Core.TableRep t b97 x_tbl := htblR.mono (hhm32.trans ext97)
      obtain ⟨v12, m15, cs23, ev25, heq48, -, -, -⟩ :=
        Obs.«KernelRoles::assert_type_pinned».obs e153
      subst heq48
      obtain ⟨-, T, hTrep, -⟩ := IxVM.Refinement.Binding.roleTypeRenders t r T₀ hT htwf htbl97 e174
      have hcells : ∀ x, Core.AddrIn m32 tyPtr x →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro x hin
        have h2 := IxVM.Refinement.Binding.kexpr_struct_eq_cells ((htm.mono ext164) 0 (fun _ => .sort .zero))
          (hTrep 0 (fun _ => .sort .zero)) ev25 x (IxVM.Refinement.Binding.AddrIn.mono' ext164 hin)
        obtain ⟨r', hr', hP⟩ := IxVM.Refinement.Binding.roleType_cells hT htwf htbl97 e174 x h2
        have hn := hP (fun k => (stdAxiomNeeds r).any fun r'' => decide (k = .role r'')) hstdNamed
        obtain ⟨r'', hr'', he⟩ := List.any_eq_true.mp hn
        have he' : r' = r'' := Ix.Kernel.Key.role.inj (of_decide_eq_true he)
        subst he'
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hneeds r' hr'')
        rw [Core.keyOf_of_addressOf htwf hr']; exact ⟨ci, hci⟩
      let cx : Core.ScopedCtx := Core.Ctx.stored ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩
      obtain ⟨hef, hlf⟩ := hUp.scopedCoreFacts
      have htmC : Core.TmC cx.κ b128 ty' tyPtr :=
        (Typing.TmCExact.rekey (htm.mono ext128)
          (fun x hin => by
            obtain ⟨ci, hci⟩ := hcells x
              (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hin)
            exact Core.Ctx.stored_key_of_find
              (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) hci)
          (fun x hp _ => by
            obtain ⟨ci, hci⟩ := hcells x
              (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hp.addrIn)
            exact Core.Ctx.stagedOver_projPermitted_of_find
              (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) (pre := env₁) hci)).toTmC
      have hrc128 : Core.RCRep t (some (RoleVal.groupValLimit g)) b128 x_rc :=
        Claim.RCFullRep.toRCRep (hrc.mono (hhm32.trans ext128))
      have htys : Core.TypesRep cx.κ (fun _ => .sort .zero) b128 0
          (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») b60.length) := by
        rw [hm]; exact Decl.typesRep_alloc_nil cx.κ (fun _ => .sort .zero) b60
      have hgood_c : Core.Good cx.toCtx calls := hst.good env₁ (some (RoleVal.groupValLimit g))
      obtain ⟨stype, uu, -, hinf, hred, -, -⟩ :=
        Decl.scoped_core_ensure_sort (c := cx) hrc128 htys (Decl.ghostScoped_zero _) hef hlf
          (Core.CoreGood.ofRaw (hgood_c.sub hsubES) (fun _ _ => trivial)) e109
          (htmC 0 (fun _ => .sort .zero))
      have hnfv₀ : ty₀.hasFvar = false := Assembly.memberReader_read_noFvar hty
      have hnfv' : ty'.hasFvar = false := Decl.annotates_hasFvar_false hann hnfv₀
      have hdef' : ty'.allLevelParamsDefined (List.range ax.lvls.toNat) = true :=
        Decl.validate_expr_well_scoped_spec hnl ((htm.mono ext32) 0 (fun _ => .sort .zero)) e72
      have hnoprj : (Ix.Kernel.Key.role r : KKey).isProjFnShape = false := by
        rw [← hkeya]; exact Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t a)
      have hcv : ConstantValRunJ rulesJ env₁ ⟨.role r, List.range ax.lvls.toNat, ty₀⟩ ty' :=
        ⟨by show (env₁.find? (Ix.Kernel.Key.role r)).isNone = true; rw [hfresh]; rfl, hres,
          hnoprj, Decl.levelParam_nodup_of_nodup List.nodup_range, hlbb, hnfv₀,
          Decl.annot_of_annotates hann hnfv₀ hlbb 0, hdef',
          Decl.infer_constsResolve hinf hef.store hnfv', stype, uu, hinf, hred⟩
      -- Transfer `stdAxiomOk` from `hstdOk₁` via `Annotates` (`hreads₁` vs `hreads`).
      obtain ⟨c₁, hc₁, hrr₁⟩ := hreads₁
      have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hcR')
      rw [hcc₁, hinfo] at hrr₁
      obtain ⟨-, -, ty₀₁, hty₀₁, rfl⟩ := hrr₁
      have hty₀Eq : ty₀ = ty₀₁ := Except.ok.inj (hty.symm.trans hty₀₁)
      subst hty₀Eq
      obtain ⟨⟨-, hlpsEq, hann₁⟩, -⟩ := hsto₁
      dsimp only [ConstantInfo.toConstantVal] at hlpsEq hann₁
      have hstdok : Ix.Kernel.stdAxiomOk env₁ ⟨.role r, List.range ax.lvls.toNat, ty'⟩ = true := by
        rw [← hlpsEq]
        exact stdAxiomOk_of_erasePw_eq_top hstdOk₁ (erasePw_eq_of_annotates_top hann hann₁)
      have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
          (.axiomDecl ⟨.role r, List.range ax.lvls.toNat, ty'⟩)
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩ :=
        Or.inr ⟨ty', constantValRunJ_self_of_annot hcv, Or.inl ⟨hstdok, rfl⟩⟩
      have hreads' : Reads t (Rs (g + 1)) a (.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty₀⟩) := by
        have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
        rw [hkeya'] at hreads; exact hreads
      obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inr ⟨_, rfl⟩)) hreads'
      have hna : Decl.DeclNonAux (.axiomDecl ⟨.role r, List.range ax.lvls.toNat, ty'⟩) := by
        unfold Decl.DeclNonAux
        simp only [IxVM.Consistency.installs]
        split
        · simp
        · refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
          rw [List.mem_singleton.mp hci]
          exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hann hrT, trivial⟩
      have hnt : ∀ T : KKey, (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName T := fun T => by
        rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a)
      have hext : EnvExt env₁
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩ :=
        EnvExt.cons hfresh (fun _ => hnt _)
      refine ⟨List.range ax.lvls.toNat, ty', hna, hrun', ⟨_, hreads', ⟨⟨rfl, rfl, hann⟩, trivial⟩⟩,
        fun E hE hUpE => ?_⟩
      have hcE' : recordOf E a = some c :=
        (recordOf_eq_recordAt_of_decoded hE.1 a).trans (hE.2.1 a c hcR')
      have htyE : (exprReader t (fun x => E.blobs.get? x) c id (fun _ => none)).read ax.typ =
          .ok ty₀ :=
        ReaderReads.exprReader_mono (fun x b' h₁ => hE.2.2.1 x b' h₁) hty
      have hreload : Decl.ReloadsAs E t
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩
          (.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) := by
        intro addr ptr h₁ h₁' cs₁ a₁ ev₁ hgood₁ ha₁ hkey₁
        have hk : keyOf t (ixAddr a₁) = keyOf t a := hkey₁.trans hkeya.symm
        have hka : ixAddr a₁ = a := Assembly.keyOf_injective ht hk
        have hrecE : recordOf E (ixAddr a₁) = some c := by rw [hka]; exact hcE'
        obtain ⟨ty'', tyPtr'', blobs'', hcanon'', -, ⟨u'', hld''⟩, hnl'', rty'', htm''⟩ :=
          get_ci_axio_canon_raw_top ht hgood₁.1 ha₁ ev₁ hrecE hinfo htyE hlbb hdef
        have ety : ty'' = ty' := Option.some.inj (hcanon''.symm.trans hcanon)
        rw [ety] at htm''
        have hvr : Decl.ValRepExact (Core.keyOf t) h₁' (.field (ax.lvls.toNat : F)) tyPtr''
            (⟨.role r, List.range ax.lvls.toNat, ty'⟩ : ConstantVal .anon) := by
          have hlen : ax.lvls.toNat = (List.range ax.lvls.toNat).length := by simp
          exact ⟨congrArg (fun m : Nat => Aiur.Value.field (m : F)) hlen, by simpa using hnl'',
            by simp, by rw [Decl.posOf_range]; exact htm''⟩
        refine ⟨_, hld'', .axio (Core.ValRep.rekey hvr.toValRep (fun x hin => ?_) (fun x hp _ => ?_))⟩
        · obtain ⟨y, hy, hxy⟩ := IxVM.Refinement.Binding.RawConvExpr.cells_of_twin rty'' rtyV x hin
          obtain ⟨ci, hci⟩ := hcells y hy
          rw [hxy] at hci
          exact Core.Ctx.stored_key_of_find
            (c := ⟨E, ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩, t, none⟩)
            (hext.find hci)
        · obtain ⟨y, hy, hxy⟩ := IxVM.Refinement.Binding.RawConvExpr.cells_of_twin rty'' rtyV x hp.addrIn
          obtain ⟨ci, hci⟩ := hcells y hy
          rw [hxy] at hci
          exact Core.Ctx.stagedOver_projPermitted_of_find
            (c := ⟨E, ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩, t, none⟩)
            (pre := ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩)
            (hext.find hci)
      exact hUpE.cons_value (a₀ := a) hkeya.symm hfresh hnt
        (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
        (fun _ h => nomatch h) hna hrun' hreload
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
    have hk3 : RoleVal.roleSpecKindNat r = 3 := (RoleVal.specKind_three_iff r).mpr hstd
    rw [hk3] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)

/-! ## Section 6: Prefix-Threaded Typing Fold over `WalkTop` and `ordinary_typingSpecPrefix_of_hooks` -/

/-- Prefix-threaded plain unit step over `OrdinaryStepInv.{u} t Ec lim`. -/
def PrefixUnitStep (t : RoleTable) (Ec : Ixon.Env) (lim : Option Nat) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant) : Prop :=
  ∀ {Reg : NativeFam .anon → Prop} {env : Env .anon},
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ (new : List (ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      OrdinaryStepInv.{u} t Ec lim Reg' ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)

/-- Prefix-threaded modeled family block step over `OrdinaryStepInv.{u} t Ec lim`. -/
def PrefixFamilyStep (t : RoleTable) (Ec : Ixon.Env) (lim : Option Nat) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∀ {Reg : NativeFam .anon → Prop} {env : Env .anon},
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, UsedRef E₀ rb x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    ∃ (new : List (ConstantInfo .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      OrdinaryStepInv.{u} t Ec lim Reg ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ x, ConstAddrOf rb crb x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s)

/-- Prefix-threaded twin recursor block step over `OrdinaryStepInv.{u} t Ec lim`. -/
def PrefixTwinStep (t : RoleTable) (Ec : Ixon.Env) (lim : Option Nat) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∀ {Reg : NativeFam .anon → Prop} {env : Env .anon},
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    OrdinaryStepInv.{u} t Ec lim Reg env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ (new : List (ConstantInfo .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      EnvExt env ⟨new ++ env.consts⟩ ∧
      OrdinaryStepInv.{u} t Ec lim Reg ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)

/-- Running invariant of the prefix-threaded typing fold over `OrdinaryStepInv`. -/
structure OrdinaryPrefixFoldInv (t : RoleTable) (E₀ R Ec : Ixon.Env) (lim : Option Nat)
    (env : Env .anon) : Prop where
  stepInv : ∃ Reg : NativeFam .anon → Prop, OrdinaryStepInv.{u} t Ec lim Reg env
  prov : ∀ ci ∈ (claimedEnv env).consts,
    (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci

/-- The prefix-threaded typing fold as an `OrdinaryUnitFold`, sharing the exact `Stored`, `Post`,
`owns`, `needs`, and `rank` fields of `OrdinaryComposed.ordinaryFold`. -/
def ordinaryPrefixFold (t : RoleTable) (E₀ R Ec : Ixon.Env) (lim : Option Nat)
    (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address) :
    OrdinaryUnitFold (Env .anon) _root_.Address _root_.Address where
  Inv := OrdinaryPrefixFoldInv.{u} t E₀ R Ec lim
  Ext := fun env env' => ∀ ci ∈ env.consts, ci ∈ env'.consts
  Stored := StoredAt t
  Post := fun A env => ∀ x, OrdinaryOwns E₀ fam A x →
    ∃ ci ∈ env.consts, ci.name = keyOf t x ∧
      KeptIn t (storeOver E₀ R) (blobOver E₀ R) x ci
  owns := OrdinaryOwns E₀ fam
  needs := OrdinaryNeeds E₀ fam twin
  rank := rank
  ext_refl := fun _ _ h => h
  ext_trans := fun h₁ h₂ ci hci => h₂ ci (h₁ ci hci)
  stored_mono := fun _ h hx => by
    obtain ⟨ci, hci, hname⟩ := hx
    exact ⟨ci, h ci hci, hname⟩
  post_mono := fun _ h hp x hx => by
    obtain ⟨ci, hci, hname, hk⟩ := hp x hx
    exact ⟨ci, h ci hci, hname, hk⟩

private theorem eq_of_name_eq_top {l : List (ConstantInfo .anon)}
    (hnd : (l.map (·.name)).Nodup) {ci₁ ci₂ : ConstantInfo .anon}
    (h₁ : ci₁ ∈ l) (h₂ : ci₂ ∈ l) (hname : ci₁.name = ci₂.name) : ci₁ = ci₂ := by
  induction l with
  | nil => cases h₁
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd (hname ▸ List.mem_map_of_mem h₂') hnd.1
    · exact absurd (hname.symm ▸ List.mem_map_of_mem h₁') hnd.1
    · exact ih hnd.2 h₁' h₂'

private theorem projInfo_of_aux_top {ci : ConstantInfo .anon}
    (haux : ∃ k s, ci.name = .aux k s) (hkeep : isModelAux ci = false) :
    ∃ tbl, ci = .projInfo tbl := by
  obtain ⟨k, s, hname⟩ := haux
  cases ci with
  | projInfo tbl => exact ⟨tbl, rfl⟩
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
    cases s with
    | projTable =>
      -- Non-`projInfo` constants with `.aux _ .projTable` cannot arise from `Key.aux` unless `isModelAux`
      -- is false on `.projTable`; check directly: `isModelAux` is `true` for `.aux _ .model` and `false`
      -- for `.aux _ .projTable`? Wait: `isModelAux` is `true` for ALL `.aux` EXCEPT `projInfo`!
      simp [isModelAux, hname] at hkeep
    | _ => simp [isModelAux, hname] at hkeep

private theorem topGraph_constAddr_cases_top {t : RoleTable} {E₀ : Ixon.Env}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hG : TopGraph t E₀ seeds Top rank) {A x : _root_.Address} {c : Ixon.Constant}
    (hT : Top A) (hc : recordOf E₀ A = some c) (hx : ConstAddrOf A c x) :
    (x = A ∧ Standalone c) ∨
      (IsBlock c ∧ ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A) := by
  rcases hx with h | ⟨ms, i, m, hms, hm, hxm⟩
  · exact Or.inl h
  · obtain ⟨hmem, hctor⟩ := hG.members A c ms hT hc hms i m hm
    rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
    · exact Or.inr ⟨⟨ms, hms⟩, _, hmem, memberProjection_isProj A i m,
        ownerOf_memberProjection _ A i m⟩
    · exact Or.inr ⟨⟨ms, hms⟩, _, hctor ind j hind hj, constructorProjection_isProj A i j,
        ownerOf_constructorProjection _ A i j⟩

private theorem standing_stored_top {t : RoleTable} {R : Ixon.Env} {envT : Env .anon}
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    {r : Ix.Kernel.Role} {a : _root_.Address}
    (hr : r ∈ standingRoles)
    (ha : t.addressOf? r = some a) : StoredAt t envT a := by
  have hrg : r ∈ roleGroup (Ix.SpecDigest.groupOf r) := by
    simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r
  have hkey : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
  have hcase : r ∈ standardAxioms ∨ r ∈ IxVM.Consistency.preludeRoles := by
    simp only [standingRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfind : ∃ ci, envT.find? (.role r) = some ci := by
    rcases hcase with hs | hp
    · obtain ⟨ci, hf, _⟩ := hshape.kept _ r a trivial hrg (Or.inr hs) ha; exact ⟨ci, hf⟩
    · obtain ⟨ci, hf, _⟩ := hshape.preludeKept _ r a trivial hrg hp ha; exact ⟨ci, hf⟩
  obtain ⟨ci, hf⟩ := hfind
  exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩

private theorem ordinary_owner_of_top_const_top {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {fam twin : _root_.Address → Option _root_.Address} {us : List _root_.Address}
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A)
    {D x : _root_.Address} {cb : Ixon.Constant}
    (hT : Top D) (hcb : recordOf E₀ D = some cb) (hlog : InLogic cb)
    (hx : ConstAddrOf D cb x) (hst : ¬ StoredAt t envT x) :
    ∃ b ∈ us, OrdinaryOwns E₀ fam b x ∧ rank b ≤ rank D := by
  rcases Classical.em (∃ B, fam B = some D) with ⟨B, hB⟩ | hne
  · obtain ⟨hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩ := hF.famUnit B D hB
    exact ⟨B, (hus B).mpr ⟨hF.famBlock B D hB, hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩,
      ⟨cB, hcB, Or.inr ⟨D, cb, hB, hcb, hx⟩⟩, Nat.le_of_lt (hF.famAfter B D hB hT)⟩
  · exact ⟨D, (hus D).mpr ⟨hT, fun B hB => hne ⟨B, hB⟩, cb, hcb, hlog, x, hx, hst⟩,
      ⟨cb, hcb, Or.inl hx⟩, Nat.le_refl _⟩

private theorem storedAt_of_find_isSome_top {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    (h : (env.find? (keyOf t x)).isSome = true) : StoredAt t env x := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  exact ⟨ci, Env.find?_mem hci, Env.find?_name hci⟩

private theorem storesAgree_of_noCollision_top {calls : List (Call F)} {V : View}
    {extra : List ByteArray} {R E₀ : Ixon.Env}
    (hload : LoadedBy calls E₀) (hnc : ¬ CollisionWith V extra R calls) :
    StoresAgree R E₀ := by
  refine ⟨fun x c₁ c₂ hE hR => ?_, fun x b₁ b₂ hE hR => ?_⟩
  · unfold recordOf at hR hE
    cases h1 : R.consts.get? x with
    | none => rw [h1] at hR; cases hR
    | some lc₁ =>
      cases h2 : E₀.consts.get? x with
      | none => rw [h2] at hE; cases hE
      | some lc₂ =>
        rw [h1] at hR; rw [h2] at hE
        have hraw : lc₁.rawBytes = lc₂.rawBytes := by
          by_contra hne
          obtain ⟨hh, hbl⟩ := hload.1 x lc₂ h2
          exact hnc (Or.inr (Or.inl ⟨x, lc₁.rawBytes, lc₂.rawBytes, Or.inl ⟨lc₁, h1, rfl⟩,
            hh, fun h => hne h.symm, hbl⟩))
        simp only [Option.bind_some] at hR hE
        rw [hraw] at hR
        exact Option.some.inj (hE.symm.trans hR)
  · by_contra hne
    obtain ⟨hh, hbl⟩ := hload.2 x b₁ hE
    exact hnc (Or.inr (Or.inl ⟨x, b₂, b₁, Or.inr hR, hh, hne, hbl⟩))

private theorem ordinary_unit_fresh_top {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {fam : _root_.Address → Option _root_.Address}
    (hG : TopGraph t E₀ seeds Top rank)
    (hwhole : ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (envT.find? (keyOf t a)).isSome = true → recordOf E₀ a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E₀ B = some cb → cb.info = .muts ms →
      BlockStored t envT B ms)
    {A x : _root_.Address} {c : Ixon.Constant}
    (hU : OrdinaryUnit t envT E₀ Top fam A) (hc : recordOf E₀ A = some c)
    (hx : ConstAddrOf A c x) : ¬ StoredAt t envT x := by
  obtain ⟨hT, -, c', hc', -, x₀, hx₀, hun⟩ := hU
  have e : c = c' := Option.some.inj (hc.symm.trans hc')
  rw [← e] at hx₀
  intro hst
  rcases topGraph_constAddr_cases_top hG hT hc hx with ⟨rfl, hs⟩ | ⟨⟨ms, hms⟩, P, hP, hPp, hPo⟩
  · rcases hx₀ with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
    · exact hun hst
    · exact standalone_not_block hs ⟨ms, hms⟩
  · have hne : A ≠ x := by
      intro heq; subst heq; rw [hc] at hP
      exact proj_not_block (Option.some.inj hP ▸ hPp) ⟨ms, hms⟩
    have hblk := hwhole x A P c ms (find_isSome_of_storedAt hst) hP hPo hne hc hms
    rcases hx₀ with ⟨_, hs⟩ | ⟨ms', i, m, hms', hm, hxm⟩
    · exact standalone_not_block hs ⟨ms, hms⟩
    · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst ems
      rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
      · exact hun (storedAt_of_find_isSome_top (hblk i m hm).1)
      · exact hun (storedAt_of_find_isSome_top ((hblk i (.indc ind) hm).2 ind j rfl hj))

/-- Prefix-threaded step obligation discharge for `ordinaryPrefixFold`. -/
theorem ordinary_prefix_fold_steps {t : RoleTable} {E₀ R Ec : Ixon.Env} {lim : Option Nat}
    {envT : Env .anon} {seeds : List _root_.Address} {Top : _root_.Address → Prop}
    {rank : _root_.Address → Nat} {fam twin : _root_.Address → Option _root_.Address}
    {us : List _root_.Address}
    (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    (hroles : (t.bound.toList.map (·.1)).Nodup)
    (hwhole : ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (envT.find? (keyOf t a)).isSome = true → recordOf E₀ a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E₀ B = some cb → cb.info = .muts ms →
      BlockStored t envT B ms)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A)
    (hstep : ∀ A c, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = none → twin A = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c)
    (hstepFam : ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      PrefixFamilyStep.{u} t Ec lim envT E₀ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      PrefixTwinStep.{u} t Ec lim envT E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c) :
    (ordinaryPrefixFold.{u} t E₀ R Ec lim rank fam twin).Steps envT us := by
  intro env A hA hFI hextT hneed hfr
  obtain ⟨hT, hU, c, hc, hlog, x₀, hx₀, -⟩ := (hus A).mp hA
  obtain ⟨Reg, hstepInv⟩ := hFI.stepInv
  have hkind : UnitKind c := by
    rcases Typing.kind_cases c with hsa | hpr | hbl
    · rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | hax | hq
      · exact Or.inl ⟨d, h⟩
      · exact Or.inr (Or.inl ⟨rc, h⟩)
      · exfalso
        obtain ⟨r, hr, ha⟩ := hG.standing A c hT hc (Or.inl hax)
        exact ordinary_unit_fresh_top hG hwhole ((hus A).mp hA) hc
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hax))⟩) (standing_stored_top hshape htwf hr ha)
      · exfalso
        obtain ⟨r, hr, ha⟩ := hG.standing A c hT hc (Or.inr hq)
        exact ordinary_unit_fresh_top hG hwhole ((hus A).mp hA) hc
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr hq))⟩) (standing_stored_top hshape htwf hr ha)
    · exfalso
      rcases hx₀ with ⟨-, hs⟩ | ⟨ms, _, _, hms, -, -⟩
      · exact standalone_not_proj hs hpr
      · exact proj_not_block hpr ⟨ms, hms⟩
    · exact Or.inr (Or.inr hbl)
  have hnaxA : ∀ x, ConstAddrOf A c x → ∀ c' ax, recordOf E₀ x = some c' →
      c'.info = .axio ax → False := by
    intro x hx c' ax hc' hinfo
    rcases topGraph_constAddr_cases_top hG hT hc hx with ⟨h1, -⟩ | ⟨-, P, hP, hPp, -⟩
    · rw [h1, hc] at hc'
      have e : c = c' := Option.some.inj hc'
      rw [← e] at hinfo
      rcases hkind with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ms, h⟩ <;> (rw [h] at hinfo; cases hinfo)
    · rw [hP] at hc'
      have e : P = c' := Option.some.inj hc'
      rw [← e] at hinfo
      rcases hPp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ <;> (rw [h] at hinfo; cases hinfo)
  have hfinish : ∀ (new : List (ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop)
      (Own : _root_.Address → Prop),
      (∀ x, Own x ↔ OrdinaryOwns E₀ fam A x) →
      (new.map (·.name)).Nodup → (∀ ci ∈ new, env.find? ci.name = none) →
      OrdinaryStepInv.{u} t Ec lim Reg' ⟨new ++ env.consts⟩ →
      (∀ x, Own x → ∃ ci ∈ new, ci.name = keyOf t x ∧
        KeptIn t (storeOver E₀ R) (blobOver E₀ R) x ci) →
      (∀ ci ∈ new, (∃ x, Own x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
      ∃ s', (ordinaryPrefixFold.{u} t E₀ R Ec lim rank fam twin).Inv s' ∧
        (∀ ci ∈ env.consts, ci ∈ s'.consts) ∧
        (∀ x, OrdinaryOwns E₀ fam A x → StoredAt t s' x) ∧
        (ordinaryPrefixFold.{u} t E₀ R Ec lim rank fam twin).Post A s' ∧
        ∀ x, StoredAt t s' x → StoredAt t env x ∨ OrdinaryOwns E₀ fam A x := by
    intro new Reg' Own hOwn hnd' _ hsi' hkept hnames
    have hprov : ∀ ci ∈ (claimedEnv ⟨new ++ env.consts⟩).consts,
        (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
          ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
      intro ci hci
      obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
      rcases List.mem_append.mp hmem with hnew | hold
      · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
        · obtain ⟨ci', hci', hname', hk⟩ := hkept x hx
          have e : ci' = ci := eq_of_name_eq_top hnd' hci' hnew (hname'.trans hname.symm)
          rw [e] at hk
          exact Or.inr (Or.inr ⟨x, hk⟩)
        · exact Or.inl (projInfo_of_aux_top haux (by simpa using hkeep))
      · exact hFI.prov ci (List.mem_filter.mpr ⟨hold, hkeep⟩)
    refine ⟨⟨new ++ env.consts⟩, ⟨⟨Reg', hsi'⟩, hprov⟩, fun ci hci => List.mem_append_right _ hci,
      ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨ci, hci, hname, -⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname⟩
    · intro x hx
      obtain ⟨ci, hci, hname, hk⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname, hk⟩
    · intro x hx
      obtain ⟨ci, hci, hname⟩ := hx
      rcases List.mem_append.mp hci with hnew | hold
      · rcases hnames ci hnew with ⟨x', hx', hname'⟩ | ⟨k, s, haux⟩
        · have e : x = x' := keyOf_inj hroles (hname.symm.trans hname')
          rw [e]; exact Or.inr ((hOwn x').mp hx')
        · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s)
      · exact Or.inl ⟨ci, hold, hname⟩
  cases hfa : fam A with
  | none =>
    have hOwn : ∀ x, ConstAddrOf A c x ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · intro hx; exact ⟨c, hc, Or.inl hx⟩
      · rintro ⟨c', hc', hca | ⟨rb, -, hfb, -⟩⟩
        · exact Option.some.inj (hc.symm.trans hc') ▸ hca
        · rw [hfa] at hfb; cases hfb
    have hrefs : ∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · rcases hneed x (Or.inl ⟨hused, hok⟩) with hs | hown
        · exact Or.inl (find_isSome_of_storedAt hs)
        · exact Or.inr (Or.inl ((hOwn x).mpr hown))
      · exact Or.inr (Or.inr hok)
    have hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp hx))
    cases htw : twin A with
    | none =>
      obtain ⟨new, Reg', hnd', hfr', -, hsi', hreads, hnames⟩ :=
        hstep A c hT hU hc hlog hkind hfa htw hextT hstepInv hrefs hfresh
      exact hfinish new Reg' (ConstAddrOf A c) hOwn hnd' hfr' hsi'
        (fun x hx => by
          obtain ⟨ci, hci, ci₀, hname, hr, hsto⟩ := hreads x hx
          exact ⟨ci, hci, hname, Typing.keptIn_over_run
            ⟨fun c' ax hc' hinfo => (hnaxA x hx c' ax hc' hinfo).elim, ci₀, hr, hsto⟩⟩)
        hnames
    | some B =>
      cases hfb : fam B with
      | some rb =>
        obtain ⟨crb, rs, hR⟩ := hF.famRecord B rb hfb
        have hrbSt : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true := by
          intro x hx
          rcases hneed x (Or.inr (Or.inr ⟨B, rb, crb, htw, hfb, hR.record, hx⟩)) with hs | hown
          · exact find_isSome_of_storedAt hs
          · exfalso; exact hfr x hown (by
              -- `rb`'s constant address cannot be owned by `A` (distinct unit)
              have := hF.twinBlock A B htw
              rcases this with ⟨rb', hfb', hne, _⟩ | hnone
              · have e : rb' = rb := Option.some.inj (hfb'.symm.trans hfb)
                subst rb'
                obtain ⟨c', hc', hca | ⟨_, _, hfa', _⟩⟩ := hown
                · have e' : c' = c := Option.some.inj (hc'.symm.trans hc)
                  rw [e'] at hca
                  obtain ⟨crbA, rsA, hRA, _⟩ := hF.twinRecord A B htw
                  have eA : crbA = c := Option.some.inj (hRA.record.symm.trans hc)
                  rw [eA] at hRA
                  rcases hx with ⟨-, hs⟩ | ⟨ms1, i1, m1, hms1, hm1, hxm1⟩
                  · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
                  · rcases hca with ⟨-, hs⟩ | ⟨ms2, i2, m2, hms2, hm2, hxm2⟩
                    · exact (standalone_not_block hs ⟨rsA, hRA.muts⟩).elim
                    · have em1 : ms1 = rs := Ixon.ConstantInfo.muts.inj (hms1.symm.trans hR.muts)
                      have em2 : ms2 = rsA := Ixon.ConstantInfo.muts.inj (hms2.symm.trans hRA.muts)
                      subst em1 em2
                      rcases hxm1 with rfl | ⟨ind1, _, rfl, _, _⟩
                      · rcases hxm2 with hEq | ⟨ind2, _, rfl, _, _⟩
                        · have hP1 := hR.members i1 m1 hm1
                          have hP2 := hRA.members i2 m2 hm2
                          rw [← hEq] at hP2
                          have eP := Option.some.inj (hP1.symm.trans hP2)
                          have ho1 := ownerOf_memberProjection (memberAddr rb i1 m1) rb i1 m1
                          have ho2 := ownerOf_memberProjection (memberAddr A i2 m2) A i2 m2
                          rw [← hEq, ← eP] at ho2
                          exact absurd (ho2.symm.trans ho1) hne
                        · obtain ⟨_, hbad⟩ := hRA.recs (.indc ind2)
                            (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm2))
                          cases hbad
                      · obtain ⟨_, hbad⟩ := hR.recs (.indc ind1)
                          (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm1))
                        cases hbad
                · rw [hfa] at hfa'; cases hfa'
              · exact nomatch hfb.symm.trans hnone)
        obtain ⟨new, hnd', hfr', -, hsi', hreads, hnames⟩ :=
          hstepTwin A c B rb crb hT hc hlog htw hfb hR.record hextT hstepInv hrefs hrbSt hfresh
        exact hfinish new Reg (ConstAddrOf A c) hOwn hnd' hfr' hsi'
          (fun x hx => by
            obtain ⟨ci, hci, ci₀, hname, hr, hsto⟩ := hreads x hx
            exact ⟨ci, hci, hname, Typing.keptIn_over_run
            ⟨fun c' ax hc' hinfo => (hnaxA x hx c' ax hc' hinfo).elim, ci₀, hr, hsto⟩⟩)
          hnames
      | none =>
        obtain ⟨new, Reg', hnd', hfr', -, hsi', hreads, hnames⟩ :=
          hstepTwinStored A c B hT hc hlog htw hfb hextT hstepInv hrefs hfresh
        exact hfinish new Reg' (ConstAddrOf A c) hOwn hnd' hfr' hsi'
          (fun x hx => by
            obtain ⟨ci, hci, ci₀, hname, hr, hsto⟩ := hreads x hx
            exact ⟨ci, hci, hname, Typing.keptIn_over_run
            ⟨fun c' ax hc' hinfo => (hnaxA x hx c' ax hc' hinfo).elim, ci₀, hr, hsto⟩⟩)
          hnames
  | some rb =>
    obtain ⟨crb, rs, hR⟩ := hF.famRecord A rb hfa
    have hOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · rintro (hx | hx)
        · exact ⟨c, hc, Or.inl hx⟩
        · exact ⟨c, hc, Or.inr ⟨rb, crb, hfa, hR.record, hx⟩⟩
      · rintro ⟨c', hc', hca | ⟨rb', crb', hfb, hcrb', hrx⟩⟩
        · exact Or.inl (Option.some.inj (hc.symm.trans hc') ▸ hca)
        · have erb : rb' = rb := Option.some.inj (hfb.symm.trans hfa)
          subst erb
          have ecrb : crb' = crb := Option.some.inj (hcrb'.symm.trans hR.record)
          subst ecrb
          exact Or.inr hrx
    have hrefsA : ∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · rcases hneed x (Or.inl ⟨hused, hok⟩) with hs | hown
        · exact Or.inl (find_isSome_of_storedAt hs)
        · rcases (hOwn x).mpr hown with hca | hrx
          · exact Or.inr (Or.inl hca)
          · -- `x` is a constant address of `rb`: `UsedRef E₀ A x` cannot point into `rb`
            -- unless `x` is already owned by `A` — wait: check `hneed`!
            exfalso
            obtain ⟨P, hP, hPp, hPo⟩ : ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧
                Ix.Cert.ownerOf x P = rb := by
              rcases hrx with ⟨-, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
              · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
              · have ems : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
                subst ems
                rcases hxm with rfl | ⟨ind, _, rfl, _, _⟩
                · exact ⟨_, hR.members i m hm, memberProjection_isProj rb i m,
                    ownerOf_memberProjection _ rb i m⟩
                · obtain ⟨_, hbad⟩ := hR.recs (.indc ind)
                    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
                  cases hbad
            have hncov : ¬ Covered t x := fun hcov =>
              hF.famFresh A rb crb x hfa hR.record hrx (by
                obtain ⟨ro, had, hw⟩ := hcov
                have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
                  simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
                have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
                have hfind : ∃ ci, envT.find? (.role ro) = some ci := by
                  rcases hw with hw | ha
                  · obtain ⟨ci, hf, _⟩ := hshape.kept _ ro x trivial hrg (Or.inl (Or.inl hw)) had
                    exact ⟨ci, hf⟩
                  · have hcase : ro ∈ IxVM.Consistency.shapeAnchors ∨ ro ∈ IxVM.Consistency.preludeRoles := by
                      simp only [coveredAnchors, List.mem_cons, List.not_mem_nil, or_false] at ha
                      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    rcases hcase with hs | hp
                    · obtain ⟨ci, hf, _⟩ := hshape.kept _ ro x trivial hrg (Or.inl (Or.inr hs)) had
                      exact ⟨ci, hf⟩
                    · obtain ⟨ci, hf, _⟩ := hshape.preludeKept _ ro x trivial hrg hp had
                      exact ⟨ci, hf⟩
                obtain ⟨ci, hf⟩ := hfind
                exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩)
            rcases hG.closed A x hT hused with ⟨hTx, hlt1⟩ | hcov
            · obtain ⟨hTrb, hlt2⟩ := hG.owner x P hTx hP hPp
              rw [hPo] at hTrb hlt2
              have hlt3 := hF.famAfter A rb hfa hTrb
              omega
            · exact hncov hcov
      · exact Or.inr (Or.inr hok)
    have hrefsRb : ∀ x, UsedRef E₀ rb x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
          ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · rcases hneed x (Or.inr (Or.inl ⟨rb, hfa, hused, hok⟩)) with hs | hown
        · exact Or.inl (find_isSome_of_storedAt hs)
        · rcases (hOwn x).mpr hown with hca | hrx
          · exact Or.inr (Or.inl hca)
          · exact Or.inr (Or.inr (Or.inl hrx))
      · exact Or.inr (Or.inr (Or.inr hok))
    have hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inl hx)))
    have hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inr hx)))
    have hnaxRb : ∀ x, ConstAddrOf rb crb x → ∀ c' ax, recordOf E₀ x = some c' →
        c'.info = .axio ax → False := by
      intro x hx c' ax hc' hinfo
      rcases hx with ⟨-, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
      · have ems : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
        subst ems
        rcases hxm with rfl | ⟨ind, _, rfl, _, _⟩
        · have hP := hR.members i m hm
          rw [hP] at hc'
          have e := Option.some.inj hc'
          rw [← e] at hinfo
          cases m <;> simp [memberProjection] at hinfo
        · obtain ⟨_, hbad⟩ := hR.recs (.indc ind)
            (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
          cases hbad
    obtain ⟨new, hnd', hfr', -, hsi', hreadsA, hreadsRb, hnames⟩ :=
      hstepFam A c rb crb rs hT hc hlog hkind hfa hR hextT hstepInv hrefsA hrefsRb hfreshA hfreshRb
    exact hfinish new Reg (fun x => ConstAddrOf A c x ∨ ConstAddrOf rb crb x) hOwn hnd' hfr' hsi'
      (fun x hx => by
        rcases hx with hxA | hxRb
        · obtain ⟨ci, hci, ci₀, hname, hr, hsto⟩ := hreadsA x hxA
          exact ⟨ci, hci, hname, Typing.keptIn_over_run
            ⟨fun c' ax hc' hinfo => (hnaxA x hxA c' ax hc' hinfo).elim, ci₀, hr, hsto⟩⟩
        · obtain ⟨ci, hci, ci₀, hname, hr, hsto⟩ := hreadsRb x hxRb
          exact ⟨ci, hci, hname, Typing.keptIn_over_run
            ⟨fun c' ax hc' hinfo => (hnaxRb x hxRb c' ax hc' hinfo).elim, ci₀, hr, hsto⟩⟩)
      hnames

/-- **Prefix-threaded typing skeleton**: runs `ordinaryPrefixFold` from `OrdinaryPrefixFacts`
at `envT`, producing `ConsistentReadOver.{u} calls t R envT seeds`. -/
theorem ordinary_typing_skeleton_prefix {V : View} {extra : List ByteArray}
    {calls : List (Call F)} {t : RoleTable} {E₀ R Ec : Ixon.Env} {lim : Option Nat}
    {envT : Env .anon} {seeds : List _root_.Address}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {fam twin : _root_.Address → Option _root_.Address}
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hpf : OrdinaryPrefixFacts.{u} t (fun _ => True) R envT)
    (hEc : RecordsFor R Ec)
    (ht : t.check = .ok ())
    (hnc : ¬ CollisionWith V extra R calls) (hS : LoadedReads.RunStore calls E₀)
    (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hstep : ∀ A c, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = none → twin A = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c)
    (hstepFam : ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      PrefixFamilyStep.{u} t Ec lim envT E₀ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      PrefixTwinStep.{u} t Ec lim envT E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c) :
    ConsistentReadOver.{u} calls t R envT seeds := by
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  have hload : LoadedBy calls E₀ := hS.loaded
  have hagree : StoresAgree R E₀ := storesAgree_of_noCollision_top hload hnc
  have hwhole := hpf.facts.whole E₀ hagree
  obtain ⟨us, hus⟩ := Typing.exists_list_of_records E₀ (OrdinaryUnit t envT E₀ Top fam)
    (fun A hA => hG.record A hA.1)
  have hprov₀ : ∀ ci ∈ (claimedEnv envT).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
    intro ci hci
    rcases hshape.reading.provenance ci hci with h1 | h2 | ⟨a, hk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, Typing.keptIn_over_witness (E₀ := E₀) (R := R)
        (fun x c c' h1 h2 => hagree.1 x c c' h1 h2)
        (fun x b b' h1 h2 => hagree.2 x b b' h1 h2) hk⟩)
  obtain ⟨Reg₀, hinvReg₀, hcomp₀, hnat₀⟩ := hpf.reg
  have hUp₀ : Decl.UniformPrefixInv.{u} Ec t lim envT :=
    uniformPrefixFacts_of_carried_true hpf.prefixCarried Ec hEc lim (fun _ _ _ => trivial)
  have h₀ : OrdinaryPrefixFoldInv.{u} t E₀ R Ec lim envT :=
    ⟨⟨Reg₀, ⟨hinvReg₀, hcomp₀, hpf.hashKeyed, hUp₀, hnat₀ Ec hEc⟩⟩, hprov₀⟩
  obtain ⟨env, hinv, hext, hdone, -⟩ :=
    (ordinaryPrefixFold.{u} t E₀ R Ec lim rank fam twin).run h₀
      (ordinary_owns_apart.{u} (R := R) hG hF hus)
      (ordinary_fresh_at.{u} (R := R) hG hF hwhole hus)
      (ordinary_needs_earlier (R := R) hG hF hshape htwf hus)
      (ordinary_prefix_fold_steps hG hF hshape htwf hroles hwhole hus
        hstep hstepFam hstepTwin hstepTwinStored)
  obtain ⟨⟨RegF, hsiF⟩, hprovF⟩ := hinv
  have hinvF : UniformEnvInv.{u} t env := UniformEnvInv.ofReg hsiF.envInvReg hsiF.capsComp
  have hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts := hext
  refine ⟨E₀, env, hload, hinvF.nodup, hextT, hprovF, ?_, hinvF.model⟩
  intro a ha a' hsc
  have hTa := hG.seedsTop a ha
  obtain ⟨c, hc⟩ := hG.record a hTa
  obtain ⟨hlogc, hlogB⟩ := hG.seedLogic a ha c hc
  have hpost : ∀ (A : _root_.Address) (y : _root_.Address), A ∈ us →
      OrdinaryOwns E₀ fam A y →
      ∃ ci, env.find? (keyOf t y) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) y ci) := by
    intro A y hA hown
    obtain ⟨ci, hci, hname, hk⟩ := (hdone A hA).2 y hown
    have hf := Typing.find_of_mem_nodup hinvF.nodup hci
    rw [hname] at hf
    exact ⟨ci, hf, Or.inr hk⟩
  by_cases hst : StoredAt t envT a'
  · obtain ⟨ci, hci, hname⟩ := hst
    have hfT := Typing.find_of_mem_nodup hshape.reading.nodup hci
    rw [hname] at hfT
    have hf := Typing.find_of_mem_nodup hinvF.nodup (hextT ci hci)
    rw [hname] at hf
    exact ⟨ci, hf, Typing.stored_provenance (E₀ := E₀) (R := R) hroles
      (fun x c c' h1 h2 => hagree.1 x c c' h1 h2)
      (fun x b b' h1 h2 => hagree.2 x b b' h1 h2)
      (fun ci' hci' => hshape.reading.provenance ci' hci')
      hfT⟩
  · rcases hsc with ⟨haa, hnm⟩ | ⟨c', ms, i, m, hc', hms, hm, hx⟩
    · rw [haa] at hst
      rw [haa]
      rcases Typing.kind_cases c with hsa | hpr | hbl
      · obtain ⟨b, hb, hown, -⟩ :=
          ordinary_owner_of_top_const_top hF hus hTa hc hlogc (Or.inl ⟨rfl, hsa⟩) hst
        exact hpost b a hb hown
      · obtain ⟨hTB, -⟩ := hG.owner a c hTa hc hpr
        obtain ⟨cb, hcb, hconst⟩ := hG.projMember a c hTa hc hpr
        obtain ⟨b, hb, hown, -⟩ :=
          ordinary_owner_of_top_const_top hF hus hTB hcb (hlogB cb hcb) hconst hst
        exact hpost b a hb hown
      · obtain ⟨ms, hms⟩ := hbl
        exact absurd hms (hnm c ms hc)
    · rw [hc] at hc'
      have e : c = c' := Option.some.inj hc'
      rw [← e] at hms
      have hca : ConstAddrOf a c a' := Or.inr ⟨ms, i, m, hms, hm, hx⟩
      obtain ⟨b, hb, hown, -⟩ :=
        ordinary_owner_of_top_const_top hF hus hTa hc hlogc hca hst
      exact hpost b a' hb hown

/-- Prefix-threaded typing-half step obligations over `OrdinaryTop` + `TopGraph`, receiving
`Bounded`, `CallObservedIn`, `FamCallsModeled`, seed `TopWalkCallIn` witnesses, binding collision
freedom, `OrdinaryPrefixFacts`, `StoresAgree`, and a merged record store `Ec` (`RecordsFor R Ec`,
`StepStore calls t E₀ Ec`, `CanonicalHashCoverage Ec calls`). -/
def OrdinaryTypingStepsPrefix (calls : List (Call F)) : Prop :=
  Bounded calls → CallObservedIn calls → Typing.FamCallsModeled calls →
  ∀ (b : _root_.Address) (t : RoleTable) (seeds : List _root_.Address)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (rank : _root_.Address → Nat),
    OrdinaryTop calls b t seeds E₀ lim Top rank →
    TopGraph t E₀ seeds Top rank →
    (∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls b t lim a cs) →
    (∀ tb, Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t →
      ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls) →
    ∀ (R Ec : Ixon.Env) (envT : Env .anon),
      TableShape.{u} t (fun _ => True) R envT →
      OrdinaryPrefixFacts.{u} t (fun _ => True) R envT →
      StoresAgree R E₀ →
      RecordsFor R Ec →
      StepStore calls t E₀ Ec →
      Ingress.CanonicalHashCoverage Ec calls →
      ∃ (Top' : _root_.Address → Prop) (rank' : _root_.Address → Nat)
        (fam twin : _root_.Address → Option _root_.Address),
        TopGraph t E₀ seeds Top' rank' ∧
        OrdinaryFamGraph t envT E₀ Top' rank' fam twin ∧
        (∀ A c, Top' A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = none → twin A = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c) ∧
        (∀ A c rb crb rs, Top' A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
          PrefixFamilyStep.{u} t Ec lim envT E₀ A c rb crb) ∧
        (∀ A c B rb crb, Top' A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
          PrefixTwinStep.{u} t Ec lim envT E₀ A c rb crb) ∧
        (∀ A c B, Top' A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = none → PrefixUnitStep.{u} t Ec lim envT E₀ A c)

/-- **Typing-half `SourceSoundBounded (TypingSpecOn.{u} OrdinaryPrefixFacts.{u})`** from
`OrdinaryTypingStepsPrefix`: merges `E₀` and `R` via `Typing.merged_exists` and runs
`ordinary_typing_skeleton_prefix`. -/
theorem ordinary_typingSpecPrefix_of_steps
    (hsteps : ∀ calls, OrdinaryTypingStepsPrefix.{u} calls) :
    SourceSoundBounded (TypingSpecOn.{u} OrdinaryPrefixFacts.{u}) := by
  intro d value heap calls ev hbd bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm R envT hW
  by_cases hnc : CollisionWith V (bytes :: tb :: committedFootprint) R calls
  · exact Or.inl hnc
  · refine Or.inr ?_
    have ht : t.check = .ok () :=
      ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
    have hExport := ordinaryExportWithCalls_source d value heap calls ev hbd
    rcases hExport bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm with
      hcol | ⟨E₀, lim, Top, rank, hS, b, hOrd, hG, hseedWalk, hbindNC⟩
    · exact (hnc (Or.inl hcol)).elim
    · have hagree : StoresAgree R E₀ := storesAgree_of_noCollision_top hS.loaded hnc
      obtain ⟨Ec, hM⟩ := Typing.merged_exists E₀ R
      have hdec₀ : Ingress.EnvDecoded E₀ := fun a lc h => hS.decoded a lc h
      have hextra : ∀ x ∈ committedFootprint, x ∈ bytes :: tb :: committedFootprint :=
        fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      have hRecEc : RecordsFor R Ec :=
        hM.recordsFor hS.loaded hdec₀ hW.shape.committed hextra hnc
      have hst : StepStore calls t E₀ Ec :=
        ⟨hM.decoded hdec₀,
         fun a c' h => hM.run_record hS.loaded hdec₀ hextra hnc h,
         fun a bl h => hM.run_blob hS.loaded hnc h,
         fun env lim' => hM.good hS.loaded hW.shape.zeroFree hextra hnc hbd env t lim'⟩
      have hcanonCov : Ingress.CanonicalHashCoverage Ec calls :=
        Binding.stepStore_canonicalHashCoverage hS hOrd.1.hashedStored hst
      obtain ⟨Top', rank', fam, twin, hG', hFG, hUnit, hFam, hTwin, hTwinStored⟩ :=
        hsteps calls hbd (fun _ hcl => ev.call_observed hcl) (Typing.FamCallsModeled.of_verifyClaim ev)
          b t seeds E₀ lim Top rank hOrd hG hseedWalk hbindNC R Ec envT
          hW.shape hW.facts hagree hRecEc hst hcanonCov
      exact ordinary_typing_skeleton_prefix hW.shape hW.facts hRecEc ht hnc hS hG' hFG
        hUnit hFam hTwin hTwinStored

/-! ### 6B: Unconditional Typing-Half Discharge from `OrdinaryAssemblyHooks` -/

private theorem recordOf_eq_recordAt_of_runStore_top {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf E₀ a = some c) : Ix.Cert.recordAt E₀ a = some c :=
  (hS.recordOf_eq_recordAt a).symm.trans h

private theorem unitStoreHolds_self_top {calls : List (Call F)} {t : RoleTable}
    {E₀ Ec : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    (hst : StepStore calls t E₀ Ec) : UnitStoreHolds Ec E₀ Ec A c :=
  ⟨hst.decoded, fun _ _ _ h => h, fun x b hb => hst.runBlob x b hb⟩

private theorem famStoreHolds_self_top {calls : List (Call F)} {t : RoleTable}
    {E₀ Ec : Ixon.Env} {A rb : _root_.Address} {c crb : Ixon.Constant}
    (hst : StepStore calls t E₀ Ec) : FamStoreHolds E₀ Ec A c rb crb :=
  ⟨hst.decoded,
   fun x cx _ hx => hst.runRecord x cx hx,
   fun x b hb => hst.runBlob x b hb⟩

private def scanTreeAllConstIn (M : List _root_.Address) : Route.ScanTree → Prop
  | .atom => True
  | .const a => a ∈ M
  | .app f x => scanTreeAllConstIn M f ∧ scanTreeAllConstIn M x
  | .lam t b => scanTreeAllConstIn M t ∧ scanTreeAllConstIn M b
  | .all t b => scanTreeAllConstIn M t ∧ scanTreeAllConstIn M b
  | .letE t v b => scanTreeAllConstIn M t ∧ scanTreeAllConstIn M v ∧ scanTreeAllConstIn M b
  | .proj x => scanTreeAllConstIn M x

private theorem exprTree_empty_refs_allConstIn {M : List _root_.Address}
    {sharing : List Ixon.Expr} {bound : Nat} {e : Ixon.Expr} {T : Route.ScanTree}
    (h : Route.ExprTree [] M sharing bound e T) : scanTreeAllConstIn M T := by
  induction h with
  | var | sort | str | nat => trivial
  | ref href => cases href
  | recur hrec => exact List.mem_of_getElem? hrec
  | prj _ ih => exact ih
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb => exact ⟨iht, ihb⟩
  | all _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | share _ _ _ ih => exact ih

private theorem scanTree_peel_allConstIn {M : List _root_.Address} :
    ∀ (k : Nat) {T B : Route.ScanTree},
      scanTreeAllConstIn M T → T.peel k = some B → scanTreeAllConstIn M B
  | 0, T, B, hT, h => by cases h; exact hT
  | k + 1, .all _ b, B, hT, h => scanTree_peel_allConstIn k hT.2 h
  | _ + 1, .atom, _, _, h | _ + 1, .const _, _, _, h | _ + 1, .app _ _, _, _, h
  | _ + 1, .lam _ _, _, _, h | _ + 1, .letE _ _ _, _, _, h | _ + 1, .proj _, _, _, h => by cases h

private theorem scanTree_head_allConstIn {M : List _root_.Address} :
    ∀ {T : Route.ScanTree}, scanTreeAllConstIn M T → scanTreeAllConstIn M T.head
  | .app f _, h => scanTree_head_allConstIn (T := f) h.1
  | .atom, h | .const _, h | .lam _ _, h | .all _ _, h | .letE _ _ _, h | .proj _, h => h

private theorem scanTree_args_allConstIn {M : List _root_.Address} :
    ∀ {T : Route.ScanTree}, scanTreeAllConstIn M T → ∀ A ∈ T.args, scanTreeAllConstIn M A
  | .app f x, h, A, hA => by
    rcases List.mem_append.mp hA with hf | hx
    · exact scanTree_args_allConstIn h.1 A hf
    · rw [List.mem_singleton.mp hx]; exact h.2
  | .atom, _, _, h | .const _, _, _, h | .lam _ _, _, _, h | .all _ _, _, _, h
  | .letE _ _ _, _, _, h | .proj _, _, _, h => nomatch h

private theorem orElse_eq_some_true_top {x y : Option Bool}
    (h : Route.orElse x y = some true) : x = some true ∨ y = some true := by
  cases x with
  | none => cases h
  | some b =>
    cases b with
    | true => exact Or.inl rfl
    | false => exact Or.inr h

private theorem foldr_orElse_ne_true_top :
    ∀ {l : List (Option Bool)}, (∀ x ∈ l, x ≠ some true) →
      l.foldr Route.orElse (some false) ≠ some true
  | [], _, h => by cases h
  | x :: xs, hall, h => by
    rcases orElse_eq_some_true_top h with hx | hxs
    · exact hall x (List.mem_cons_self ..) hx
    · exact foldr_orElse_ne_true_top (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hxs

private theorem nestedN_ne_true_of_allConstIn {isInd : _root_.Address → Option Bool}
    {M : List _root_.Address} :
    ∀ (n : Nat) {T : Route.ScanTree}, scanTreeAllConstIn M T →
      Route.nestedN isInd M n T ≠ some true
  | 0, _, _, h => by cases h
  | _ + 1, .atom, _, h | _ + 1, .const _, _, h => by cases h
  | n + 1, .lam t b, hT, h => by
    rcases orElse_eq_some_true_top h with ht | hb
    · exact nestedN_ne_true_of_allConstIn n hT.1 ht
    · exact nestedN_ne_true_of_allConstIn n hT.2 hb
  | n + 1, .all t b, hT, h => by
    rcases orElse_eq_some_true_top h with ht | hb
    · exact nestedN_ne_true_of_allConstIn n hT.1 ht
    · exact nestedN_ne_true_of_allConstIn n hT.2 hb
  | n + 1, .letE t v b, hT, h => by
    rcases orElse_eq_some_true_top h with ht | hvb
    · exact nestedN_ne_true_of_allConstIn n hT.1 ht
    · rcases orElse_eq_some_true_top hvb with hv | hb
      · exact nestedN_ne_true_of_allConstIn n hT.2.1 hv
      · exact nestedN_ne_true_of_allConstIn n hT.2.2 hb
  | n + 1, .proj x, hT, h => nestedN_ne_true_of_allConstIn (T := x) n hT h
  | n + 1, .app f x, hT, h => by
    rcases orElse_eq_some_true_top h with hhead | hargs
    · unfold Route.hereOf at hhead
      cases hc : (Route.ScanTree.app f x).head.constAddr? with
      | some a =>
        rw [hc] at hhead
        dsimp only at hhead
        have haM : a ∈ M := by
          have hh := scanTree_head_allConstIn hT
          cases hhd : (Route.ScanTree.app f x).head <;> rw [hhd] at hc hh <;>
            simp [Route.ScanTree.constAddr?] at hc
          subst hc; exact hh
        have hmemB : Route.memB M a = true := ite_eq_left haM
        rw [hmemB] at hhead; cases hhead
      | none =>
        rw [hc] at hhead
        dsimp only at hhead
        exact nestedN_ne_true_of_allConstIn n (scanTree_head_allConstIn hT) hhead
    · exact foldr_orElse_ne_true_top (fun y hy => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hy
        exact nestedN_ne_true_of_allConstIn n (scanTree_args_allConstIn hT A hA)) hargs

private theorem recordRoute_empty_refs_ne_true_top {E : Ixon.Env} {B : _root_.Address}
    {cb : Ixon.Constant} (hrefs : cb.refs = #[])
    (hle1 : match cb.info with
      | .muts ms => (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ 1
      | _ => True) :
    Route.recordRoute E B cb ≠ some true := by
  unfold Route.recordRoute
  cases hinfo : cb.info with
  | muts ms =>
    rw [hinfo] at hle1
    dsimp only
    unfold Route.mutsRoute
    cases hlen : (ms.toList.filter Core.Specs.Callees.isIndc).length with
    | zero => dsimp only; intro h; cases h
    | succ k =>
      cases k with
      | zero =>
        dsimp only
        unfold Route.oneRoute
        cases hfi : Route.firstIndc ms.toList 0 with
        | none => dsimp only; intro h; cases h
        | some p =>
          dsimp only
          refine foldr_orElse_ne_true_top fun y hy => ?_
          obtain ⟨ct, _, rfl⟩ := List.mem_map.mp hy
          simp only [hrefs, Array.toList_empty]
          unfold Route.ctorAnswer
          cases het : Route.exprTree? [] (Ingress.blockRecurAddrs B ms.toList) cb.sharing.toList ct.typ with
          | none => dsimp only; intro h; cases h
          | some T =>
            dsimp only
            cases hp : T.peel ct.params.toNat with
            | none => dsimp only; intro h; cases h
            | some B' =>
              dsimp only
              have hT : scanTreeAllConstIn (Ingress.blockRecurAddrs B ms.toList) T := by
                unfold Route.exprTree? at het
                split at het
                · next hex =>
                  have eT := Option.some.inj het
                  rw [← eT]
                  exact exprTree_empty_refs_allConstIn (Classical.choose_spec hex)
                · cases het
              have hB' := scanTree_peel_allConstIn ct.params.toNat hT hp
              unfold Route.ctorBody
              cases B'.mentions (Ingress.blockRecurAddrs B ms.toList) with
              | false => dsimp only; intro h; cases h
              | true => dsimp only; exact nestedN_ne_true_of_allConstIn B'.size hB'
      | succ _ => omega
  | _ => dsimp only; intro h; cases h

private theorem pinnedBasis_not_modeled_top {t : RoleTable} {R Ec : Ixon.Env}
    {B : _root_.Address} {ind₀ : Ixon.Inductive} {ci : ConstantInfo .anon}
    (htwf : t.wf = true)
    (hpin : PreludePinned t)
    (hRecEc : RecordsFor R Ec)
    (hrec0 : recordOf Ec (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)))
    (hroute : Route.blockRoute Ec B = some true)
    (hp : PinnedBasis ci)
    (hname : ci.name = keyOf t (Core.iprjAddr B 0)) : False := by
  have hdec : ∀ k : Ix.Kernel.BasisKind,
      (k.declsA : List (ConstantInfo .anon)).all (fun c =>
        match c.name with
        | .role ro =>
          ro ∈ IxVM.Consistency.preludeRoles &&
          (match RoleVal.committedDefaultRoleTable.addressOf? ro with
          | none => false
          | some a =>
            match RoleVal.committedPreludeList.find? (fun e => e.1 == a) with
            | none => false
            | some e =>
              match e.2.info with
              | .iPrj ip =>
                match RoleVal.committedPreludeList.find? (fun eb => eb.1 == ip.block) with
                | none => false
                | some eb =>
                  eb.2.refs.isEmpty &&
                  (match eb.2.info with
                  | .muts ms => (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ 1
                  | _ => true)
              | _ => true)
        | _ => false) = true := by
    intro k; cases k <;> decide +kernel
  obtain ⟨kind, hmem⟩ := hp
  have h1 := List.all_eq_true.mp (hdec kind) ci hmem
  cases hcn : ci.name with
  | id _ | aux _ _ => rw [hcn] at h1; cases h1
  | role ro =>
    rw [hcn] at h1 hname
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hpre, hmatch⟩ := h1
    have hta : t.addressOf? ro = some (Core.iprjAddr B 0) :=
      Core.addressOf_of_keyOf htwf hname.symm
    obtain ⟨b₀, t₀, hdef, hadm₀, hpinEq⟩ := hpin
    have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
      RoleVal.admitBinding_committedDefault hdef hadm₀
    subst ht₀
    have hca : RoleVal.committedDefaultRoleTable.addressOf? ro = some (Core.iprjAddr B 0) :=
      (hpinEq ro hpre).symm.trans hta
    rw [hca] at hmatch
    dsimp only at hmatch
    cases hf : RoleVal.committedPreludeList.find? (fun e => e.1 == Core.iprjAddr B 0) with
    | none => rw [hf] at hmatch; cases hmatch
    | some e =>
      rw [hf] at hmatch
      dsimp only at hmatch
      have heMem : e ∈ RoleVal.committedPreludeList := List.mem_of_find?_eq_some hf
      have heEq : e.1 = Core.iprjAddr B 0 :=
        beq_iff_eq.mp (@List.find?_some _ (fun e' : _root_.Address × Ixon.Constant =>
          e'.1 == Core.iprjAddr B 0) e RoleVal.committedPreludeList hf)
      have hrecE : recordOf Ec (Core.iprjAddr B 0) = some e.2 := by
        rw [← heEq]
        exact (recordOf_eq_recordAt_of_decoded hRecEc.1 e.1).trans
          (Typing.recordAt_of_committedPrelude hRecEc heMem)
      have he2 : e.2 = memberProjection B 0 (.indc ind₀) :=
        Option.some.inj (hrecE.symm.trans hrec0)
      have hinfoE : e.2.info = .iPrj ⟨0, B⟩ := by rw [he2]; rfl
      rw [hinfoE] at hmatch
      dsimp only at hmatch
      cases hfb : RoleVal.committedPreludeList.find? (fun eb => eb.1 == B) with
      | none => rw [hfb] at hmatch; cases hmatch
      | some eb =>
        rw [hfb] at hmatch
        dsimp only at hmatch
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hmatch
        have hebMem : eb ∈ RoleVal.committedPreludeList := List.mem_of_find?_eq_some hfb
        have hebEq : eb.1 = B :=
          beq_iff_eq.mp (@List.find?_some _ (fun e' : _root_.Address × Ixon.Constant =>
            e'.1 == B) eb RoleVal.committedPreludeList hfb)
        have hrecB : recordOf Ec B = some eb.2 := by
          rw [← hebEq]
          exact (recordOf_eq_recordAt_of_decoded hRecEc.1 eb.1).trans
            (Typing.recordAt_of_committedPrelude hRecEc hebMem)
        have hle1 : match eb.2.info with
            | .muts ms => (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ 1
            | _ => True := by
          have hm2 := hmatch.2
          cases hi : eb.2.info with
          | muts ms => rw [hi] at hm2; exact of_decide_eq_true hm2
          | _ => trivial
        unfold Route.blockRoute at hroute
        rw [hrecB, Option.bind_some] at hroute
        exact recordRoute_empty_refs_ne_true_top hmatch.1 hle1 hroute

private theorem ordinaryGateAt_of_modeledCallAtTopMin {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop}
    {B rb : _root_.Address} {cb : Ixon.Constant}
    (ht : t.check = .ok ())
    (hbd : Bounded calls)
    (hobs : CallObservedIn calls)
    (hS : LoadedReads.RunStore calls E₀)
    (hrecB : recordOf E₀ B = some cb)
    (hm : ModeledCallAtTopMin calls b t E₀ lim Top B rb) :
    OrdinaryGateAt calls t E₀ B rb := by
  obtain ⟨rc, block, locator, out, h, mid, after, recAddr, owner, c, cs_min, cs_fam,
    _, htw_min, hmb_min, _, hint, ref, base, hB, hrb, _, _, _, _, rec, hrecRb, _⟩ := hm
  have hsub_min : ∀ cl ∈ cs_min, cl ∈ calls := by
    rcases htw_min with ⟨_, _, _, _, _, _, _, _, hsub⟩ | ⟨_, _, _, _, _, _, _, _, hsub⟩ <;> exact hsub
  have hmb_calls : (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls :=
    hsub_min _ hmb_min
  have unique : ¬ HashConflict calls := fun ⟨b₁, b₂, h1, h2, hne, hbl⟩ =>
    hne (hS.hashed_inj h1 h2 hbl)
  obtain ⟨out_mb, after_mb, cs_mb, obsRun, sub_mb⟩ := hobs _ hmb_calls
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out_mb after_mb cs_mb at obsRun
  have original : CheckedOriginals calls owner block := by
    match Obs.«KernelModeled::check_modeled_block».obs obsRun with
    | .run (ev_wnggyske := hint') (ev55 := check) (hc80 := parts) .. =>
      exact OriginalRows.checked hbd (originalRows hbd
        (fun cl hc => sub_mb cl (by rw [parts]; simp [hc]))
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hint'.heap_extends base) check) unique
  have atBlock : recordOf E₀ (ixAddr owner) = some cb := hB ▸ hrecB
  have atRec : recordOf E₀ (ixAddr recAddr) = some c := hrb ▸ hrecRb
  have selected := CheckedRecord.selection hbd unique hint ref base
    (original.primary hbd unique) rec
  have gate := selected.wireGateAt unique original
  have storedGate := gate.stored ht hS atBlock atRec
  have blockAt := Declared.blockAt ht hS storedGate rec
  exact ⟨rc, block, h, locator, mid, owner, recAddr, hmb_calls, hint, base, hB, ref, hrb,
    gate, storedGate, blockAt⟩

private def StandingRecs {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {lim : Option Nat} (rs : List (Claim.TopRec calls b t lim)) : Prop :=
  Claim.TopRecsClosed rs ∧
    ∀ r ∈ rs, ((∃ ax, r.c.info = .axio ax) ∨ ∃ q, r.c.info = .quot q) →
      ∃ ro ∈ Typing.standingRoles, t.addressOf? ro = some r.addr

private theorem allWalks_top {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {lim : Option Nat} (keys : List _root_.Address) :
    ∃ rs : List (Claim.TopRec calls b t lim), StandingRecs rs ∧
      ∀ x ∈ keys, (∃ rs' : List (Claim.TopRec calls b t lim),
        x ∈ rs'.map (·.addr) ∧ StandingRecs rs') → x ∈ rs.map (·.addr) := by
  induction keys with
  | nil => exact ⟨[], ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, fun _ h => nomatch h⟩
  | cons a rest ih =>
    obtain ⟨rs, ⟨hcl, hst⟩, hlat⟩ := ih
    by_cases hy : ∃ rs' : List (Claim.TopRec calls b t lim),
        a ∈ rs'.map (·.addr) ∧ StandingRecs rs'
    · obtain ⟨rs', ha, hcl', hst'⟩ := hy
      refine ⟨rs' ++ rs, ⟨hcl'.append hcl, fun r hr hk => ?_⟩, fun x hx hax => ?_⟩
      · rcases List.mem_append.mp hr with h1 | h2
        · exact hst' r h1 hk
        · exact hst r h2 hk
      · rw [List.map_append]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (hlat x htl hax)
    · refine ⟨rs, ⟨hcl, hst⟩, fun x hx hax => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact (hy hax).elim
      · exact hlat x htl hax

private inductive ReachAtLim (t : RoleTable) (E : Ixon.Env) (lim : Option Nat) (x : _root_.Address) :
    _root_.Address → Prop where
  | seed : ReachAtLim t E lim x x
  | ref {a y : _root_.Address} : ReachAtLim t E lim x a → UsedRef E a y →
      ¬ Claim.CoveredAt t lim y → ReachAtLim t E lim x y
  | owner {a : _root_.Address} {c : Ixon.Constant} : ReachAtLim t E lim x a →
      recordOf E a = some c → IsProj c → ReachAtLim t E lim x (Ix.Cert.ownerOf a c)

private theorem standingRecs_of_needOk_top {calls : List (Call F)} {b : _root_.Address}
    {tb : ByteArray} {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hlim : lim = some 80 ∨ lim = none)
    {x : _root_.Address} {child : Ixon.Constant}
    (_hrecX : recordOf E₀ x = some child)
    (hniX : ¬ InertAt t x)
    (hokX : NeedOk E₀ x)
    {rsX : List (Claim.TopRec calls b t lim)}
    (hmemX : x ∈ rsX.map (·.addr)) (hclX : Claim.TopRecsClosed rsX) :
    ∃ rs' : List (Claim.TopRec calls b t lim),
      x ∈ rs'.map (·.addr) ∧ StandingRecs rs' := by
  classical
  have hnoColl : ∀ b₁ b₂ : ByteArray, Hashed calls b₁ → Hashed calls b₂ →
      _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂ → b₁ = b₂ :=
    fun _ _ h1 h2 hbl => hS.hashed_inj h1 h2 hbl
  let E_run := Claim.runEnv ⟨b, tb⟩ (t := t) calls
  have hW_x : Claim.TopWalkCore calls b t [] E_run lim
      (fun a => ∃ r ∈ rsX, r.addr = a) (Claim.topRank rsX) :=
    Claim.topWalkCore_of_recs hnoColl hadm hlim rsX hclX
      (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hrecEq : ∀ r ∈ rsX, recordOf E₀ r.addr = some r.c ∧ recordOf E_run r.addr = some r.c := by
    intro r hr
    constructor
    · obtain ⟨lc, hget, hraw, -⟩ := hH r.rawBytes r.c r.hhashed r.hsz r.hde r.hdeExact
      rw [r.hblake] at hget; unfold recordOf; rw [hget]; simp [hraw, r.hdeExact, Except.toOption]
    · obtain ⟨lc, hget, hraw, -⟩ := hW_x.hashedStored r.rawBytes r.c r.hhashed r.hsz r.hde r.hdeExact
      rw [r.hblake] at hget; unfold recordOf; rw [hget]; simp [hraw, r.hdeExact, Except.toOption]
  have hReachSub : ∀ a, ReachAtLim t E_run lim x a → ∃ r ∈ rsX, r.addr = a := by
    intro a ha
    induction ha with
    | seed => exact List.mem_map.mp hmemX
    | ref _ hu hnc ih =>
      obtain ⟨r, hr, rfl⟩ := ih
      obtain ⟨c, i, hc, hi, hx⟩ := hu
      have ec : c = r.c := Option.some.inj (hc.symm.trans (hrecEq r hr).2)
      subst ec
      obtain ⟨-, hbody⟩ := (hclX r hr).2 i (by rwa [Assembly.usedRefIdxs_eq]) _ hx
      rcases hbody with ⟨-, r', hr', hra, -⟩ | hcov
      · exact ⟨r', hr', hra⟩
      · exact (hnc hcov).elim
    | owner _ hc hp ih => exact (hW_x.owner _ _ ih hc hp).1
  have hSafeX : Claim.SourceSafe E_run x := by
    intro c hc
    obtain ⟨r0, hr0, hrx0⟩ := List.mem_map.mp hmemX
    have heq := (hrecEq r0 hr0).2; rw [hrx0] at heq
    have hc0 : recordOf E₀ x = some c := by
      have h1 := (hrecEq r0 hr0).1; rw [hrx0] at h1
      rw [Option.some.inj (hc.symm.trans heq)]; exact h1
    obtain ⟨c1, hc1, _, hlog1, hown1⟩ := hokX
    have e1 : c = c1 := Option.some.inj (hc0.symm.trans hc1)
    subst e1
    refine ⟨hlog1, fun cb hcb => ?_⟩
    by_cases hp : IsProj c
    · obtain ⟨r1, hr1, hr1a⟩ := (hW_x.owner x c ⟨r0, hr0, hrx0⟩ hc hp).1
      have hcbE := (hrecEq r1 hr1).1; rw [hr1a] at hcbE
      have hcbR := (hrecEq r1 hr1).2; rw [hr1a] at hcbR
      exact hown1 cb (Option.some.inj (hcb.symm.trans hcbR) ▸ hcbE)
    · have hoa : Ix.Cert.ownerOf x c = x := by
        cases hi : c.info with
        | dPrj p => exact (hp (Or.inl ⟨p, hi⟩)).elim
        | iPrj p => exact (hp (Or.inr (Or.inl ⟨p, hi⟩))).elim
        | cPrj p => exact (hp (Or.inr (Or.inr (Or.inl ⟨p, hi⟩)))).elim
        | rPrj p => exact (hp (Or.inr (Or.inr (Or.inr ⟨p, hi⟩)))).elim
        | _ => simp [Ix.Cert.ownerOf, hi]
      rw [hoa] at hcb
      exact (Option.some.inj (hcb.symm.trans hc)) ▸ hlog1
  have hReachSafe : ∀ a, ReachAtLim t E_run lim x a → Claim.SourceSafe E_run a := by
    intro a ha
    induction ha with
    | seed => exact hSafeX
    | ref hp hu hnc ih =>
      obtain ⟨r, hr, rfl⟩ := hReachSub _ hp
      obtain ⟨c, i, hc, hi, hx⟩ := hu
      have ec : c = r.c := Option.some.inj (hc.symm.trans (hrecEq r hr).2)
      subst ec
      exact r.hguard.safe hW_x.runStore hW_x.hashedStored (hrecEq r hr).2 ih i hi _
        (by simpa using hx) hnc
    | @owner a c hp hc hproj ih =>
      obtain ⟨cb, hb⟩ := hW_x.record _ (hW_x.owner a c (hReachSub _ hp) hc hproj).1
      exact Claim.SourceSafe.of_unit hb
        (Or.inr (Or.inr (hW_x.owner_isBlock (hReachSub _ hp) hc hproj hb)))
        ((ih c hc).2 cb hb)
  have hReachNotInert : ∀ a, ReachAtLim t E_run lim x a →
      ∀ c, recordOf E_run a = some c → ¬ IsBlock c → ¬ InertAt t a := by
    intro a ha
    induction ha with
    | seed => intro _ _ _; exact hniX
    | ref hp hu _ _ => intro _ _ _; exact hW_x.refsNotInert _ _ (hReachSub _ hp) hu
    | owner hp hc hproj _ =>
      intro cb hcb hnb
      exact (hnb (hW_x.owner_isBlock (hReachSub _ hp) hc hproj hcb)).elim
  let rs' := rsX.filter (fun r => decide (ReachAtLim t E_run lim x r.addr))
  refine ⟨rs', ?_, ?_, ?_⟩
  · obtain ⟨r0, hr0, hrx0⟩ := List.mem_map.mp hmemX
    refine List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0, ?_⟩, hrx0⟩
    rw [hrx0]; exact decide_eq_true ReachAtLim.seed
  · intro r hr
    obtain ⟨hrX, hdecR⟩ := List.mem_filter.mp hr
    have hreachR : ReachAtLim t E_run lim x r.addr := of_decide_eq_true hdecR
    have hrecR : recordOf E_run r.addr = some r.c := (hrecEq r hrX).2
    obtain ⟨hownR, hclosedR⟩ := hclX r hrX
    refine ⟨fun hp => ?_, fun i hi y hy => ?_⟩
    · obtain ⟨r', hr'X, hr'a, hlt⟩ := hownR hp
      refine ⟨r', List.mem_filter.mpr ⟨hr'X, ?_⟩, hr'a, hlt⟩
      rw [hr'a]
      exact decide_eq_true (ReachAtLim.owner hreachR hrecR (by
        rcases hp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩
        · exact Or.inl ⟨p, h⟩
        · exact Or.inr (Or.inl ⟨p, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨p, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨p, h⟩))))
    · obtain ⟨hallow, hbody⟩ := hclosedR i hi y hy
      refine ⟨hallow, ?_⟩
      rcases hbody with ⟨hnbY, r', hr'X, hr'a, hlt⟩ | hcov
      · by_cases hcovY : Claim.CoveredAt t lim y
        · exact Or.inr hcovY
        · refine Or.inl ⟨hnbY, r', List.mem_filter.mpr ⟨hr'X, ?_⟩, hr'a, hlt⟩
          rw [hr'a]
          exact decide_eq_true (ReachAtLim.ref hreachR
            (Typing.usedRef_of_idx hrecR (by rwa [← Assembly.usedRefIdxs_eq])
              (by rw [Array.getElem?_toList]; exact hy)) hcovY)
      · exact Or.inr hcov
  · intro r hr hk
    obtain ⟨hrX, hdecR⟩ := List.mem_filter.mp hr
    have hreachR : ReachAtLim t E_run lim x r.addr := of_decide_eq_true hdecR
    have hrecR : recordOf E_run r.addr = some r.c := (hrecEq r hrX).2
    have hnb : ¬ IsBlock r.c := by
      rintro ⟨ms, hm⟩
      rcases hk with ⟨ax, hax⟩ | ⟨q, hq⟩
      · cases hax.symm.trans hm
      · cases hq.symm.trans hm
    rcases r.hchecked with ⟨ms, hm, _⟩ | hdir
    · exact (hnb ⟨ms, hm⟩).elim
    · exact Claim.checkedLimAt_standing hW_x.runStore hrecR
        ((hReachSafe r.addr hreachR r.c hrecR).1)
        (hReachNotInert r.addr hreachR r.c hrecR hnb) hk hdir

private theorem ordinaryTop_extend_allWalks_top {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank) :
    ∃ (TopPlus : _root_.Address → Prop) (rankPlus : _root_.Address → Nat),
      (∀ a, Top a → TopPlus a) ∧
      OrdinaryTop calls b t seeds E₀ lim TopPlus rankPlus ∧
      TopGraph t E₀ seeds TopPlus rankPlus ∧
      ∀ x, (∃ c, recordOf E₀ x = some c) →
        (∃ rs' : List (Claim.TopRec calls b t lim),
          x ∈ rs'.map (·.addr) ∧ StandingRecs rs') →
        TopPlus x := by
  classical
  have hW := hOrd.1
  have hS := hW.runStore
  have hH := hW.hashedStored
  have hlim := hW.topLim
  obtain ⟨tb, hadm⟩ := hW.table
  have hnoColl : ∀ b₁ b₂ : ByteArray, Hashed calls b₁ → Hashed calls b₂ →
      _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂ → b₁ = b₂ :=
    fun _ _ h1 h2 hbl => hS.hashed_inj h1 h2 hbl
  let keys := E₀.consts.toList.map (·.1)
  obtain ⟨rsAll, ⟨hclAll, hstAll⟩, hall⟩ := allWalks_top (calls := calls) (b := b) (t := t) (lim := lim) keys
  let E_run := Claim.runEnv ⟨b, tb⟩ (t := t) calls
  have hW_all : Claim.TopWalkCore calls b t [] E_run lim
      (fun a => ∃ r ∈ rsAll, r.addr = a) (Claim.topRank rsAll) :=
    Claim.topWalkCore_of_recs hnoColl hadm hlim rsAll hclAll
      (fun _ h => nomatch h) (fun _ h => nomatch h)
  let TopAll : _root_.Address → Prop := fun a => ∃ r ∈ rsAll, r.addr = a
  have hrecEq : ∀ a, TopAll a → recordOf E₀ a = recordOf E_run a := by
    intro a ⟨r, hr, hra⟩
    subst hra
    have hE₀ : recordOf E₀ r.addr = some r.c := by
      obtain ⟨lc, hget, hraw, -⟩ := hH r.rawBytes r.c r.hhashed r.hsz r.hde r.hdeExact
      rw [r.hblake] at hget
      unfold recordOf; rw [hget]; simp [hraw, r.hdeExact, Except.toOption]
    have hEr : recordOf E_run r.addr = some r.c := by
      obtain ⟨lc, hget, hraw, -⟩ := hW_all.hashedStored r.rawBytes r.c r.hhashed r.hsz r.hde r.hdeExact
      rw [r.hblake] at hget
      unfold recordOf; rw [hget]; simp [hraw, r.hdeExact, Except.toOption]
    exact hE₀.trans hEr.symm
  have husedEq : ∀ a x, TopAll a → (UsedRef E₀ a x ↔ UsedRef E_run a x) := by
    intro a x hTa
    unfold UsedRef
    rw [hrecEq a hTa]
  have hsafeEq : ∀ a, TopAll a → (Claim.SourceSafe E₀ a ↔ Claim.SourceSafe E_run a) := by
    intro a hTa
    constructor <;> intro hs c hc
    · have hc₀ : recordOf E₀ a = some c := (hrecEq a hTa).trans hc
      obtain ⟨hlog, hown⟩ := hs c hc₀
      refine ⟨hlog, fun cb hcb => hown cb ?_⟩
      by_cases hp : IsProj c
      · have hTo := (hW_all.owner a c hTa hc hp).1
        exact (hrecEq _ hTo).trans hcb
      · have hoa : Ix.Cert.ownerOf a c = a := by
          cases hi : c.info with
          | dPrj p => exact (hp (Or.inl ⟨p, hi⟩)).elim
          | iPrj p => exact (hp (Or.inr (Or.inl ⟨p, hi⟩))).elim
          | cPrj p => exact (hp (Or.inr (Or.inr (Or.inl ⟨p, hi⟩)))).elim
          | rPrj p => exact (hp (Or.inr (Or.inr (Or.inr ⟨p, hi⟩)))).elim
          | _ => simp [Ix.Cert.ownerOf, hi]
        rw [hoa] at hcb ⊢
        exact (hrecEq a hTa).trans hcb
    · have hcR : recordOf E_run a = some c := (hrecEq a hTa).symm.trans hc
      obtain ⟨hlog, hown⟩ := hs c hcR
      refine ⟨hlog, fun cb hcb => hown cb ?_⟩
      by_cases hp : IsProj c
      · have hTo := (hW_all.owner a c hTa hcR hp).1
        exact (hrecEq _ hTo).symm.trans hcb
      · have hoa : Ix.Cert.ownerOf a c = a := by
          cases hi : c.info with
          | dPrj p => exact (hp (Or.inl ⟨p, hi⟩)).elim
          | iPrj p => exact (hp (Or.inr (Or.inl ⟨p, hi⟩))).elim
          | cPrj p => exact (hp (Or.inr (Or.inr (Or.inl ⟨p, hi⟩)))).elim
          | rPrj p => exact (hp (Or.inr (Or.inr (Or.inr ⟨p, hi⟩)))).elim
          | _ => simp [Ix.Cert.ownerOf, hi]
        rw [hoa] at hcb ⊢
        exact (hrecEq a hTa).symm.trans hcb
  let M : Nat := (keys.map rank).foldr max 0 + 1
  have hrankLtM : ∀ a, Top a → rank a < M := by
    intro a hTa
    obtain ⟨c, hc⟩ := hW.record a hTa
    have haMem : a ∈ keys := by
      unfold recordOf at hc
      cases hget : E₀.consts.get? a with
      | none => rw [hget] at hc; cases hc
      | some lc =>
        rw [Std.HashMap.get?_eq_getElem?] at hget
        exact List.mem_map.mpr ⟨(a, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩
    have hle : ∀ l : List Nat, ∀ n ∈ l, n ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro n hn
        rcases List.mem_cons.mp hn with rfl | htl
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih n htl) (Nat.le_max_right _ _)
    have hleM := hle (keys.map rank) (rank a) (List.mem_map.mpr ⟨a, haMem, rfl⟩)
    omega
  let TopPlus : _root_.Address → Prop := fun a => Top a ∨ TopAll a
  let rankPlus : _root_.Address → Nat := fun a => if Top a then rank a else M + Claim.topRank rsAll a
  have hW_plus : Claim.TopWalkCore calls b t seeds E₀ lim TopPlus rankPlus :=
    { topLim := hW.topLim
      table := hW.table
      runStore := hW.runStore
      hashedStored := hW.hashedStored
      seedsTop := fun a ha => Or.inl (hW.seedsTop a ha)
      record := fun a ha => by
        rcases ha with hTa | hTa
        · exact hW.record a hTa
        · obtain ⟨c, hc⟩ := hW_all.record a hTa
          exact ⟨c, (hrecEq a hTa).trans hc⟩
      closed := fun a x ha hu => by
        by_cases hTa : Top a
        · rcases hW.closed a x hTa hu with ⟨hTx, hlt⟩ | hcov
          · refine Or.inl ⟨Or.inl hTx, ?_⟩
            simp only [rankPlus, hTa, hTx, ↓reduceIte]; exact hlt
          · exact Or.inr hcov
        · have hTa' : TopAll a := ha.resolve_left hTa
          rcases hW_all.closed a x hTa' ((husedEq a x hTa').mp hu) with ⟨hTx', hlt⟩ | hcov
          · refine Or.inl ⟨Or.inr hTx', ?_⟩
            by_cases hTx : Top x
            · simp only [rankPlus, hTa, hTx, ↓reduceIte]
              have := hrankLtM x hTx; omega
            · simp only [rankPlus, hTa, hTx, ↓reduceIte]; omega
          · exact Or.inr hcov
      owner := fun a c ha hc hp => by
        by_cases hTa : Top a
        · obtain ⟨hTo, hlt⟩ := hW.owner a c hTa hc hp
          refine ⟨Or.inl hTo, ?_⟩
          simp only [rankPlus, hTa, hTo, ↓reduceIte]; exact hlt
        · have hTa' : TopAll a := ha.resolve_left hTa
          obtain ⟨hTo', hlt⟩ := hW_all.owner a c hTa' ((hrecEq a hTa').symm.trans hc) hp
          refine ⟨Or.inr hTo', ?_⟩
          by_cases hTo : Top (Ix.Cert.ownerOf a c)
          · simp only [rankPlus, hTa, hTo, ↓reduceIte]
            have := hrankLtM _ hTo; omega
          · simp only [rankPlus, hTa, hTo, ↓reduceIte]; omega
      seedLogic := hW.seedLogic
      seedNotInert := hW.seedNotInert
      checked := fun a ha => by
        rcases ha with hTa | hTa
        · exact hW.checked a hTa
        · obtain ⟨c, hc, hchk⟩ := hW_all.checked a hTa
          exact ⟨c, (hrecEq a hTa).trans hc, hchk⟩
      refsNotInert := fun a x ha hu => by
        rcases ha with hTa | hTa
        · exact hW.refsNotInert a x hTa hu
        · exact hW_all.refsNotInert a x hTa ((husedEq a x hTa).mp hu)
      refsNotBlock := fun a x ha hu hnc c hc => by
        rcases ha with hTa | hTa
        · exact hW.refsNotBlock a x hTa hu hnc c hc
        · have hTx : TopAll x := (hW_all.closed a x hTa ((husedEq a x hTa).mp hu)).resolve_right hnc |>.1
          exact hW_all.refsNotBlock a x hTa ((husedEq a x hTa).mp hu) hnc c ((hrecEq x hTx).symm.trans hc)
      safeRefs := fun a x ha hs hu hnc => by
        rcases ha with hTa | hTa
        · exact hW.safeRefs a x hTa hs hu hnc
        · have hTx : TopAll x := (hW_all.closed a x hTa ((husedEq a x hTa).mp hu)).resolve_right hnc |>.1
          exact (hsafeEq x hTx).mpr
            (hW_all.safeRefs a x hTa ((hsafeEq a hTa).mp hs) ((husedEq a x hTa).mp hu) hnc)
      quotBound := fun x ro c hx hq ha hc => by
        rcases hx with hTx | hTx
        · exact hW.quotBound x ro c hTx hq ha hc
        · obtain ⟨hsa, hrest⟩ := hW_all.quotBound x ro c hTx hq ha ((hrecEq x hTx).symm.trans hc)
          exact ⟨hsa, fun y hy => hrest y ((husedEq x y hTx).mp hy)⟩ }
  have hstandPlus : Claim.StandingAt t E₀ TopPlus := by
    intro a c ha hc hk
    rcases ha with hTa | ⟨r, hr, hra⟩
    · exact hG.standing a c hTa hc hk
    · subst hra
      have hrcE : recordOf E₀ r.addr = some r.c := by
        obtain ⟨lc, hget, hraw, -⟩ := hH r.rawBytes r.c r.hhashed r.hsz r.hde r.hdeExact
        rw [r.hblake] at hget; unfold recordOf; rw [hget]; simp [hraw, r.hdeExact, Except.toOption]
      have ec : r.c = c := Option.some.inj (hrcE.symm.trans hc)
      exact hstAll r hr (ec ▸ hk)
  refine ⟨TopPlus, rankPlus, fun _ h => Or.inl h, ⟨hW_plus, fun rc block h hrc hmem => ?_⟩,
    hW_plus.graph hstandPlus, fun x hx hwalk => ?_⟩
  · obtain ⟨locator, mid, after, recAddr, owner, c, hloc, href, hown, hchk, hrec, hrefs⟩ :=
      hOrd.2 rc block h hrc hmem
    refine ⟨locator, mid, after, recAddr, owner, c, hloc, href, hown, hchk, hrec, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3, child, hch, h4⟩ := hrefs y hy
    exact ⟨h1, h2, h3, child, hch, h4.imp_right (Or.imp_right Or.inl)⟩
  · obtain ⟨c, hc⟩ := hx
    have hxMem : x ∈ keys := by
      unfold recordOf at hc
      cases hget : E₀.consts.get? x with
      | none => rw [hget] at hc; cases hc
      | some lc =>
        rw [Std.HashMap.get?_eq_getElem?] at hget
        exact List.mem_map.mpr ⟨(x, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩
    obtain ⟨r, hr, hra⟩ := List.mem_map.mp (hall x hxMem hwalk)
    exact Or.inr ⟨r, hr, hra⟩

private theorem role_ctx_without_axioms_eq_top {t : RoleTable} {b : _root_.Address}
    {lim : Option Nat} {h m : Heap F} {rc clean : SV} {cs : List (Call F)}
    (context : Claim.RCLimRep t b lim h rc)
    (seen : ObsFn Obs.W "KernelRoles::role_ctx_without_axioms" [rc] h clean m cs) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs seen <;> first
      | assumption
      | rename_i last; simp_all

private theorem modeledCallAtTopMin_of_modeledRoute {calls : List (Call F)} {b : _root_.Address}
    {tb : ByteArray} {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env}
    {lim : Option Nat} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {ind : Ixon.Inductive} {k : Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hbd : Bounded calls)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hTopWalk : ∀ x, (∃ c, recordOf E₀ x = some c) →
      (∃ rs' : List (Claim.TopRec calls b t lim),
        x ∈ rs'.map (·.addr) ∧ StandingRecs rs') → Top x)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts ms) (hlog : InLogic cb)
    (hmk : ms[k]? = some (.indc ind))
    (hmod : ModeledRouteAt calls B)
    (hex : ∃ cs, TopWalkCallIn calls b t lim B cs) :
    ∃ rb, ModeledCallAtTopMin calls b t E₀ lim Top B rb := by
  have hS := hOrd.1.runStore
  have hH := hOrd.1.hashedStored
  have hlim := hOrd.1.topLim
  have hnoColl : ¬ HashConflict calls := ordinary_noColl_of_ordinaryTop hOrd
  obtain ⟨cs_min, hlen_min, hw_min⟩ := minTopWalkSize_spec hex
  have hsub_w : ∀ cl ∈ cs_min, cl ∈ calls := by
    rcases hw_min with ⟨_, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, hs⟩ <;> exact hs
  have hobs_lt : ∀ cl ∈ cs_min, ∃ out' after' cs',
      ObsFn Obs.W cl.name cl.args cl.heap out' after' cs' ∧
      (∀ c' ∈ cs', c' ∈ cs_min) ∧ cs'.length < cs_min.length := by
    intro cl hcl
    rcases hw_min with ⟨_, _, _, _, _, _, _, ev_w, _⟩ | ⟨_, _, _, _, _, _, _, ev_w, _⟩
    · exact obsFn_call_observed_lt ev_w hcl
    · exact obsFn_call_observed_lt ev_w hcl
  obtain ⟨rB, hrB_addr⟩ : ∃ rB : Claim.TopRec cs_min b t lim, rB.addr = B := by
    rcases hw_min with ⟨_, _, _, _, _, hrc0, ha0, ev_w, _⟩ | ⟨_, _, _, _, _, hrc0, ha0, ev_w, _⟩
    · obtain ⟨-, recs, hmem_B, -, -⟩ := Claim.run_check_transitive_lim_spec hrc0 ha0 ev_w
      obtain ⟨rB, _, hrB_addr⟩ := List.mem_map.mp hmem_B
      exact ⟨rB, hrB_addr⟩
    · rcases Claim.env_walk_all_lim_spec (V := { env := ({} : Ixon.Env), trees := [] })
          (extra := [tb]) (b := ⟨b, tb⟩) hadm (by simp) hlim hrc0 ha0 ev_w with
        hcol | ⟨-, recs, hmem_B, -, -⟩
      · exact (hnoBindColl (Claim.hashedCollision_mono hsub_w hcol)).elim
      · obtain ⟨rB, _, hrB_addr⟩ := List.mem_map.mp hmem_B
        exact ⟨rB, hrB_addr⟩
  have hrB_rec : recordOf E₀ B = some rB.c := by
    rw [← hrB_addr]
    obtain ⟨lc, hget, hraw, -⟩ :=
      hH rB.rawBytes rB.c (Core.hashed_mono hsub_w rB.hhashed) rB.hsz rB.hde rB.hdeExact
    rw [rB.hblake] at hget
    unfold recordOf; rw [hget]; simp [hraw, rB.hdeExact, Except.toOption]
  have hrB_c : rB.c = cb := Option.some.inj (hrB_rec.symm.trans hcb)
  have hmcK : Claim.MemberCheckedLimAt cs_min b t B ms k lim := by
    rcases rB.hchecked with ⟨ms', hms', hmem⟩ | hdir
    · rw [hrB_c, hms] at hms'
      have ems : ms' = ms := Ixon.ConstantInfo.muts.inj hms'.symm
      subst ems
      rw [hrB_addr] at hmem
      exact hmem k (Array.getElem?_eq_some_iff.mp hmk).1
    · exact (Claim.checked_not_block hS (hrB_addr ▸ hcb) hms (hdir.mono hsub_w)).elim
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_pa, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, hrc_chk, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmcK
  subst hbb
  obtain ⟨-, -, -, mc', ba, hget', rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_pa rbb ev_pa
  have hsub_pa_c : ∀ cl ∈ cs_pa, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_pa cl hcl)
  have hsub_ld_c : ∀ cl ∈ cs_load, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_ld cl hcl)
  have hsub_chk_c : ∀ cl ∈ cs_chk, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_chk cl hcl)
  have hk_lt_gold : k < Aiur.Library.U32.Goldilocks.modulus := by
    have hk_lt := (Array.getElem?_eq_some_iff.mp hmk).1
    have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rB.rawBytes rB.c rB.hdeExact
    have hmut_pos : ∀ l : List Ixon.MutConst, l.length ≤ (l.map Ixon.MutConst.resourceSize).sum := by
      intro l; induction l with
      | nil => simp
      | cons m rest ih =>
        have h1 : 1 ≤ m.resourceSize := by cases m <;> simp [Ixon.MutConst.resourceSize]
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hms_sz : ms.size ≤ rB.c.resourceSize := by
      have h1 := hmut_pos ms.toList
      rw [Array.length_toList] at h1
      simp only [Ixon.Constant.resourceSize, hrB_c, hms, Ixon.ConstantInfo.resourceSize]
      omega
    have hsz := rB.hsz
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hkv : ((k : F)).val = k := ZMod.val_natCast_of_lt hk_lt_gold
  rw [hkv, Array.getElem?_toList, hmk] at hget'
  injection hget' with hmc'_eq; subst mc'
  rw [hkv] at hba_eq hh_proj
  obtain ⟨ext_ld, raw, cp, blobs, hh_h, hba_h, hx_h, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld_c) rba ev_ld
  have hraw : raw = Ixon.serConstant ⟨.iPrj ⟨k.toUInt64, ixAddr bb⟩, #[], #[], #[], #[]⟩ :=
    hS.hashed_inj (Core.hashed_mono hsub_ld_c hh_h) (Core.hashed_mono hsub_pa_c hh_proj)
      (hba_h.trans hba_eq)
  rw [hraw, Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj k.toUInt64 bb)] at hx_h
  injection hx_h with hcp_eq; subst cp
  simp only [Ingress.GetCIRawResult] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', ind', v', hhB, haB, hdeB, -, hms', hind', hld', hrawI⟩ := hrawRes
  have hcb_eq : cb' = cb :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcb)
      (Core.hashed_mono hsub_ld_c hhB) haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hk64 : k.toUInt64.toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus at hk_lt_gold; omega)
  rw [hk64, Array.getElem?_toList, hmk] at hind'
  injection hind' with hi_mc; injection hi_mc with hi_eq; subst ind'
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq
  obtain ⟨-, -, -, -, -, _, blkPtr, ba_b, hba_b_eq, rba_b, hv', -⟩ := hrawI
  subst hv'
  have huns0 : ind.isUnsafe = false := by
    have hl := hlog
    simp only [IxVM.Consistency.InLogic, hms] at hl
    exact (hl (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmk))).1
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [Core.kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [Core.kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [Core.kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [Core.kciEnum] at hv
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. => simp [Core.kciEnum] at hv
  | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. => simp [Core.kciEnum] at hv
  | .Induct_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (cs1503 := cs_bm)
      (ev14 := ev_iu) (hv1240 := hv) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := evbm) (hc1634 := hc_chk) .. =>
    exfalso
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with hblkPtr _
    subst hblkPtr
    have e1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
    have e1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
    have e1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
    have ext_bm : Heap.Extends m_chk _ :=
      ev_iu.heap_extends.trans <| ev_ws.heap_extends.trans <| e1376.trans <| e1354.trans <|
        ev_emb.heap_extends.trans <| e1427.trans <| ev_es.heap_extends.trans <|
        ev_saf.heap_extends.trans ev_mk.heap_extends
    have sub_bm : ∀ cl ∈ cs_bm, cl ∈ calls :=
      fun cl hcl => hsub_chk_c cl (by rw [hc_chk]; simp [hcl])
    exact absurd rfl (hmod _ _ _ _ _ ba_b evbm sub_bm
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_bm rba_b) hba_b_eq)
  | .Induct_other_other (hv1240 := hv) (hne1975 := hneUns) .. =>
    exfalso
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with huns _
    simp [Ingress.repBoolField, huns0] at huns
    exact hneUns huns.symm
  | .Induct_other_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (m1701 := m1653) (m1749 := m1701) (m1793 := m1745) (m1841 := m1793)
      (m1854 := m_mb)
      (ev14 := ev_iu) (hv1240 := hv) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (ev1663 := ev_role)
      (ev1711 := ev_fa) (ev1759 := ev_tele)
      (hm1849 := hm1793) (ev1805 := ev_rsl) (ev1866 := ev_mc) (hc1974 := hc_chk) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with hblkPtr _
    subst hblkPtr
    have e1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
    have e1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
    have e1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
    have e1793 : Heap.Extends m1701 m1793 := by rw [hm1793]; exact Heap.Extends.snoc _ _
    have ext_mb : Heap.Extends m_chk m_mb :=
      ev_iu.heap_extends.trans <| ev_ws.heap_extends.trans <| e1376.trans <| e1354.trans <|
        ev_emb.heap_extends.trans <| e1427.trans <| ev_es.heap_extends.trans <|
        ev_saf.heap_extends.trans <| ev_mk.heap_extends.trans <| ev_mod.heap_extends.trans <|
        ev_role.heap_extends.trans <| ev_fa.heap_extends.trans <| ev_tele.heap_extends.trans <|
        e1793.trans <| ev_rsl.heap_extends.trans ev_mc.heap_extends
    have hmb_mem : (⟨"KernelModeled::check_modeled_block", [rc, blkPtr], m_mb⟩ : Call F) ∈ cs_min :=
      hsub_chk _ (by rw [hc_chk]; simp)
    have hrc_mb := hrc_chk.mono ext_mb
    have hown_mb := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_mb rba_b
    obtain ⟨out_mb, after_mb, cs_mb', ev_mb', hsub_mb', hlt_mb'⟩ := hobs_lt _ hmb_mem
    change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, blkPtr] m_mb out_mb after_mb cs_mb' at ev_mb'
    have hsub_mb'_calls : ∀ cl ∈ cs_mb', cl ∈ calls := fun cl hcl => hsub_w cl (hsub_mb' cl hcl)
    match Obs.«KernelModeled::check_modeled_block».obs ev_mb' with
    | .run (v_duavfotk := loc) (m_dndliurh := mid) (cs53 := cs_fam)
        (ev_wnggyske := ev_loc) (ev55 := ev_fam) (hc80 := hcs_mb') .. =>
      obtain ⟨rawLoc, hld_loc⟩ := locator_load ev_loc
      obtain ⟨_, _, _, _, extLoc, readLoc, _⟩ := locator_read ev_fam
      obtain ⟨bytesLoc, _, _, _, _, _, _, _, _, hpinsLoc, _, _, _⟩ :=
        Ingress.load_verified_constant_spec (Aiur.Generic.Refinement.Stream.loadValue_extend extLoc hld_loc) readLoc
      let recAddr : ByteAddr := Blake3.Pure.digest bytesLoc
      have hrecPtr : AddressRef mid recAddr loc :=
        Ingress.repAddressRef_of_load_digestV (locator_digest ev_loc hld_loc hpinsLoc)
      have hsub_fam_calls : ∀ cl ∈ cs_fam, cl ∈ calls :=
        fun cl hcl => hsub_mb'_calls cl (by rw [hcs_mb']; simp [hcl])
      have hcfMem : (⟨"KernelModeled::check_family", [rc, blkPtr, loc], mid⟩ : Call F) ∈ calls :=
        hsub_mb'_calls _ (by rw [hcs_mb']; simp)
      have hchkRec := (siblings hbd hsub_fam_calls hrecPtr
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hown_mb) ev_fam).checked hnoColl
      have hlt_fam : cs_fam.length < cs_min.length := by
        have h1 : cs_fam.length < cs_mb'.length := by
          rw [hcs_mb']; simp only [List.length_cons, List.length_append]; omega
        exact Nat.lt_trans h1 hlt_mb'
      match Obs.«KernelModeled::check_family».obs ev_fam with
      | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (ev_spdgszmw := strip)
          (ev_txlftlfq := refsRun) (hc1474 := hcs_fam) .. =>
        have hcleanEq : clean = rc :=
          role_ctx_without_axioms_eq_top (hrc_mb.mono ev_loc.heap_extends) strip
        subst clean
        have hthrough := (ev_fam.call_heap_bounds
          (cl := ⟨"KernelModeled::check_family_refs", [rc, blkPtr, loc], start⟩)
          (by rw [hcs_fam]; simp)).1
        have hextStart : Heap.Extends m_mb start := ev_loc.heap_extends.trans hthrough
        have hsubRefs : ∀ cl ∈ cs_fam, cl ∈ calls := hsub_fam_calls
        obtain ⟨bytesR, cRb, hhR, hblR, hszR, hdeR, hexR, traceR, _⟩ :=
          readChildren (calls := calls)
            ⟨ba_b, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hextStart hown_mb, rfl⟩
            ⟨_, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hthrough hrecPtr, rfl⟩
            (fun cl hcl => hsubRefs cl (by rw [hcs_fam]; simp [hcl])) refsRun
        obtain ⟨bytesR', cRb', hhR', hblR', hszR', hdeR', hexR', usedIn⟩ :=
          check_family_refs_checkedIn (calls := calls)
            ⟨ba_b, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hextStart hown_mb, rfl⟩
            ⟨_, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hthrough hrecPtr, rfl⟩
            (fun cl hcl => hsubRefs cl (by rw [hcs_fam]; simp [hcl])) refsRun
        have hbytesEq : bytesR' = bytesR := hS.hashed_inj hhR' hhR (hblR'.trans hblR.symm)
        subst bytesR'
        have hcRbEq : cRb' = cRb := Except.ok.inj (hexR'.symm.trans hexR)
        subst cRb'
        have hrecRb : recordOf E₀ (ixAddr recAddr) = some cRb := by
          obtain ⟨lc, hget, hraw, -⟩ := hH bytesR cRb hhR hszR hdeR hexR
          rw [hblR] at hget
          unfold recordOf; rw [hget]; simp [hraw, hexR, Except.toOption]
        obtain ⟨_, _, _, _, _, extTrace, smallT, listT, sortedT, _, guardRun, guardCalls⟩ := traceR
        have hsafe := Typing.assert_inner_refs_safe_spec hS hH hlim smallT
          (hrc_mb.mono (hextStart.trans extTrace)) listT sortedT guardRun guardCalls
        refine ⟨ixAddr recAddr, rc, blkPtr, loc, out_mb, m_mb, mid, after_mb, recAddr, ba_b, cRb, cs_min, cs_fam,
          hlen_min, hw_min, hmb_mem, hrc_mb, ⟨_, ev_loc⟩, hrecPtr, hown_mb, hba_b_eq, rfl,
          hcfMem, ev_fam, hsub_fam_calls, hlt_fam, hchkRec, hrecRb, ?_⟩
        rintro x ⟨c', idx, hc', hused, hlookup⟩
        cases Option.some.inj (hc'.symm.trans hrecRb)
        rw [← Assembly.usedRefIdxs_eq] at hused
        have hEdge := usedIn idx hused x hlookup
        obtain ⟨_, _, _, _, rawX, child, extX, haX, ⟨_, permit, subP⟩,
          hashX, idX, sizeX, decX, exactX, hact⟩ := hEdge
        have hrecX : recordOf E₀ x = some child := by
          obtain ⟨lc, hget, hraw, -⟩ := hH rawX child hashX sizeX decX exactX
          rw [idX] at hget
          unfold recordOf; rw [hget]; simp [hraw, exactX, Except.toOption]
        obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp hlookup
        have hfacts := hsafe idx (by simpa using hi) hused
        rw [Array.getElem_toList, hx] at hfacts
        have hcur := (hrc_mb.mono hextStart).mono (extX.trans permit.heap_extends)
        have haCur := Core.BaseSeams.addr_mono permit.heap_extends haX
        refine ⟨⟨_, _, _, _, _, _, (hrc_mb.mono hextStart).mono extX, haX, permit, subP⟩,
          hfacts.1, hfacts.2, child, hrecX, ?_⟩
        rcases hact with ⟨hlocM, _⟩ | ⟨_, _, _, lift, ⟨_, evCov⟩, hne⟩ |
            ⟨_, _, _, _, _, _, lift, ⟨_, evCov⟩, ⟨_, evCtx⟩, ⟨_, evRec, hsubRec⟩, htarget, _⟩
        · exact Or.inl (hba_b_eq ▸ hlocM)
        · have hcovAt := (Claim.walk_covered_lim_spec (hcur.mono lift)
            (Core.BaseSeams.addr_mono lift haCur) evCov).2.resolve_left hne
          refine Or.inr (Or.inl ?_)
          rcases hcovAt with ⟨ro, had, ⟨hw, _⟩ | ⟨_, hw⟩⟩
          · exact ⟨ro, had, Or.inl hw⟩
          · exact ⟨ro, had, Or.inr ((Claim.anchorCoveredRole_mem_coveredAnchors ro).mp hw)⟩
        · have hpass := lift.trans evCov.heap_extends
          obtain ⟨more, hwalk⟩ := Claim.walk_ctx_lim_spec (hcur.mono hpass)
            (Core.BaseSeams.addr_mono hpass haCur) evCtx
          rcases hwalk with rfl | ⟨hcovAt, _⟩
          · obtain ⟨_, rsX, hmemX, hclX, _⟩ :=
              Claim.run_check_transitive_lim_spec (hcur.mono (hpass.trans more)) htarget evRec
            rcases hfacts.2 with hcovX | hokX
            · exact Or.inr (Or.inl hcovX)
            · have hmemX' : x ∈ (rsX.map (Claim.TopRec.mono hsubRec)).map (·.addr) := by
                rwa [Claim.map_addr_topRec_mono]
              obtain ⟨rs', hmem', hstand'⟩ :=
                standingRecs_of_needOk_top hS hH hadm hlim hrecX hfacts.1 hokX hmemX'
                  (hclX.mono hsubRec)
              exact Or.inr (Or.inr (hTopWalk x ⟨child, hrecX⟩ ⟨rs', hmem', hstand'⟩))
          · refine Or.inr (Or.inl ?_)
            rcases hcovAt with ⟨ro, had, ⟨hw, _⟩ | ⟨_, hw⟩⟩
            · exact ⟨ro, had, Or.inl hw⟩
            · exact ⟨ro, had, Or.inr ((Claim.anchorCoveredRole_mem_coveredAnchors ro).mp hw)⟩

/-- **Unconditional typing-half `OrdinaryTypingStepsPrefix`** from `OrdinaryAssemblyHooks`:
wires `OrdinaryGraphsClosure.ordinaryFamGraph_of_walkTop_uncond`, plain unit steps (value,
definition block, late recursor), native block hook, unconditional `otherBlock` refusal,
modeled family hook, and twin recursor steps (`fam B = some` and `fam B = none`). -/
theorem ordinary_typingStepsPrefix_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    ∀ calls, OrdinaryTypingStepsPrefix.{u} calls := by
  intro calls hbd hobs hfamMod b t seeds E₀ lim Top rank hOrd hG hseedWalk hbindNC
    R Ec envT hshape hpf hagree hRecEc hst hcanonCov
  obtain ⟨TopPlus, rankPlus, _, hOrdPlus, hGPlus, hTopWalk⟩ :=
    ordinaryTop_extend_allWalks_top hOrd hG
  let Top' := WalkTop calls b t E₀ lim TopPlus seeds
  let fam := ordinaryFamTopMin calls b t envT E₀ lim TopPlus seeds
  let twin := ordinaryTwin E₀ Top' fam (ordinaryIsTwinOf calls b t E₀ lim Top' envT)
  obtain ⟨rank', hsubTop, hG', hFG⟩ :=
    ordinaryFamGraph_of_walkTop_uncond hbd hOrdPlus hGPlus hseedWalk hbindNC hshape hpf.facts hagree
  have hW := hOrdPlus.1
  have ht : t.check = .ok () := hW.check_ok
  have htwf : t.wf = true := hpf.facts.envInv.tableWf
  have hS := hW.runStore
  have hH := hW.hashedStored
  obtain ⟨tb, hadm⟩ := hW.table
  have hncBind := hbindNC tb hadm
  have hhasCall : ∀ a, Top' a → ∃ cs, TopWalkCallIn calls b t lim a cs :=
    fun _ ha => walkTop_has_call hS hH hW.topLim hadm hncBind hseedWalk ha
  have hStepCtx : Typing.StepCtx.{u} calls t R envT E₀ Ec :=
    ⟨hshape, hRecEc, hst.runRecord, hst.runBlob, hst.good⟩
  have hCovStored : ∀ x, Covered t x → StoredAt t envT x := by
    intro x ⟨ro, had, hw⟩
    have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
      simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
    have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
    have hfind : ∃ ci, envT.find? (.role ro) = some ci := by
      rcases hw with hw | ha
      · obtain ⟨ci, hf, _⟩ := hshape.kept _ ro x trivial hrg (Or.inl (Or.inl hw)) had
        exact ⟨ci, hf⟩
      · have hcase : ro ∈ IxVM.Consistency.shapeAnchors ∨ ro ∈ IxVM.Consistency.preludeRoles := by
          simp only [coveredAnchors, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rcases hcase with hs | hp
        · obtain ⟨ci, hf, _⟩ := hshape.kept _ ro x trivial hrg (Or.inl (Or.inr hs)) had
          exact ⟨ci, hf⟩
        · obtain ⟨ci, hf, _⟩ := hshape.preludeKept _ ro x trivial hrg hp had
          exact ⟨ci, hf⟩
    obtain ⟨ci, hf⟩ := hfind
    exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
  refine ⟨Top', rank', fam, twin, hG', hFG, ?_, ?_, ?_, ?_⟩
  · -- 1. Plain unit step (`fam A = none`, `twin A = none`)
    intro A c hT' hU hc hlog hkind hfa htw Reg env hextT hstepInv hrefs hfresh
    have hTa : TopPlus A := hsubTop A hT'
    have hns_of_fresh : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
      intro x hx hst'
      obtain ⟨ci, hci, hname⟩ := hst'
      have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hextT ci hci, hname⟩
      rw [hfresh x hx] at hs; cases hs
    have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
      fun x hx => Typing.keyFree_of_not_stored hshape ht (hns_of_fresh x hx)
    have hinert : Typing.InertClause t c := hW.inertClause hTa hc
    have hcover : ∀ env', Typing.HandedRefs t envT E₀ A c env' → Typing.CoverAt t env' c :=
      Typing.coverAt_of_graph hG' hshape htwf hT' hc
        (hW.need_of_safe_edges hW.safeRefs hTa hc hkind hlog)
    have hstored : Decl.UsedRefsStored t env c :=
      Typing.usedRefsStored_of_cover (hcover env ⟨hextT, hrefs, hfresh⟩) hinert
    obtain ⟨c', hc', hchk⟩ := hW.checked A hTa
    rw [Option.some.inj (hc'.symm.trans hc)] at hchk
    rcases hkind with ⟨d, hd⟩ | ⟨rc, hrc⟩ | ⟨ms, hms⟩
    · -- Standalone value (`defn`/`thm`/`opaque`)
      have hchkA : Claim.CheckedLimAt calls b t A lim := by
        rcases hchk with ⟨ms', hms', _⟩ | hdir
        · rw [hd] at hms'; cases hms'
        · exact hdir
      have hxA : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inl ⟨d, hd⟩⟩
      obtain ⟨cn, ci₀, hname, hfreshCn, hext, hreads, hsto, hinvReg', hcomp', hhk', hnat', hUp'⟩ :=
        plainValue_prefixStep ht hS hst hc hd hlog hchkA (hkeys A hxA) hstepInv hstored (hfresh A hxA)
      refine ⟨[cn], Reg, List.nodup_singleton _,
        fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfreshCn,
        hext, ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
          hnat' Ec hstepInv.nativeReg⟩, ?_, ?_⟩
      · intro x hx
        rcases hx with ⟨rfl, _⟩ | ⟨ms', _, _, hms', _, _⟩
        · exact ⟨cn, List.mem_singleton.mpr rfl, ci₀, hname, hreads, hsto⟩
        · rw [hd] at hms'; cases hms'
      · intro ci hci
        rw [List.mem_singleton.mp hci]
        exact Or.inl ⟨A, hxA, hname⟩
    · -- Standalone late recursor (`recr`)
      have hxA : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inr (Or.inl ⟨rc, hrc⟩)⟩
      have harm : Typing.RecArmRun calls t A lim := Typing.recArmRun_of_walk hW hTa hc hrc
      have hres : Typing.RecMajorFreshNotBasis.{u} t envT E₀ Ec lim A c rc :=
        Typing.recMajorFreshNotBasis_of_walk hW hStepCtx hTa hc hrc ht hS hst hinert hcover
          (hns_of_fresh A hxA)
      obtain ⟨cn, ci₀, hname, hfreshCn, hext, hreads, hsto, hinvReg', hcomp', hhk', hnat', hUp'⟩ :=
        plainRecLate_prefixStep harm hc hlog hrc ht hS hH hst hinert hcover (hkeys A hxA) hres
          hextT hstepInv hrefs (hfresh A hxA)
      refine ⟨[cn], Reg, List.nodup_singleton _,
        fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfreshCn,
        hext, ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
          hnat' Ec hstepInv.nativeReg⟩, ?_, ?_⟩
      · intro x hx
        rcases hx with ⟨rfl, _⟩ | ⟨ms', _, _, hms', _, _⟩
        · exact ⟨cn, List.mem_singleton.mpr rfl, ci₀, hname, hreads, hsto⟩
        · rw [hrc] at hms'; cases hms'
      · intro ci hci
        rw [List.mem_singleton.mp hci]
        exact Or.inl ⟨A, hxA, hname⟩
    · -- Mutual block (`muts ms`)
      have hchkMem : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls b t A ms k lim := by
        rcases hchk with ⟨ms', hms', hm⟩ | hdir
        · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
          subst ems; exact hm
        · exact (Claim.checked_not_block hS hc hms hdir).elim
      by_cases hdefs : ∀ (i : Nat) (m : Ixon.MutConst), ms[i]? = some m →
          ∃ d : Ixon.Definition, m = .defn d
      · -- Definition block
        obtain ⟨new, hnd', hfr', hext, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
          plainDefnBlock_prefixStep ht hS hH hst hc hms hlog hdefs hchkMem hkeys
            hstepInv hstored hfresh
        exact ⟨new, Reg, hnd', hfr', hext,
          ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
            hnat' Ec hstepInv.nativeReg⟩, hreads, fun ci hci => Or.inl (hnames ci hci)⟩
      · by_cases hone : ∃ ind : Ixon.Inductive, ms = #[.indc ind]
        · -- 1-member inductive block: native route → `hooks.nativeBlk`, modeled route → contradicts `fam A = none`
          obtain ⟨ind, rfl⟩ := hone
          have hmem0 := hG'.members A c #[.indc ind] hT' hc hms 0 (.indc ind) rfl
          have hbrec : Typing.BlockUnitRecord E₀ A c ind :=
            ⟨hc, hms, hlog, hmem0.1, fun j hj => hmem0.2 ind j rfl hj⟩
          by_cases hnat : Typing.NativeRouteAt calls A
          · obtain ⟨new, Reg', hnd', hfr', hext, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
              hooks.nativeBlk ht hS hst hbrec (hchkMem 0 (by simp)) hnat hstepInv hstored
                hfresh hkeys hcanonCov
            exact ⟨new, Reg', hnd', hfr', hext,
              ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
                hnat' Ec hstepInv.nativeReg⟩, hreads, hnames⟩
          · exfalso
            have hmod : Typing.ModeledRouteAt calls A :=
              (Typing.modeled_of_offNativeRoute hS hst hcanonCov hbrec
                (Or.inl ⟨#[.indc ind], hms, hchkMem⟩) hnat).1
            obtain ⟨rb, hcall⟩ := modeledCallAtTopMin_of_modeledRoute hOrdPlus hbd hadm hncBind
              hTopWalk hc hms hlog (k := 0) rfl hmod (hhasCall A hT')
            have hx0 : ConstAddrOf A c (memberAddr A 0 (.indc ind)) :=
              Or.inr ⟨#[.indc ind], 0, .indc ind, hms, rfl, Or.inl rfl⟩
            have hMod : IsModeledUnitTopMin calls b t envT E₀ lim TopPlus seeds A :=
              ⟨hT', ⟨c, #[.indc ind], hc, hms, by simp, fun m hm => by
                  simp at hm; exact ⟨ind, hm⟩⟩,
                ⟨c, hc, hlog, _, hx0, hns_of_fresh _ hx0⟩, ⟨rb, hcall⟩⟩
            have hsome : fam A = some (Classical.choose hMod.2.2.2) := by
              dsimp only [fam, ordinaryFamTopMin]; exact dite_eq_left hMod
            exact nomatch hfa.symm.trans hsome
        · -- `otherBlock`: multi-inductive contradicts `fam A = none`, all-recursors contradicts `twin A = none`
          exfalso
          have hnotOne : ∀ ind : Ixon.Inductive, ms ≠ #[.indc ind] := fun ind h => hone ⟨ind, h⟩
          rcases hW.otherBlock_cases hTa hc hms hdefs hnotOne with ⟨hsize, hallInd⟩ | ⟨hpos, hallRec⟩
          · have hmod : Typing.ModeledRouteAt calls A :=
              (Typing.modeledRouteAt_of_multi ht hst hc hms hsize hallInd).1
            obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 :=
              ⟨ms[0], Array.getElem?_eq_getElem (by omega)⟩
            obtain ⟨ind0, rfl⟩ := hallInd m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
            obtain ⟨rb, hcall⟩ := modeledCallAtTopMin_of_modeledRoute hOrdPlus hbd hadm hncBind
              hTopWalk hc hms hlog hm0 hmod (hhasCall A hT')
            have hx0 : ConstAddrOf A c (memberAddr A 0 (.indc ind0)) :=
              Or.inr ⟨ms, 0, .indc ind0, hms, hm0, Or.inl rfl⟩
            have hMod : IsModeledUnitTopMin calls b t envT E₀ lim TopPlus seeds A :=
              ⟨hT', ⟨c, ms, hc, hms, by omega, hallInd⟩,
                ⟨c, hc, hlog, _, hx0, hns_of_fresh _ hx0⟩, ⟨rb, hcall⟩⟩
            have hsome : fam A = some (Classical.choose hMod.2.2.2) := by
              dsimp only [fam, ordinaryFamTopMin]; exact dite_eq_left hMod
            exact nomatch hfa.symm.trans hsome
          · obtain ⟨B, hIndB, hcf⟩ := recBlock_checkFamilyObs_of_member hW hbd hc hms hpos
              hallRec (hchkMem 0 hpos)
            have hRecR : OrdinaryFamRecRecord E₀ A c ms :=
              ⟨hc, hms, hallRec, fun i m hm => (hG'.members A c ms hT' hc hms i m hm).1⟩
            have hTwP : Top' A ∧ Unclaimed fam A ∧
                (∃ crb' rs', OrdinaryFamRecRecord E₀ A crb' rs' ∧ rs'.size ≠ 0) ∧
                (∃ B, ordinaryIsTwinOf calls b t E₀ lim Top' envT B A) :=
              ⟨hT', hU, ⟨c, ms, hRecR, by omega⟩, ⟨B, hIndB, hcf⟩⟩
            have hsome : twin A = some (Classical.choose hTwP.2.2.2) := by
              dsimp only [twin, ordinaryTwin]; exact dite_eq_left hTwP
            exact nomatch htw.symm.trans hsome
  · -- 2. Modeled family block step (`fam A = some rb`)
    intro A c rb crb rs hT' hc hlog hkind hfa hR Reg env hextT hstepInv hrefsA hrefsRb hfreshA hfreshRb
    have hnsA : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
      intro x hx ⟨ci, hci, hname⟩
      have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hextT ci hci, hname⟩
      rw [hfreshA x hx] at hs; cases hs
    have hnsRb : ∀ x, ConstAddrOf rb crb x → ¬ StoredAt t envT x := by
      intro x hx ⟨ci, hci, hname⟩
      have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hextT ci hci, hname⟩
      rw [hfreshRb x hx] at hs; cases hs
    have hkeysA : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
      fun x hx => Typing.keyFree_of_not_stored hshape ht (hnsA x hx)
    have hkeysRb : ∀ x, ConstAddrOf rb crb x → Decl.KeyFree (keyOf t x) :=
      fun x hx => Typing.keyFree_of_not_stored hshape ht (hnsRb x hx)
    have hm := (ordinaryFamTopMin_spec hfa).2.2.2
    have hgate : OrdinaryGateAt calls t E₀ A rb :=
      ordinaryGateAt_of_modeledCallAtTopMin ht hbd hobs hS hc hm
    have hcf : CheckFamilyCallAt calls b t E₀ lim A rb :=
      (modeledCallAtTopMin_facts hS hH hm).1
    have hrefsBoth : ∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
          ¬ NeedOk E₀ x := by
      intro x hux
      rcases hux with huA | huRb
      · rcases hrefsA x huA with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h3))
      · exact hrefsRb x huRb
    obtain ⟨new, block, nP, hnd', hfr', hnaB, hpinB, hrun, hreads, hnames, -, hUpAll⟩ :=
      hooks.famStep ht hbd hobs hfamMod hS hH hst hcanonCov hgate hR hcf hc hlog hkind
        hstepInv hrefsBoth hfreshA hfreshRb hkeysA hkeysRb
    have hext : EnvExt env ⟨new ++ env.consts⟩ :=
      blockRouteJ_envExt hrun
    have hnd₂ : ((new ++ env.consts).map (·.name)).Nodup :=
      nodup_append_fresh_top hnd' hstepInv.envInvReg.nodup hfr'
    have hinvReg' : UniformEnvInvReg.{u} t Reg ⟨new ++ env.consts⟩ :=
      uniformEnvInvReg_of_blockRoute hstepInv.envInvReg hnaB hpinB hrun hnd₂
    have hcomp' : NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg :=
      hstepInv.capsComp.of_blockRouteJ hrun
    have hhk' : HashKeyed t ⟨new ++ env.consts⟩ :=
      hashKeyed_append ht hstepInv.hashKeyed fun ci hci => by
        rcases hnames ci hci with ⟨x, hxA | hxRb, hnm⟩ | ⟨k, s', haux⟩
        · obtain ⟨_, _, ci₀, _, ⟨cx, hcx, _⟩, _⟩ := hreads x (Or.inl hxA)
          exact Or.inl ⟨x, hnm, address_size_of_record hS hcx⟩
        · obtain ⟨_, _, ci₀, _, ⟨cx, hcx, _⟩, _⟩ := hreads x (Or.inr hxRb)
          exact Or.inl ⟨x, hnm, address_size_of_record hS hcx⟩
        · exact Or.inr (Or.inr ⟨k, s', haux⟩)
    have hA_notNative : ¬ Typing.NativeAt Ec A := by
      intro ⟨bq, h1, h1', cs1, bb, ev1, hnc1, hbd1, hbb, hbbEq⟩
      have hcf' := hcf
      obtain ⟨rc_cf, blk_cf, recBlk_cf, _, h_cf, _, _, own_cf, _, _,
        _, hown_cf, hownEq, _, _, hcfMem, _, _, _⟩ := hcf'
      obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
        hfamMod rc_cf blk_cf recBlk_cf h_cf own_cf hcfMem hown_cf
      have hag := Route.block_is_modeled_agrees (E := Ec)
        (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub_mod hcol))
        (RomBound.bounded_mono hbd hsub_mod) hb_mod ev_mod
      have hcovMod : Ingress.CanonicalHashCoverage Ec cs_mod :=
        fun bytes val hh hsz hex => hcanonCov bytes val (Core.hashed_mono hsub_mod hh) hsz hex
      obtain ⟨v, hv⟩ := hag.known hcovMod
      have hrv := hag.value v hv
      have hrouteA : Route.blockRoute Ec A = some true := by
        cases v with
        | true => rwa [hownEq] at hv
        | false => exact (hne_mod (hrv.trans Route.bit_false)).elim
      have hag1 := Route.block_is_modeled_agrees (E := Ec) hnc1 hbd1 hbb ev1
      rw [hbbEq] at hag1
      have hrv1 := hag1.value true hrouteA
      exact absurd (Aiur.Value.field.inj (hrv1.trans Route.bit_true)) (by decide)
    have hnat' : UniformNativeReg t Ec ⟨new ++ env.consts⟩ Reg :=
      uniformNativeReg_of_familyStep ht hR hc (fun ms hms => hG'.members A c ms hT' hc hms)
        hA_notNative (famStoreHolds_self_top hst) hstepInv.nativeReg hrun hnames
    exact ⟨new, hnd', hfr', hext,
      ⟨hinvReg', hcomp', hhk', hUpAll Ec lim (famStoreHolds_self_top hst) hstepInv.prefixInv, hnat'⟩,
      fun x hx => hreads x (Or.inl hx),
      fun x hx => hreads x (Or.inr hx),
      hnames⟩
  · -- 3. Twin recursor step when `fam B = some rb`
    intro A c B rb crb hT' hc hlog htw hfb hcrb Reg env hextT hstepInv hrefs hrbSt hfresh
    obtain ⟨_, _, _, hIndB, hcf⟩ := ordinaryTwin_spec htw
    have hnsA : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
      intro x hx ⟨ci, hci, hname⟩
      have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hextT ci hci, hname⟩
      rw [hfresh x hx] at hs; cases hs
    have hkeysA : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
      fun x hx => Typing.keyFree_of_not_stored hshape ht (hnsA x hx)
    have hcrbEc : recordOf Ec rb = some crb :=
      (recordOf_eq_recordAt_of_decoded hst.decoded rb).trans (hst.runRecord rb crb hcrb)
    obtain ⟨new, hnd', hfr', hext, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
      ordinaryTwinPrefixStep_of_slots hooks.twinSlots ht hbd hobs hS hH hst hIndB hcf hc hlog
        hcrbEc hstepInv hrefs hrbSt hfresh hkeysA
    exact ⟨new, hnd', hfr', hext,
      ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
        hnat' Ec hstepInv.nativeReg⟩, hreads, hnames⟩
  · -- 4. Pre-stored twin recursor step when `fam B = none`
    intro A c B hT' hc hlog htw hfb Reg env hextT hstepInv hrefs hfresh
    obtain ⟨_, _, _, hIndB, hcf⟩ := ordinaryTwin_spec htw
    have hnsA : ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
      intro x hx ⟨ci, hci, hname⟩
      have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hextT ci hci, hname⟩
      rw [hfresh x hx] at hs; cases hs
    have hkeysA : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
      fun x hx => Typing.keyFree_of_not_stored hshape ht (hnsA x hx)
    obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, _, hrec0, _, _, _, _, _, _, _, _, hu0⟩ :=
      checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
    -- From `FamCallsModeled`, `B` is on the modeled route (`Route.blockRoute Ec B = some true`)
    have hrouteEc : Route.blockRoute Ec B = some true := by
      have hcf' := hcf
      obtain ⟨rc_cf, blk_cf, recBlk_cf, _, h_cf, _, _, own_cf, _, _,
        _, hown_cf, hownEq, _, _, hcfMem, _, _, _⟩ := hcf'
      obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
        hfamMod rc_cf blk_cf recBlk_cf h_cf own_cf hcfMem hown_cf
      have hag := Route.block_is_modeled_agrees (E := Ec)
        (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub_mod hcol))
        (RomBound.bounded_mono hbd hsub_mod) hb_mod ev_mod
      have hcovMod : Ingress.CanonicalHashCoverage Ec cs_mod :=
        fun bytes val hh hsz hex => hcanonCov bytes val (Core.hashed_mono hsub_mod hh) hsz hex
      obtain ⟨v, hv⟩ := hag.known hcovMod
      have hrv := hag.value v hv
      cases v with
      | true => rwa [hownEq] at hv
      | false => exact (hne_mod (hrv.trans Route.bit_false)).elim
    have hmodB : Typing.ModeledRouteAt calls B := by
      intro bp r₁ h₁ h₁' cs₁ b₁ ev₁ hsub₁ hb₁ hb₁Eq hr₁
      have hag1 := Route.block_is_modeled_agrees (E := Ec)
        (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub₁ hcol))
        (RomBound.bounded_mono hbd hsub₁) hb₁ ev₁
      rw [hb₁Eq] at hag1
      have hrv1 := hag1.value true hrouteEc
      rw [hr₁] at hrv1
      exact absurd (Aiur.Value.field.inj (hrv1.trans Route.bit_true)) (by decide)
    -- `Core.iprjAddr B 0` must already be stored in `envT` (else `fam B = some ...`)
    have hst0 : StoredAt t envT (Core.iprjAddr B 0) := by
      by_contra hns0
      have hncov0 : ¬ Covered t (Core.iprjAddr B 0) := fun hcov => hns0 (hCovStored _ hcov)
      have hT0 : Top' (Core.iprjAddr B 0) := WalkTop.used hT' hu0 hncov0
      have hTB : Top' B := by
        have ho : Ix.Cert.ownerOf (Core.iprjAddr B 0) (memberProjection B 0 (.indc ind₀)) = B := rfl
        rw [← ho]
        exact WalkTop.owner hT0 hrec0 (memberProjection_isProj B 0 (.indc ind₀))
      have hlogB : InLogic cb := by
        have hsafeA : Claim.SourceSafe E₀ A :=
          Claim.SourceSafe.of_unit hc (Or.inr (Or.inr (by
            obtain ⟨_, _, ⟨_, _, hR, _⟩, _⟩ := ordinaryTwin_spec htw
            exact ⟨_, Option.some.inj (hR.record.symm.trans hc) ▸ hR.muts⟩))) hlog
        have hsafe0 := hW.safeRefs A (Core.iprjAddr B 0) (hsubTop A hT') hsafeA hu0 hncov0
        exact (hsafe0 _ hrec0).2 cb hcbE
      obtain ⟨rb', hcallB⟩ := modeledCallAtTopMin_of_modeledRoute hOrdPlus hbd hadm hncBind
        hTopWalk hcbE hmsB hlogB hm0 hmodB (hhasCall B hTB)
      have hx0 : ConstAddrOf B cb (Core.iprjAddr B 0) :=
        Or.inr ⟨ms, 0, .indc ind₀, hmsB, hm0, Or.inl rfl⟩
      have hModB : IsModeledUnitTopMin calls b t envT E₀ lim TopPlus seeds B :=
        ⟨hTB, hIndB, ⟨cb, hcbE, hlogB, _, hx0, hns0⟩, ⟨rb', hcallB⟩⟩
      have hsome : fam B = some (Classical.choose hModB.2.2.2) := by
        dsimp only [fam, ordinaryFamTopMin]; exact dite_eq_left hModB
      exact nomatch hfb.symm.trans hsome
    -- From `hst0`, all of `B` is stored in `envT`, and `recordOf R B = some cb`
    have hneB0 : B ≠ Core.iprjAddr B 0 := by
      intro heq
      rw [← heq, hcbE] at hrec0
      have hi := congrArg Ixon.Constant.info (Option.some.inj hrec0)
      rw [hmsB] at hi; simp [memberProjection] at hi
    have hblkB : BlockStored t envT B ms :=
      hpf.facts.whole E₀ hagree (Core.iprjAddr B 0) B (memberProjection B 0 (.indc ind₀)) cb ms
        (find_isSome_of_storedAt hst0) hrec0 rfl hneB0 hcbE hmsB
    have hBstored : ∀ x, ConstAddrOf B cb x → StoredAt t envT x := by
      intro x hx
      rcases hx with ⟨rfl, hs⟩ | ⟨ms', i, m, hms', hm, hxm⟩
      · exact (standalone_not_block hs ⟨ms, hmsB⟩).elim
      · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hmsB)
        subst ems
        rcases hxm with rfl | ⟨ind', j, rfl, hj, rfl⟩
        · exact storedAt_of_find_isSome_top (hblkB i m hm).1
        · exact storedAt_of_find_isSome_top ((hblkB i (.indc ind') hm).2 ind' j rfl hj)
    have hRB : recordOf R B = some cb := by
      obtain ⟨ci0, hci0Mem, hci0Name⟩ := hst0
      have hci0C : ci0 ∈ (claimedEnv envT).consts := by
        rw [hpf.facts.envInv.clean.claimed]; exact hci0Mem
      rcases hshape.reading.provenance ci0 hci0C with ⟨tbl, rfl⟩ | hpin | ⟨a', -, ci₀, hrR, hsto⟩
      · exact absurd hci0Name.symm (keyOf_nonAux t _ tbl.structName .projTable)
      · have hrec0Ec : recordOf Ec (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) :=
          (recordOf_eq_recordAt_of_decoded hst.decoded _).trans (hst.runRecord _ _ hrec0)
        exact (pinnedBasis_not_modeled_top htwf hshape.prelude hRecEc
          hrec0Ec hrouteEc hpin hci0Name).elim
      · have hstNm : ci0.name = ci₀.name := by
          cases ci0 <;> cases ci₀ <;> first | exact hsto.2.elim | exact hsto.1.1
        have ea' : Core.iprjAddr B 0 = a' :=
          Assembly.keyOf_injective ht
            (hci0Name.symm.trans (hstNm.trans (Typing.readsIn_name hrR)))
        subst ea'
        obtain ⟨c0R, hc0R, hread0⟩ := hrR
        have hc0Eq : c0R = memberProjection B 0 (.indc ind₀) :=
          (hagree.1 _ _ _ hrec0 hc0R).symm
        rw [hc0Eq] at hread0
        obtain ⟨cbR, _, _, hmemR, _⟩ := hread0
        have hRB' : recordOf R B = some cbR := hmemR.1
        have ecb : cbR = cb := (hagree.1 _ _ _ hcbE hRB').symm
        rw [ecb] at hRB'; exact hRB'
    have hrouteR : Route.blockRoute R B = some true :=
      Binding.FamilyRecon.blockRoute_of_sub
        (fun x cx hx => (recordOf_eq_recordAt_of_decoded hRecEc.1 x).trans (hRecEc.2.1 x cx hx))
        hshape.usedClosed (by unfold Binding.FamilyFlat.Held; rw [hRB]; rfl) true hrouteEc
    obtain ⟨new, hnd', hfr', hext, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
      ordinaryTwinStoredPrefixStep_of_slots hooks.twinSlots ht hbd hobs hS hH hst hpf.facts hagree
        hRB hrouteR hBstored hIndB hcf hc hlog hextT hstepInv hrefs hfresh hkeysA hRecEc
    exact ⟨new, Reg, hnd', hfr', hext,
      ⟨hinvReg', hcomp', hhk', hUp' Ec lim (unitStoreHolds_self_top hst) hstepInv.prefixInv,
        hnat' Ec hstepInv.nativeReg⟩, hreads, hnames⟩

/-- **Top-level typing-half `SourceSoundBounded (TypingSpecOn.{u} OrdinaryPrefixFacts.{u})`**
parameterized ONLY by `OrdinaryAssemblyHooks.{u}`. -/
theorem ordinary_typingSpecPrefix_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    SourceSoundBounded (TypingSpecOn.{u} OrdinaryPrefixFacts.{u}) :=
  ordinary_typingSpecPrefix_of_steps (ordinary_typingStepsPrefix_of_hooks hooks)

/-! ## Section 5B: Prefix-Threaded Binding-Group Closure Fold, Group Step `6..79`, and Binding Export -/

private theorem ordinaryRecordsAt_consts_top {E : Ixon.Env} {S : _root_.Address → Prop}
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

private theorem recordOf_of_storeLe_top {R₁ R₂ : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R₂ a = some c := by
  unfold recordOf at h ⊢
  cases hg : R₁.consts.get? a with
  | none => rw [hg] at h; cases h
  | some lc => rw [hg] at h; rw [hle.1 a lc hg]; exact h

private theorem recordsFor_of_storeLe_top {R₁ R₂ E : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    (h : RecordsFor R₂ E) : RecordsFor R₁ E :=
  ⟨h.1, fun a c ha => h.2.1 a c (recordOf_of_storeLe_top hle ha),
   fun x b hb => h.2.2.1 x b (hle.2 x b hb), h.2.2.2⟩

private theorem storesAgree_of_storeLe_top {R₁ R₂ E : Ixon.Env}
    (hle : GroupStoreLe R₁ R₂) (h : StoresAgree R₂ E) : StoresAgree R₁ E :=
  ⟨fun x c₁ c₂ h1 h2 => h.1 x c₁ c₂ h1 (recordOf_of_storeLe_top hle h2),
   fun x b₁ b₂ h1 h2 => h.2 x b₁ b₂ h1 (hle.2 x b₂ h2)⟩

private theorem readsIn_mono_top {t : RoleTable} {s₁ s₂ : Ix.Kernel.Reader.Store}
    {b₁ b₂ : _root_.Address → Option ByteArray}
    (hs : ∀ a c, s₁ a = some c → s₂ a = some c)
    (hb : ∀ a bl, b₁ a = some bl → b₂ a = some bl)
    {a : _root_.Address} {ci : ConstantInfo .anon}
    (h : ReadsIn t s₁ b₁ a ci) : ReadsIn t s₂ b₂ a ci :=
  IxVM.Consistency.ReadsIn.mono hs hb h

private theorem keptIn_of_storeLe_top {t : RoleTable} {R₁ R₂ : Ixon.Env}
    (hle : GroupStoreLe R₁ R₂) {a : _root_.Address} {ci : ConstantInfo .anon}
    (h : KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci) :
    KeptIn t (recordOf R₂) (fun x => R₂.blobs.get? x) a ci := by
  obtain ⟨hax, ci₀, hr, hst⟩ := h
  refine ⟨fun c ax hc hinfo => ?_, ci₀,
    readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle) (fun _ _ => hle.2 _ _) hr, hst⟩
  obtain ⟨c₁, hc₁, _⟩ := hr
  have e : c₁ = c := Option.some.inj ((recordOf_of_storeLe_top hle hc₁).symm.trans hc)
  exact hax c₁ ax hc₁ (e ▸ hinfo)

private theorem closureStoreOf_le_left_top {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    (hdec : ∀ x lc, R.consts.get? x = some lc → ∃ c, Ixon.deConstantExact lc.rawBytes = .ok c)
    (hle : GroupStoreLe R R') : GroupStoreLe R (closureStoreOf t g R R') := by
  refine ⟨fun x lc hx => ordinaryRecordsAt_consts_top.mpr ⟨?_, hle.1 x lc hx⟩, hle.2⟩
  rintro ⟨-, hnew⟩
  obtain ⟨c, hc⟩ := hdec x lc hx
  have h1 : recordOf R x = some c := by unfold recordOf; rw [hx]; simp [hc, Except.toOption]
  have h2 := hnew.2; rw [h1] at h2; cases h2

private theorem closureStoreOf_le_right_top {t : RoleTable} {g : Nat} {R R' : Ixon.Env} :
    GroupStoreLe (closureStoreOf t g R R') R' :=
  ⟨fun _ _ hx => (ordinaryRecordsAt_consts_top.mp hx).2, fun _ _ h => h⟩

private theorem groupStore_six_top (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) :
    ordinaryGroupStore' calls bAddr t E₀ 6 = IxVM.Refinement.StoreInhabit.basisStore := by
  unfold ordinaryGroupStore'
  exact ite_eq_left (Nat.le_refl 6)

private theorem groupStore_above_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} (hg : 6 < g) :
    ordinaryGroupStore' calls bAddr t E₀ g =
      ordinaryRecordsAt E₀ (OrdinaryStoredBelow calls bAddr t E₀ g) := by
  unfold ordinaryGroupStore'
  exact ite_eq_right (Nat.not_le_of_lt hg)

private theorem groupStore_consts_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? a = some lc ↔
      OrdinaryStoredBelow calls bAddr t E₀ g a ∧ E₀.consts.get? a = some lc := by
  by_cases h6 : g = 6
  · subst h6
    rw [groupStore_six_top]
    constructor
    · intro h
      exact ⟨Or.inl (by rw [h]; rfl), hb a lc h⟩
    · rintro ⟨hs, hE⟩
      rcases hs with hs | ⟨k, hk6, hk, -⟩
      · obtain ⟨lc', hlc'⟩ := Option.isSome_iff_exists.mp hs
        have hE' := hb a lc' hlc'
        rw [hE] at hE'
        have elc : lc' = lc := Option.some.inj hE'.symm
        rw [← elc]; exact hlc'
      · omega
  · rw [groupStore_above_top (by omega)]
    exact ordinaryRecordsAt_consts_top

private theorem groupStore_mono_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) := by
  constructor
  · intro a lc h
    obtain ⟨hs, hE⟩ := (groupStore_consts_top hb hg).mp h
    refine (groupStore_consts_top hb (Nat.le_succ_of_le hg)).mpr ⟨?_, hE⟩
    rcases hs with h1 | ⟨k, hk6, hk, hadd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, hk6, by omega, hadd⟩
  · intro a b h
    by_cases h6 : g = 6
    · subst h6
      rw [groupStore_six_top] at h
      have h' : IxVM.Refinement.StoreInhabit.basisStore.blobs.get? a = none :=
        TableInhabit.emptyStore_blobs a
      rw [h'] at h; cases h
    · rw [groupStore_above_top (by omega)] at h
      rw [groupStore_above_top (by omega)]
      exact h

private theorem groupStore_loaded_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g) E₀ := by
  refine ⟨fun a lc h => ((groupStore_consts_top hb (Nat.le_of_lt hg)).mp h).2, fun a b h => ?_⟩
  rw [groupStore_above_top hg] at h; exact h

private theorem groupStore_hashed_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) : EnvSelfHashed (ordinaryGroupStore' calls bAddr t E₀ g) := by
  have hle := groupStore_loaded_top (calls := calls) (bAddr := bAddr) (t := t) hb hg
  exact ⟨fun a lc h => (hS.loaded.1 a lc (hle.1 a lc h)).2,
         fun a b h => (hS.loaded.2 a b (hle.2 a b h)).2⟩

private theorem groupStore_committed_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hC : OrdinaryCollisionFree calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) : AgreesCommitted (ordinaryGroupStore' calls bAddr t E₀ g) := by
  have hle := groupStore_loaded_top (calls := calls) (bAddr := bAddr) (t := t) hb hg
  intro p hp lc h
  obtain ⟨hh, hbl⟩ := hC.runStore.loaded.1 p.1 lc (hle.1 p.1 lc h)
  exact hC.committed p hp lc.rawBytes hh hbl

private theorem groupStore_zeroFree_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hC : OrdinaryCollisionFree calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? Ix.HostAdmission.Merkle.padding = none ∧
    (ordinaryGroupStore' calls bAddr t E₀ g).blobs.get? Ix.HostAdmission.Merkle.padding = none := by
  have hle := groupStore_loaded_top (calls := calls) (bAddr := bAddr) (t := t) hb hg
  constructor
  · cases h : (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? Ix.HostAdmission.Merkle.padding with
    | none => rfl
    | some lc =>
      obtain ⟨hh, hbl⟩ := hC.runStore.loaded.1 _ lc (hle.1 _ lc h)
      exact absurd hbl (hC.noPadding _ hh)
  · cases h : (ordinaryGroupStore' calls bAddr t E₀ g).blobs.get? Ix.HostAdmission.Merkle.padding with
    | none => rfl
    | some b =>
      obtain ⟨hh, hbl⟩ := hC.runStore.loaded.2 _ b (hle.2 _ b h)
      exact absurd hbl (hC.noPadding _ hh)

private theorem blockRoute_ne_true_of_recrs_top {E : Ixon.Env} {rb : _root_.Address}
    {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hrec : recordOf E rb = some crb) (hmuts : crb.info = .muts rs)
    (hrecs : ∀ m ∈ rs.toList, ∃ r, m = .recr r)
    (hroute : Route.blockRoute E rb = some true) : False := by
  unfold Route.blockRoute at hroute
  rw [hrec] at hroute
  simp only [Option.bind_some, Route.recordRoute, hmuts, Route.mutsRoute] at hroute
  have hfilt : rs.toList.filter Core.Specs.Callees.isIndc = [] := by
    rw [List.filter_eq_nil_iff]
    intro m hm
    obtain ⟨r, rfl⟩ := hrecs m hm
    intro h; cases h
  rw [hfilt] at hroute
  cases hroute

private theorem storedOrdinaryFamilyRecs_mono_top {t : RoleTable} {R R' : Ixon.Env}
    {env env' : Env .anon} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    (hle : GroupStoreLe R R') (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    (h : StoredOrdinaryFamilyRecs t R env B cb rb crb) :
    StoredOrdinaryFamilyRecs t R' env' B cb rb crb where
  member ms rs k rc hcb hcrb hk := by
    obtain ⟨cv, mI, rP, rules₀, cv', rules', hk64, hrr, hfind, hnm, hlps, hst, hload,
      hnoment, hpar, hmot, ⟨Bm, im, cbm, msm, indm, D, lvls, him, hmemR, hBmR, hmsm, hmim, hdom, hfn, hind⟩,
      hstrip⟩ := h.member ms rs k rc hcb hcrb hk
    refine ⟨cv, mI, rP, rules₀, cv', rules', hk64,
      ReaderReads.recReads_mono (fun _ _ => recordOf_of_storeLe_top hle) (fun _ _ => hle.2 _ _) hrr,
      ?_, hnm, hlps, hst, hload, hnoment, hpar, hmot,
      ⟨Bm, im, cbm, msm, indm, D, lvls, him,
        recordOf_of_storeLe_top hle hmemR, recordOf_of_storeLe_top hle hBmR, hmsm, hmim, hdom, hfn, hind⟩,
      hstrip⟩
    have hf' := Typing.find_of_mem_nodup hnd' (hext _ (Env.find?_mem hfind))
    rwa [Env.find?_name hfind] at hf'
  lvls ms rs hcb hcrb := by
    obtain ⟨off, helim, hlv⟩ := h.lvls ms rs hcb hcrb
    exact ⟨off, helim.grow (fun _ _ => recordOf_of_storeLe_top hle) (fun _ _ => hle.2 _ _), hlv⟩

private theorem storedOrdinaryFamilies_lift_top {t : RoleTable} {R R' : Ixon.Env}
    {env env' : Env .anon} {famOf : _root_.Address → Option _root_.Address}
    (hle : GroupStoreLe R R') (hclosed' : UsedClosed R')
    (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts) (hnd' : (env'.consts.map (·.name)).Nodup)
    (hsf : StoredOrdinaryFamilies t R env famOf)
    (hsel : ∀ B cb, recordOf R' B = some cb → Route.blockRoute R' B = some true →
      (∀ x, ConstAddrOf B cb x → StoredAt t env' x) → ∃ rb, famOf B = some rb) :
    StoredOrdinaryFamilies t R' env' famOf where
  selected := hsel
  family B rb hfb := by
    obtain ⟨cb, ms, crb, rs, as, hfam⟩ := hsf.family B rb hfb
    exact ⟨cb, ms, crb, rs, as,
      Binding.familyOfBlock_of_closed hclosed'
        (recordOf_of_storeLe_top hle hfam.block.record)
        (recordOf_of_storeLe_top hle hfam.record.record) hfam⟩
  blockStored B rb cb hfb hB' x hx := by
    obtain ⟨cb₀, _, _, _, _, hfam⟩ := hsf.family B rb hfb
    have e : cb₀ = cb := Option.some.inj ((recordOf_of_storeLe_top hle hfam.block.record).symm.trans hB')
    subst e
    obtain ⟨ci, hci, hnm⟩ := hsf.blockStored B rb cb₀ hfb hfam.block.record x hx
    exact ⟨ci, hext ci hci, hnm⟩
  recStored B rb crb hfb hrb' x hx := by
    obtain ⟨_, _, crb₀, _, _, hfam⟩ := hsf.family B rb hfb
    have e : crb₀ = crb :=
      Option.some.inj ((recordOf_of_storeLe_top hle hfam.record.record).symm.trans hrb')
    subst e
    obtain ⟨ci, hci, hnm⟩ := hsf.recStored B rb crb₀ hfb hfam.record.record x hx
    exact ⟨ci, hext ci hci, hnm⟩
  flat B rb hfb := by
    obtain ⟨cb, crb, ms, rs, es, off, hfam, hrf, hbd⟩ := hsf.flat B rb hfb
    exact ⟨cb, crb, ms, rs, es, off,
      Binding.familyOfBlock_of_closed hclosed'
        (recordOf_of_storeLe_top hle hfam.block.record)
        (recordOf_of_storeLe_top hle hfam.record.record) hfam,
      hrf.of_blobs (fun _ _ => hle.2 _ _),
      Binding.FamilyFlat.blockDerivedFlat_grow (fun _ _ => recordOf_of_storeLe_top hle)
        (fun _ _ => hle.2 _ _) hbd⟩
  form B rb hfb :=
    (hsf.form B rb hfb).grow (fun _ _ => recordOf_of_storeLe_top hle) (fun _ _ => hle.2 _ _)
  recs B rb cb crb hfb hB' hrb' := by
    obtain ⟨cb₀, _, crb₀, _, _, hfam⟩ := hsf.family B rb hfb
    have e1 : cb₀ = cb := Option.some.inj ((recordOf_of_storeLe_top hle hfam.block.record).symm.trans hB')
    have e2 : crb₀ = crb :=
      Option.some.inj ((recordOf_of_storeLe_top hle hfam.record.record).symm.trans hrb')
    subst e1; subst e2
    exact storedOrdinaryFamilyRecs_mono_top hle hext hnd'
      (hsf.recs B rb cb₀ crb₀ hfb hfam.block.record hfam.record.record)

private theorem group_constAddr_inj_top {R₁ : Ixon.Env} (hclosed : UsedClosed R₁)
    {A B x : _root_.Address} {cA cB : Ixon.Constant}
    (hcA : recordOf R₁ A = some cA) (hcB : recordOf R₁ B = some cB)
    (hxA : ConstAddrOf A cA x) (hxB : ConstAddrOf B cB x) : A = B := by
  have hcase : ∀ {D y : _root_.Address} {cD : Ixon.Constant},
      recordOf R₁ D = some cD → ConstAddrOf D cD y →
      (y = D ∧ Standalone cD) ∨
        (IsBlock cD ∧ ∃ P, recordOf R₁ y = some P ∧ IsProj P ∧ Ix.Cert.ownerOf y P = D) := by
    intro D y cD hcD hy
    rcases hy with h | ⟨ms, i, m, hms, hm, hym⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨ms, hms⟩, ?_⟩
      rcases hym with rfl | ⟨ind, j, rfl, hj, rfl⟩
      · exact ⟨_, (hclosed.2 D cD ms hcD hms i m hm).1, memberProjection_isProj D i m,
          ownerOf_memberProjection _ D i m⟩
      · exact ⟨_, (hclosed.2 D cD ms hcD hms i (.indc ind) hm).2 ind rfl j hj,
          constructorProjection_isProj D i j, ownerOf_constructorProjection _ D i j⟩
  rcases hcase hcA hxA with ⟨rfl, hsA⟩ | ⟨hbA, P₁, hP₁, hp₁, ho₁⟩
  · rcases hcase hcB hxB with ⟨hAB, -⟩ | ⟨-, P₂, hP₂, hp₂, -⟩
    · exact hAB
    · exact (standalone_not_proj hsA (Option.some.inj (hcA.symm.trans hP₂) ▸ hp₂)).elim
  · rcases hcase hcB hxB with ⟨rfl, hsB⟩ | ⟨-, P₂, hP₂, -, ho₂⟩
    · exact (standalone_not_proj hsB (Option.some.inj (hcB.symm.trans hP₁) ▸ hp₁)).elim
    · have e : P₁ = P₂ := Option.some.inj (hP₁.symm.trans hP₂)
      rw [← ho₁, ← ho₂, e]

/-- Explicit `OrdinaryGroupGraph` + `OrdinaryGroupStepFacts` at group `g` (`6 ≤ g < 80`) with
concrete `fam = ordinaryGroupFam` and `twin = ordinaryGroupTwin`. -/
private theorem ordinaryGroupGraph_explicit_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
    let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
    ∃ rank : _root_.Address → Nat,
      OrdinaryGroupGraph t env E₀ R R' R₁ g rank fam twin ∧
      OrdinaryGroupStepFacts calls bAddr t env E₀ R R₁ g fam twin := by
  classical
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
  let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
  have hF := ordinaryGroupBridgeFacts_uncond hrun hg6 hg hb
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hnoColl : ¬ HashConflict calls := fun ⟨x, y, hx, hy, hne, heq⟩ =>
    hne (hS.hashed_inj hx hy heq)
  have hleR : GroupStoreLe R R' := by
    show GroupStoreLe (Rs g) (Rs (g + 1))
    rw [hrun.rsDef g, hrun.rsDef (g + 1)]
    exact groupStore_mono_top hrun.basisLoaded hg6
  have hleE' : GroupStoreLe R' E₀ := by
    show GroupStoreLe (Rs (g + 1)) E₀
    rw [hrun.rsDef (g + 1)]
    exact groupStore_loaded_top hrun.basisLoaded (by omega)
  have hdecR : ∀ x lc, R.consts.get? x = some lc → ∃ c, Ixon.deConstantExact lc.rawBytes = .ok c := by
    intro x lc hx
    obtain ⟨c, -, hdec⟩ := hS.decoded x lc (hleE'.1 x lc (hleR.1 x lc hx))
    exact ⟨c, hdec⟩
  have hle1 : GroupStoreLe R R₁ := closureStoreOf_le_left_top hdecR hleR
  have hle1E : GroupStoreLe R₁ E₀ :=
    ⟨fun x lc h => hleE'.1 x lc (closureStoreOf_le_right_top.1 x lc h),
     fun x b h => hleE'.2 x b (closureStoreOf_le_right_top.2 x b h)⟩
  have hblobs1E : ∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b := by
    intro x b hbE
    show (Rs (g + 1)).blobs.get? x = some b
    rw [hrun.rsDef (g + 1), groupStore_above_top (by omega)]
    exact hbE
  have hreadsDownE : ∀ x ci₀, (recordOf R₁ x).isSome = true → Reads t E₀ x ci₀ → Reads t R₁ x ci₀ :=
    fun x ci₀ hx hr =>
      Binding.reads_of_closed_sub ht htwf (fun _ _ => recordOf_of_storeLe_top hle1E)
        hF.usedClosed₁ hblobs1E hx hr
  have hreadsDownR' : ∀ x ci₀, (recordOf R x).isSome = true → Reads t R₁ x ci₀ → Reads t R x ci₀ := by
    obtain ⟨recs, hcl⟩ := hrun.closures g hg6 hg
    obtain ⟨_, _, _, hG_u, _⟩ := ordinaryGroupGraph_uncond hrun hg6 hg hcl hb
    exact hG_u.readsDownR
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
    have hcrbE : recordOf E₀ rb = some crb := recordOf_of_storeLe_top hle1E hcrb1
    rw [← hrecEq] at hcrbE hcrb1 hnewRb' ⊢
    obtain ⟨rs, hR, hGt1⟩ :=
      ordinaryFamRecRecord_of_checkedRecord hS hH hcrbE hchk hnoColl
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
    have hE := recordOf_of_storeLe_top hle1E hc
    unfold recordOf at hE
    cases hg : E₀.consts.get? a with
    | none => rw [hg] at hE; cases hE
    | some lc =>
      rw [Std.HashMap.get?_eq_getElem?] at hg
      exact List.mem_map.mpr ⟨(a, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩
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
  refine ⟨rank, ?_, ?_⟩
  · refine
      { usedClosed := hF.usedClosed
        usedClosed₁ := hF.usedClosed₁
        readsDownE := hreadsDownE
        readsDownR := hreadsDownR'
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
            Option.some.inj ((recordOf_of_storeLe_top hle1E hcb).symm.trans hcbE)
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
          | none => exact Or.inr hfb
          | some rb =>
            have hU := (htwin_spec rb' B htw).2.1
            have hne : rb' ≠ rb := fun hEq => hU B (hEq ▸ hfb)
            have hEdge : OrdinaryGroupRankEdge t env E₀ R R₁ fam twin B rb' :=
              Or.inr (Or.inr ⟨htw, rb, hfb⟩)
            exact Or.inl ⟨rb, hfb, hne, hrank B rb' hEdge⟩
        twinNew := fun rb' B htw =>
          ⟨(htwin_spec rb' B htw).1, (htwin_spec rb' B htw).2.1, htwinFamNone rb' B htw⟩
        twinRecord := fun rb' B htw => (htwin_spec rb' B htw).2.2.1
        keptInClosure := hF.keptInClosure
        roleUnitOldStored := hF.roleUnitOldStored
        opsOwn := hF.opsOwn
        levelsParams := hF.levelsParams
        famModeled := hF.famModeled }
  · exact
      { famGate := fun B rb hfb => hrun.gates g hg6 hg B rb (hfam_spec B rb hfb).2
        famCall := fun B rb hfb => (ordinaryFamOf_spec (hfam_spec B rb hfb).2).2.2
        twinCall := fun rb' B htw => (htwin_spec rb' B htw).2.2.2 }

private theorem is_muts_block_of_muts_top {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {x_a r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (ha : Core.BaseSeams.addr h x_a a)
    (hc : recordOf E₀ a = some c) (hms : c.info = .muts ms)
    (ev : ObsFn Obs.W "KernelCheck::is_muts_block" [x_a] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    Heap.Extends h h' ∧ r = .field 1 := by
  match Obs.«KernelCheck::is_muts_block».obs ev with
  | .Muts (ev14 := ev14) (he90 := hr) (he91 := hh) .. =>
    exact ⟨hh ▸ ev14.heap_extends, hr⟩
  | .other (ev14 := ev14) (hne93 := hne) (hc99 := hcs) .. =>
    exfalso
    obtain ⟨-, _, c', -, hh, haddr, -, hexact, hrep, -⟩ := Claim.load_verified_constant_de ha ev14
    have hcc : c' = c :=
      hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Claim.hashed_mono (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hh) haddr hexact
    subst c'
    obtain ⟨infoVal, _, _, _, _, hmk, hinfo, -, -, -, -⟩ := hrep
    rw [hms] at hinfo
    obtain ⟨mv, hmv, -⟩ := hinfo
    injection hmk with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hmv
    exact hne [mv] rfl hmv

private theorem recBlock_checkFamilyObs_lim_top {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hrecA : recordOf E₀ A = some c) (hmuts : c.info = .muts ms)
    (hpos : 0 < ms.size) (hallRec : ∀ m ∈ ms.toList, ∃ r, m = Ixon.MutConst.recr r)
    (hchk : Claim.MemberCheckedLimAt calls b t A ms 0 lim) :
    ∃ B, OrdinaryIndBlock E₀ B ∧ CheckFamilyCallAt calls b t E₀ lim B A := by
  obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 := ⟨ms[0], Array.getElem?_eq_getElem hpos⟩
  obtain ⟨rc0, rfl⟩ := hallRec m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_pa, hblk_pa, ev_pa, hcl_pa, hsub_pa,
    hrc_pre, hrc_m, ev_ld, _, hsub_ld, hld, ev_chk, _, hsub_chk⟩ := hchk
  obtain ⟨b_a, hb_a, rfl⟩ := hblk_pa
  obtain ⟨-, -, -, mc', a', hget', ha', hproj, -⟩ :=
    Ingress.projection_addr_hashed_spec hmem_pa hb_a ev_pa
  rw [Nat.cast_zero, ZMod.val_zero] at hget' hproj
  have hget_list : ms.toList[0]? = some (.recr rc0) := by simpa using hm0
  rw [hget_list] at hget'
  cases hget'
  have ha'_eq : Core.ixAddr a' = memberAddr (Core.ixAddr b_a) 0 (.recr rc0) :=
    hproj.trans (LoadedReads.memberAddr_eq_projAddr _ 0 (.recr rc0)).symm
  have hbound_ld : Bounded cs_load := RomBound.bounded_mono hbound hsub_ld
  obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
    Ingress.get_ci_loadedRecords_spec hbound_ld ha' ev_ld
  rw [ha'_eq] at hblake
  have hrecP : Ix.Cert.recordAt E₀ (memberAddr (Core.ixAddr b_a) 0 (.recr rc0)) =
      some (memberProjection (Core.ixAddr b_a) 0 (.recr rc0)) :=
    (LoadedReads.memberCheckedLimAt_record hbound hS hH
      ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
        cs_pa, cs_load, cs_chk, hmem_pa, ⟨b_a, hb_a, rfl⟩, ev_pa, hcl_pa, hsub_pa,
        hrc_pre, hrc_m, ev_ld, ‹_›, hsub_ld, hld, ev_chk, ‹_›, hsub_chk⟩ hm0).2
  have hrecA' : Ix.Cert.recordAt E₀ (Core.ixAddr b_a) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecA
  obtain ⟨-, -, v', hld', hraw⟩ :=
    LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecP
  have hvv : v' = v := Except.ok.inj (hld'.symm.trans hld)
  subst hvv
  have hinfo : (memberProjection (Core.ixAddr b_a) 0 (.recr rc0)).info =
      .rPrj ⟨(0 : Nat).toUInt64, Core.ixAddr b_a⟩ := rfl
  unfold Ingress.RawCIRep at hraw
  rw [hinfo] at hraw
  obtain ⟨-, lcB, cb', ms', rc', blobs, hgetB, -, -, hexB, -, hcb', hms', -, raw⟩ := hraw
  obtain ⟨hhB, haB⟩ := hload_ld.1 _ lcB hgetB
  have hcb_eq : cb' = c := hS.record_eq hrecA' (Core.hashed_mono hsub_ld hhB) haB hexB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
  subst ms'
  obtain ⟨-, -, -, -, -, -, tyPtr, rulesPtr, blkPtr, b0, hb0_eq, hbp_m, hv_eq, -⟩ := raw
  subst hv_eq
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
  | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
  | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
  | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
  | .Induct_other_other (hv1240 := hv) ..
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. =>
    injection hv with _ htag _; exact absurd htag (by decide)
  | .Rec_n0 (m2789 := m2789) (m2857 := m2857) (hv2727 := hv)
      (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3) (ev2882 := e4)
      (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb) (ev2986 := ev_bm)
      (ev3068 := ev_crm) (hc3093 := hc) .. =>
    exfalso
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : blkPtr = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have e2857 : Heap.Extends m2789 m2857 := by rw [hm]; exact Heap.Extends.snoc _ _
    have ext_to_crm : Heap.Extends m_chk _ :=
      e1.heap_extends.trans (e2.heap_extends.trans (e2857.trans
        (e3.heap_extends.trans (e4.heap_extends.trans (e5.heap_extends.trans
          (ev_cbk.heap_extends.trans (ev_rfb.heap_extends.trans ev_bm.heap_extends)))))))
    match Obs.«KernelCheck::check_recursor_member».obs ev_crm with
    | .run (cs140 := cs_p) (hv15 := hv_crm) (ev85 := ev_r2p) (ev142 := ev_ci_p) (ld136 := ld_p)
        (ev233 := ev_bm_p) (ev278 := ev_m1) (ev292 := ev_m2) (op272 := op_mul1)
        (ev314 := ev_aeq) (op308 := op_sub) (op264 := op_mul2) (heq357 := h0)
        (hc898 := hc_crm) .. =>
      injection hv_crm with _ _ hargs'
      simp only [List.cons.injEq, and_true] at hargs'
      have hx_rb' : blkPtr = _ := hargs'.2.2.2.2.2.2.2.2.2.1
      have hsub_ci_p : ∀ cl ∈ cs_p, cl ∈ calls := fun cl hcl =>
        hsub_chk cl (by rw [hc]; simp [hc_crm, hcl])
      obtain ⟨b_p, _, _, ip_p, cp, msp, indp, hbp_rep, -, -, -, -, -, hbl_p, hmj⟩ :=
        Claim.get_ci_induct_head ev_ci_p ld_p
      obtain ⟨hcp, hmsp⟩ := (hbl_p.mono hsub_ci_p).stored hH
      have ext_m1 := ext_to_crm.trans (ev_r2p.heap_extends.trans
        (ev_ci_p.heap_extends.trans ev_bm_p.heap_extends))
      have ha_m1 : Aiur.Library.Bytes.RepAddressRef Core.addrTy _ b0 _ :=
        hx_rb' ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m1 hbp_m
      obtain ⟨ext_m1', hm1_eq⟩ :=
        is_muts_block_of_muts_top hS ⟨b0, ha_m1, hb0_eq⟩ hrecA hmuts ev_m1
          (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hc_crm, hcl]))
      have hp_m2 := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy
        (ev_bm_p.heap_extends.trans ext_m1') hbp_rep
      obtain ⟨ext_m2', hm2_eq⟩ :=
        is_muts_block_of_muts_top hS ⟨b_p, hp_m2, rfl⟩ hcp hmsp ev_m2
          (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hc_crm, hcl]))
      obtain ⟨haeq, -⟩ := IxVM.Refinement.Lib.address_eq_spec ev_aeq
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy (ext_m1'.trans ext_m2') ha_m1)
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m2' hp_m2)
      have hb0_bp : b0 = b_p := by
        by_cases he : b0 = b_p
        · exact he
        · rw [ite_eq_right he] at haeq
          rw [hm1_eq, hm2_eq] at op_mul1
          simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op_mul1
          subst op_mul1
          rw [haeq] at op_sub
          simp only [Aiur.evalBinOp, sub_zero, Except.ok.injEq] at op_sub
          subst op_sub
          simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op_mul2
          exact absurd (Aiur.Value.field.inj (op_mul2.trans h0)) (by decide)
      subst hb0_bp
      rw [hb0_eq] at hcp
      have hcp_eq : cp = c := Option.some.inj (hcp.symm.trans hrecA)
      subst cp
      have hmsp_eq : msp = ms := Ixon.ConstantInfo.muts.inj (hmsp.symm.trans hmuts)
      subst msp
      have hmem_ind : .indc indp ∈ ms.toList := List.mem_of_getElem? hmj
      obtain ⟨r', hr'⟩ := hallRec (.indc indp) hmem_ind
      cases hr'
  | .Rec_other (m2789 := m2789) (m2857 := m2857) (cs2962 := cs_rfb) (cs3155 := cs_fam)
      (hv2727 := hv) (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3)
      (ev2882 := e4) (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb)
      (ev2986 := ev_bm) (ev3157 := ev_cf) (hc3182 := hc) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : blkPtr = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have e2857 : Heap.Extends m2789 m2857 := by rw [hm]; exact Heap.Extends.snoc _ _
    have ext_to_cf : Heap.Extends m_chk _ :=
      e1.heap_extends.trans (e2.heap_extends.trans (e2857.trans
        (e3.heap_extends.trans (e4.heap_extends.trans (e5.heap_extends.trans
          (ev_cbk.heap_extends.trans (ev_rfb.heap_extends.trans ev_bm.heap_extends)))))))
    have hsubF : ∀ cl ∈ cs_rfb, cl ∈ calls := fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])
    have hsubCF : ∀ cl ∈ cs_fam, cl ∈ calls := fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])
    match Obs.«KernelModeled::rec_family_block».obs ev_rfb with
    | .run (cs266 := headCalls) (ev268 := headLoad) (ld262 := headInfo) (he331 := hfb)
        (he332 := hheap) (hc333 := famEq) .. =>
      subst hfb hheap
      have hsubH : ∀ cl ∈ headCalls, cl ∈ calls := fun cl hcl => hsubF cl (by rw [famEq]; simp [hcl])
      obtain ⟨bB, -, -, -, cbB, msB, -, hbrep, -, -, -, -, -, hblB, -⟩ :=
        Claim.get_ci_induct_head headLoad headInfo
      have hbrep_cf := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ev_bm.heap_extends hbrep
      have horig := originalRows hbound hsubCF hbrep_cf ev_cf
      obtain ⟨bytesB, cB, msB', -, -, -, -, -, -, -, -, -, hhashB, hblB', hdeB, hmutsB', hposB',
        -, hallInd', -⟩ := horig
      have hrecB : recordOf E₀ (ixAddr bB) = some cB := by
        obtain ⟨hrecB', _⟩ := (hblB.mono hsubH).stored hH
        have hcc : cB = cbB := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecB')
          hhashB (by simpa using hblB') hdeB
        rw [hcc]; exact hrecB'
      refine ⟨ixAddr bB, ⟨cB, msB', hrecB, hmutsB', hposB', hallInd'⟩,
        rc, _, _, _, _, _, cs_fam, bB, b0, c, hrc_m.mono ext_to_cf, hbrep_cf, rfl,
        hx_rb ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_to_cf hbp_m,
        hb0_eq, hsub_chk _ (by rw [hc]; simp), ev_cf, hsubCF, hrecA⟩

private theorem recArmLimAt_of_checked_top {calls : List (Call F)} {bAddr A : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {rc : Ixon.Recursor}
    (hS : LoadedReads.RunStore calls E₀)
    (hc : recordOf E₀ A = some c) (hinfo : c.info = .recr rc)
    (hdirect : Claim.CheckedLimAt calls bAddr t A lim) :
    Claim.RecArmLimAt calls bAddr t A lim := by
  obtain ⟨h_pre, m_chk, h'_chk, rcv, ap, ptr, v, r_chk, cs_load, cs_chk,
    hrc_pre, hrc_m, ha_pre, ha_m, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hdirect
  obtain ⟨ab, hab, hA⟩ := ha_pre
  obtain ⟨raw, c', hh, hba, hx, hrec⟩ := Claim.get_ci_recr_value hab ev_ld
  have hrec₀ : Ix.Cert.recordAt E₀ (Core.ixAddr ab) = some c := by
    rw [hA]; exact (hS.recordOf_eq_recordAt A).symm.trans hc
  have hcc : c' = c := hS.record_eq hrec₀ (Core.hashed_mono hsub_ld hh) hba hx
  subst c'
  obtain ⟨levels, type, parameters, indices, motives, minors, rules, k, unsafeFlag, block,
    position, hv⟩ := hrec rc hinfo
  have hvv := Except.ok.inj (hld.symm.trans hv)
  subst hvv
  exact ⟨h_pre, m_chk, h'_chk, rcv, ap, ptr, r_chk, levels, type, parameters, indices, motives,
    minors, rules, k, unsafeFlag, block, position, cs_load, cs_chk, hrc_pre, hrc_m,
    ⟨ab, hab, hA⟩, ha_m, ev_ld, hsub_ld, hv, ev_chk, hsub_chk,
    Claim.familyCheckRefused_of_recr hS hc hinfo ⟨ab, hab, hA⟩ ev_ld hsub_ld hv hsub_chk⟩

private theorem checkFamilyCallAt_of_ordinaryFamCallAt_top {calls : List (Call F)}
    {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} {B rb : _root_.Address}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (h : OrdinaryFamCallAt calls bAddr t g B rb) :
    CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb := by
  obtain ⟨rc, block, h0, locator, mid, after, owner, recAddr, hrc, _, ⟨_, ev_loc⟩,
    hown, hB, href, hrb, _, ⟨recBytes, c, hHash, hBlake, hSz, hDe⟩,
    out, cs_fam, hcfMem, ev_fam, hsub_fam⟩ := h
  have hrecRb : recordOf E₀ rb = some c := by
    obtain ⟨lc, hget, hraw, -⟩ :=
      hH recBytes c hHash hSz (Ingress.deConstant_of_deConstantExact hDe) hDe
    rw [hBlake] at hget
    unfold recordOf; rw [hget]; simp [hraw, hDe, Except.toOption]
  exact ⟨rc, block, locator, out, mid, after, cs_fam, owner, recAddr, c,
    hrc.mono ev_loc.heap_extends,
    Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hown, hB,
    href, hrb, hcfMem, ev_fam, hsub_fam, hrecRb⟩

private theorem validate_role_inert_record_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {ro : Ix.Kernel.Role}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro) (hk : RoleVal.roleSpecKindNat ro = 4) :
    ∃ (a : _root_.Address) (rawBytes : ByteArray) (c : Ixon.Constant) (ax : Ixon.Axiom),
      t.addressOf? ro = some a ∧ rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧
      _root_.Address.blake3Pure rawBytes = a ∧ Ixon.deConstant rawBytes = .ok c ∧
      Ixon.deConstantExact rawBytes = .ok c ∧ c.info = .axio ax ∧ ax.isUnsafe = false := by
  obtain ⟨h, h', x_rc, x_tbl, res, cs, -, htbl, ev, hsub⟩ := hv
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  | n4 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs332
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev334 hc367 =>
    obtain ⟨-, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    obtain ⟨ab, hab, rfl⟩ := ha_m2
    match Obs.«KernelRoles::validate_inert_axiom».obs ev334 with
    | .run (hv15 := hci) (heq58 := hu) .. =>
      rw [hci] at ld41
      obtain ⟨rawBytes, c, ax, hsz, hh, hblk, hde, hdeE, hinfo, hu'⟩ :=
        Claim.get_ci_axiom_record hab ev47 ld41
      have hsafe : ax.isUnsafe = false := by
        cases hb : ax.isUnsafe with
        | false => rfl
        | true =>
          rw [hb, hu] at hu'
          have e : (Aiur.Value.field (0 : F) : SV) = .field 1 := hu'
          exact absurd (Aiur.Value.field.inj e) zero_ne_one
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsub cl (by rw [hc367]; simp [hm])
      exact ⟨_, rawBytes, c, ax, had, hsz, Core.hashed_mono hsub45 hh, hblk, hde, hdeE, hinfo, hsafe⟩

private theorem member_zero_kinds_top {calls : List (Call F)} {bAddr B : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hc : recordOf E₀ B = some c) (_hms : c.info = .muts ms)
    (hmem0 : ∀ m, ms[0]? = some m → recordOf E₀ (memberAddr B 0 m) = some (memberProjection B 0 m))
    (hm : Claim.MemberCheckedLimAt calls bAddr t B ms 0 lim) :
    ∃ (x r : SourceValue F) (h₁ h₂ : Heap F) (cs₁ : List (Call F)),
      Core.BaseSeams.addr h₁ x B ∧
      ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x] h₁ r h₂ cs₁ ∧
      (∀ cl ∈ cs₁, cl ∈ calls) := by
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, rfl⟩, ev_pa, -, hsub_pa,
    -, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hm
  obtain ⟨-, -, -, mc, ba, hm0, rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  have hhp' := Core.hashed_mono hsub_pa hh_proj
  have hB : (Core.ixAddr bb).hash.size = 32 := bb.size_toArray
  have hrecA : Ix.Cert.recordAt E₀ (Core.ixAddr ba) = some (memberProjection (Core.ixAddr bb) 0 mc) := by
    rw [hba_eq]
    have hm0' : ms[0]? = some mc := by simpa [Array.getElem?_toList] using hm0
    exact (hS.recordOf_eq_recordAt _).symm.trans (hmem0 mc hm0')
  cases mc with
  | defn d =>
    have hid : ∀ (raw : ByteArray) (c' : Ixon.Constant), Hashed calls raw →
        _root_.Address.blake3Pure raw = Core.projAddr (.dPrj ⟨0, Core.ixAddr bb⟩) →
        Ixon.deConstantExact raw = .ok c' →
        c' = ⟨.dPrj ⟨0, Core.ixAddr bb⟩, #[], #[], #[], #[]⟩ := by
      intro raw c' hh hb hd
      have hraw : raw = Ixon.serConstant ⟨.dPrj ⟨0, Core.ixAddr bb⟩, #[], #[], #[], #[]⟩ :=
        hS.hashed_inj hh hhp' (hb.trans rfl)
      subst hraw
      have hrt := Ixon.Verify.deConstantExact_serConstant _
        (Ingress.emptyTablesConstant_wireWF.mpr (show (Ixon.ConstantInfo.dPrj ⟨0, Core.ixAddr bb⟩).wireWF from hB))
      exact Except.ok.inj (hd.symm.trans hrt)
    match Obs.«Ingress::get_ci».obs ev_ld with
    | .Defn_n0 (ev14 := ev14) (hc302 := hcc) ..
    | .Defn_other (ev14 := ev14) (hc423 := hcc) ..
    | .Axio (ev14 := ev14) (hc515 := hcc) ..
    | .Quot (ev14 := ev14) (hc606 := hcc) ..
    | .IPrj (ev14 := ev14) (hc750 := hcc) ..
    | .CPrj (ev14 := ev14) (hc851 := hcc) ..
    | .RPrj (ev14 := ev14) (hc926 := hcc) ..
    | .Recr (ev14 := ev14) (hc1071 := hcc) .. =>
      obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ :=
        Claim.load_verified_constant_de ⟨ba, rba, hba_eq⟩ ev14
      have hcx := hid raw c_x
        (Core.hashed_mono (fun cl hcl => hsub_ld cl (by rw [hcc]; simp [hcl])) hh_x) hbl_x hex_x
      subst hcx
      obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
      injection hv_c with _ _ hargs; simp only [List.cons.injEq] at hargs
      rw [← hargs.1] at hinfo_r
      change Claim.RepConstantInfo _ (.dPrj ⟨0, Core.ixAddr bb⟩) _ at hinfo_r
      obtain ⟨_, hv_bad, _⟩ := hinfo_r; simp at hv_bad
    | .DPrj (m2 := m2) (x_block_addr := x_block_addr) (cs648 := cs648)
        (ev14 := ev14) (ev650 := ev650) (hc675 := hcc) .. =>
      obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ :=
        Claim.load_verified_constant_de ⟨ba, rba, hba_eq⟩ ev14
      have hcx := hid raw c_x
        (Core.hashed_mono (fun cl hcl => hsub_ld cl (by rw [hcc]; simp [hcl])) hh_x) hbl_x hex_x
      subst hcx
      obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
      injection hv_c with _ _ hargs; simp only [List.cons.injEq] at hargs
      rw [← hargs.1] at hinfo_r
      change Claim.RepConstantInfo _ (.dPrj ⟨0, Core.ixAddr bb⟩) _ at hinfo_r
      obtain ⟨pv, hpv, blkPtr, hdp, hblk_addr⟩ := hinfo_r
      injection hpv with _ _ hpv_args; simp only [List.cons.injEq, and_true] at hpv_args
      rw [← hpv_args] at hdp
      injection hdp with _ _ hdp_args; simp only [List.cons.injEq, and_true] at hdp_args
      rw [← hdp_args.2] at hblk_addr
      match Obs.«Ingress::get_ci_dprj».obs ev650 with
      | .run (v1 := v1) (m2 := m2') (cs12 := cs12') (ev14 := ev_mk) (hc348 := hc348) .. =>
        refine ⟨x_block_addr, v1, m2, m2', cs12', hblk_addr, ev_mk, fun cl hcl => ?_⟩
        have h1 : cl ∈ cs648 := by rw [hc348]; simp [hcl]
        exact hsub_ld cl (by rw [hcc]; simp [h1])
  | indc ind =>
    obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
      Ingress.get_ci_loadedRecords_spec (RomBound.bounded_mono hbd hsub_ld) rba ev_ld
    obtain ⟨-, -, v', hld', hraw⟩ := LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecA
    have hvEq : v' = v := Except.ok.inj (hld'.symm.trans hld)
    subst hvEq
    have hinfo : (memberProjection (Core.ixAddr bb) 0 (.indc ind)).info =
        .iPrj ⟨(0 : Nat).toUInt64, Core.ixAddr bb⟩ := rfl
    unfold Ingress.RawCIRep at hraw; rw [hinfo] at hraw
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, _, _, _, _, _, _, blkPtr, b0, hb0_eq, hbp_m, hv_eq, -⟩ := hraw
    subst hv_eq
    match Obs.«KernelCheck::check_const».obs ev_chk with
    | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
    | .Axiom_other_other (hv37 := hv) ..
    | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
    | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
    | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
    | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) ..
    | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
    | .Induct_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
        (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
        (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2) (hm1362 := hm1354) (hm1384 := hm1376)
        (ev1343 := ev3) (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
        (ev1482 := ev_mk) (hc1634 := hc') ..
    | .Induct_other_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
        (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
        (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2) (hm1362 := hm1354) (hm1384 := hm1376)
        (ev1343 := ev3) (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
        (ev1482 := ev_mk) (hc1974 := hc') ..
    | .Induct_other_other (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
        (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
        (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2) (hm1362 := hm1354) (hm1384 := hm1376)
        (ev1343 := ev3) (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
        (ev1482 := ev_mk) (hc1983 := hc') .. =>
      injection hv_ind with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      have hblkEq : blkPtr = _ := hargs.2.2.2.2.2.2.1
      have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
      have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
      have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
      have hext : Heap.Extends m_chk m1440 :=
        ev1.heap_extends.trans (ev2.heap_extends.trans
          (e_1376.trans (e_1354.trans (ev3.heap_extends.trans
            (e_1427.trans (ev4.heap_extends.trans ev5.heap_extends))))))
      exact ⟨_, r_mk, m1440, m_mk, cs_mk,
        ⟨b0, hblkEq ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hext hbp_m, hb0_eq⟩,
        ev_mk, fun cl hcl => hsub_chk cl (by rw [hc']; simp [hcl])⟩
  | recr rc0 =>
    obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
      Ingress.get_ci_loadedRecords_spec (RomBound.bounded_mono hbd hsub_ld) rba ev_ld
    obtain ⟨-, -, v', hld', hraw⟩ := LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecA
    have hvEq : v' = v := Except.ok.inj (hld'.symm.trans hld)
    subst hvEq
    have hinfo : (memberProjection (Core.ixAddr bb) 0 (.recr rc0)).info =
        .rPrj ⟨(0 : Nat).toUInt64, Core.ixAddr bb⟩ := rfl
    unfold Ingress.RawCIRep at hraw; rw [hinfo] at hraw
    obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, _, _, _, _, _, _, _, _, blkPtr, b0, hb0_eq, hbp_m, hv_eq, -⟩ := hraw
    subst hv_eq
    match Obs.«KernelCheck::check_const».obs ev_chk with
    | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
    | .Axiom_other_other (hv37 := hv) ..
    | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
    | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
    | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
    | .Induct_other_other (hv1240 := hv) ..
    | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
    | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
    | .Rec_n0 (m2789 := m2637) (m2857 := m2705) (m2900 := m2718)
        (v2929 := r_mk) (m2930 := m_mk) (cs2940 := cs_mk)
        (ev14 := ev1) (hv2727 := hv_rec) (ev2801 := ev2)
        (hm2865 := hm2705) (ev2838 := ev3) (ev2882 := ev4) (ev2912 := ev_rules)
        (ev2942 := ev_mk) (hc3093 := hc') ..
    | .Rec_other (m2789 := m2637) (m2857 := m2705) (m2900 := m2718)
        (v2929 := r_mk) (m2930 := m_mk) (cs2940 := cs_mk)
        (ev14 := ev1) (hv2727 := hv_rec) (ev2801 := ev2)
        (hm2865 := hm2705) (ev2838 := ev3) (ev2882 := ev4) (ev2912 := ev_rules)
        (ev2942 := ev_mk) (hc3182 := hc') .. =>
      injection hv_rec with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      have hblkEq : blkPtr = _ := hargs.2.2.2.2.2.2.2.2.2.1
      have e_2705 : Heap.Extends m2637 m2705 := by rw [hm2705]; exact Heap.Extends.snoc _ _
      have hext : Heap.Extends m_chk m2718 :=
        ev1.heap_extends.trans (ev2.heap_extends.trans
          (e_2705.trans (ev3.heap_extends.trans (ev4.heap_extends.trans ev_rules.heap_extends))))
      exact ⟨_, r_mk, m2718, m_mk, cs_mk,
        ⟨b0, hblkEq ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hext hbp_m, hb0_eq⟩,
        ev_mk, fun cl hcl => hsub_chk cl (by rw [hc']; simp [hcl])⟩

private theorem specKind_four_of_inert_top (ro : Ix.Kernel.Role) (hin : ro.inert = true) :
    RoleVal.roleSpecKindNat ro = 4 := by
  cases ro <;> first | exact absurd hin (by decide) | decide

private theorem topRec_of_groupNew_plain_top {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hg6 : 6 ≤ g) (hg : g < 80)
    (_hcl : OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (_hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    {A : _root_.Address} {c : Ixon.Constant}
    (hnewA : GroupNew (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1))) A)
    (hU : Unclaimed (ordinaryGroupFam calls bAddr t env E₀ (Rs g)
      (closureStoreOf t g (Rs g) (Rs (g + 1))) g) A)
    (hR₁A : recordOf (closureStoreOf t g (Rs g) (Rs (g + 1))) A = some c)
    (hkind : UnitKind c)
    (htw : ordinaryGroupTwin calls bAddr t E₀ (Rs g)
      (closureStoreOf t g (Rs g) (Rs (g + 1))) g
      (ordinaryGroupFam calls bAddr t env E₀ (Rs g)
        (closureStoreOf t g (Rs g) (Rs (g + 1))) g) A = none) :
    ∃ (rs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))))
      (rA : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed rs ∧ rA ∈ rs ∧ rA.addr = A ∧ rA.c = c ∧
      rA.depth = Claim.topRank rs A ∧
      (∀ i ∈ usedRefIdxs c, ∀ x, c.refs.toList[i]? = some x → inertKey (keyOf t x) = false) := by
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
  let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have hnoColl : ¬ HashConflict calls := fun ⟨x, y, hx, hy, hne, heq⟩ =>
    hne (hS.hashed_inj hx hy heq)
  have hleE' : GroupStoreLe R' E₀ := by
    show GroupStoreLe (Rs (g + 1)) E₀
    rw [hrun.rsDef (g + 1)]
    exact groupStore_loaded_top hrun.basisLoaded (by omega)
  have hle1E : GroupStoreLe R₁ E₀ :=
    ⟨fun x lc h => hleE'.1 x lc (closureStoreOf_le_right_top.1 x lc h),
     fun x b h => hleE'.2 x b (closureStoreOf_le_right_top.2 x b h)⟩
  have hcE : recordOf E₀ A = some c := recordOf_of_storeLe_top hle1E hR₁A
  have hnp : ¬ IsProj c := by
    rcases hkind with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ms, h⟩
    · exact standalone_not_proj (Or.inl ⟨d, h⟩)
    · exact standalone_not_proj (Or.inr (Or.inl ⟨rc, h⟩))
    · exact fun hp => proj_not_block hp ⟨ms, h⟩
  obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  have hax : OrdinaryAxiomRolesDeclared t E₀ :=
    ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  -- Unpack `GroupNew R R₁ A` into `OrdinaryGroupAdds ... g A` and `¬ GroupRoleUnitAt t g A`
  have hR1_consts : ∃ lc, R₁.consts.get? A = some lc := by
    unfold recordOf at hR₁A
    cases hg : R₁.consts.get? A with
    | none => rw [hg] at hR₁A; cases hR₁A
    | some lc => exact ⟨lc, rfl⟩
  obtain ⟨lcA, hlcA1⟩ := hR1_consts
  obtain ⟨hnru, hlcA'⟩ := ordinaryRecordsAt_consts_top.mp hlcA1
  have hnew' : GroupNew R R' A :=
    ⟨by unfold recordOf; rw [hlcA']; unfold recordOf at hR₁A; rw [hlcA1] at hR₁A; rw [hR₁A]; rfl,
     hnewA.2⟩
  have hadd : OrdinaryGroupAdds calls bAddr t E₀ g A := by
    have hRdef : R = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
    have hR'def : R' = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
    obtain ⟨_, _, hadd, _⟩ := ordinaryGroupStore'_new_iff hrun.basisLoaded hg6 (hRdef ▸ hR'def ▸ hnew')
    exact hadd
  have hnotRole : ¬ GroupRoleUnitAt t g A := fun hru => hnru ⟨hru, hnew'⟩
  have hfinishRec : ∀ (rs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))),
      Claim.TopRecsClosed rs → ∀ r₀ ∈ rs, r₀.addr = A →
      ∃ (rs' : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))))
        (rA : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
        Claim.TopRecsClosed rs' ∧ rA ∈ rs' ∧ rA.addr = A ∧ rA.c = c ∧
        rA.depth = Claim.topRank rs' A ∧
        (∀ i ∈ usedRefIdxs c, ∀ x, c.refs.toList[i]? = some x → inertKey (keyOf t x) = false) := by
    intro rs hclRs r₀ hr₀ haddr₀
    obtain ⟨rA, hrA, haddr, hmin⟩ : ∃ r ∈ rs, r.addr = A ∧ r.depth = Claim.topRank rs A :=
      Nat.sInf_mem (s := {d | ∃ r ∈ rs, r.addr = A ∧ r.depth = d}) ⟨r₀.depth, r₀, hr₀, haddr₀, rfl⟩
    have hrecRA : recordOf E₀ A = some rA.c := haddr ▸ topRec_recordOf_og hH rA
    have ec : rA.c = c := Option.some.inj (hrecRA.symm.trans hcE)
    refine ⟨rs, rA, hclRs, hrA, haddr, ec, hmin, fun i hi x hx => ?_⟩
    have hi' : i ∈ Core.BaseSeams.usedRefIdxs rA.c := by rw [ec, Assembly.usedRefIdxs_eq]; exact hi
    have hx' : rA.c.refs[i]? = some x := by rw [ec, ← Array.getElem?_toList]; exact hx
    obtain ⟨hallow, hrest⟩ := (hclRs rA hrA).2 i hi' x hx'
    have hni : ¬ InertAt t x := by
      rintro ⟨ro, hin, hof⟩
      have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
      obtain ⟨n, hn, hle⟩ := Claim.refAllowed_inert hallow hin hof
      have e : n = RoleVal.groupValLimit g := (Option.some.inj hn).symm
      rw [e] at hle
      rcases hrest with ⟨-, y', hy', hya', -⟩ | ⟨r, had, ⟨-, hlt⟩ | ⟨hnone, -⟩⟩
      · have hv := hrun.validated _ (RoleVal.groupOf_lt_80 ro) ro (RoleVal.mem_groupRoles_groupOf ro)
        obtain ⟨a, raw, cx, ax, had, hsz, hh, hbl, hde, hdeE, hinfo, hsafe⟩ :=
          validate_role_inert_record_top hv (specKind_four_of_inert_top ro hin)
        have ea : a = x := Option.some.inj (had.symm.trans hof)
        have hcx : recordOf E₀ x = some cx := by
          rw [← ea, ← hbl]
          exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
        have hl : InLogic cx := by simp only [InLogic, hinfo, hsafe]
        have hyc : y'.c = cx := by
          have h1 := topRec_recordOf_og hH y'
          rw [hya', hcx] at h1
          exact (Option.some.inj h1).symm
        have hchk : Claim.CheckedLimAt calls bAddr t x (some (RoleVal.groupValLimit g)) := by
          rcases y'.hchecked with ⟨ms, hms, -⟩ | hck
          · rw [hyc, hinfo] at hms; cases hms
          · rw [hya'] at hck; exact hck
        obtain ⟨ro', hb', hcase⟩ :=
          Claim.checkedLimAt_standing_role hS hcx hl (Or.inl ⟨ax, hinfo⟩) hchk
        rcases hcase with ⟨-, hforce, -⟩ | ⟨⟨q, hq⟩, -⟩
        · have e' : ro' = ro :=
            Ix.Kernel.Key.role.inj ((Core.keyOf_of_addressOf htwf hb').symm.trans (Core.keyOf_of_addressOf htwf hof))
          have hlt := hforce _ rfl
          rw [e'] at hlt
          exact absurd hlt (Nat.not_lt.mpr hle)
        · rw [hinfo] at hq; cases hq
      · have e' : r = ro :=
          Ix.Kernel.Key.role.inj ((Core.keyOf_of_addressOf htwf had).symm.trans (Core.keyOf_of_addressOf htwf hof))
        have hlt' := hlt _ rfl
        rw [e'] at hlt'
        exact absurd hlt' (Nat.not_lt.mpr hle)
      · cases hnone
    exact Claim.inertKey_keyOf_false ht hni
  have hIndOfCF : ∀ B rb, CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb →
      OrdinaryIndBlock E₀ B := by
    intro B rb hcf
    obtain ⟨cb0, _, _, _, _, _, _, _, hcbE, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
    obtain ⟨rc, block, recBlock, r, h0, h', cs_fam, owner, recAddr, _,
      _, hown, hB, _, _, _, ev_fam, hsub_fam, _⟩ := hcf
    obtain ⟨bytesB, cB, msB, -, -, -, -, -, -, -, -, -, hhashB, hblB, hdeB, hmutsB, hposB,
      -, hallIndB, -⟩ := originalRows hrun.bounded hsub_fam hown ev_fam
    have hcEq : cB = cb0 :=
      hS.record_eq ((hS.recordOf_eq_recordAt B).symm.trans hcbE) hhashB (hblB.trans hB) hdeB
    rw [← hcEq] at hcbE
    exact ⟨cB, msB, hcbE, hmutsB, hposB, hallIndB⟩
  -- Induction on `OrdinaryPayReach`: every reached node has a closed `TopRec`, is a payload, or is a local proj
  let HasClosedRec (a : _root_.Address) : Prop :=
    ∃ rs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed rs ∧ ∃ r ∈ rs, r.addr = a
  have hPayReachCases : ∀ a, OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a →
      HasClosedRec a ∨
      (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧ HasClosedRec B) ∨
      (∃ B cp, recordOf E₀ a = some cp ∧ IsProj cp ∧ cp.refs = #[] ∧
        Ix.Cert.ownerOf a cp = B ∧ HasClosedRec B) := by
    intro a ha
    induction ha with
    | payload hB hpay =>
      exact Or.inr (Or.inl ⟨_, hpay, recsW, hw.closed, hB.listed hH hw⟩)
    | payloadOf _ hpay ih =>
      have hcf := checkFamilyCallAt_of_ordinaryFamCallAt_top hH (ordinaryFamOf_spec hpay).2.2
      have hIndB := hIndOfCF _ _ hcf
      rcases ih with hRecB | ⟨B', hof'⟩ | ⟨_, cp, hcp, hpp, _⟩
      · exact Or.inr (Or.inl ⟨_, hpay, hRecB⟩)
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, recAddr', _, _, _, _, _, _, hrb', hchk',
          ⟨recBytes', c', hh', hbl', hsz', hde'⟩, _⟩ := (ordinaryFamOf_spec hof'.1).2.2
        have hrecB : recordOf E₀ (ixAddr recAddr') = some c' := by
          obtain ⟨lc, hget, hraw, -⟩ :=
            hH recBytes' c' hh' hsz' (Ingress.deConstant_of_deConstantExact hde') hde'
          rw [hbl', ← hrb'] at hget
          unfold recordOf; rw [hget]; simp [hraw, hde', Except.toOption]
        obtain ⟨rs', hR', hgt1⟩ := ordinaryFamRecRecord_of_checkedRecord hS hH hrecB hchk' hnoColl
        rw [hrb'] at hR'
        exact hR'.not_indBlock (by omega) hIndB
      · exfalso
        obtain ⟨cb, ms, hcb, hms, _⟩ := hIndB
        exact proj_not_block (Option.some.inj (hcp.symm.trans hcb) ▸ hpp) ⟨ms, hms⟩
    | @ref _ xRef _ hu hna ih =>
      have hncAt : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) xRef :=
        fun hc => hna (OrdinaryAlreadyStoredRole.of_covered hc)
      rcases ih with ⟨rs, hclRs, r, hr, hra⟩ | ⟨B, hof, hRecB⟩ | ⟨_, cp, hcp, _, hrefs0, _⟩
      · obtain ⟨c', i, hc', hi, hx⟩ := hu
        have hrecR : recordOf E₀ r.addr = some r.c := topRec_recordOf_og hH r
        rw [hra] at hrecR
        have ec : c' = r.c := Option.some.inj (hc'.symm.trans hrecR)
        subst ec
        obtain ⟨-, hbody⟩ := (hclRs r hr).2 i (by rwa [Assembly.usedRefIdxs_eq]) _ hx
        rcases hbody with ⟨-, r', hr', hr'a, -⟩ | hcov
        · exact Or.inl ⟨rs, hclRs, r', hr', hr'a⟩
        · exact (hncAt hcov).elim
      · have hcf := checkFamilyCallAt_of_ordinaryFamCallAt_top hH (ordinaryFamOf_spec hof).2.2
        obtain ⟨rc0, blk0, loc0, out0, mid0, after0, cs0, own0, recAddr0, cRb0,
          hrc0, hown0, hB0, href0, hrb0, _, ev_fam0, hsub_fam0, _⟩ := hcf
        match Obs.«KernelModeled::check_family».obs ev_fam0 with
        | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (ev_spdgszmw := strip)
            (ev_txlftlfq := refsRun) (hc1474 := hcs0) .. =>
          have hcleanEq : clean = rc0 := role_ctx_without_axioms_eq_top hrc0 strip
          subst clean
          have hthrough := (ev_fam0.call_heap_bounds
            (cl := ⟨"KernelModeled::check_family_refs", [rc0, blk0, loc0], start⟩)
            (by rw [hcs0]; simp)).1
          obtain ⟨rawRb, cRb, hhRb, hblRb, _, _, hexRb, usedIn⟩ :=
            check_family_refs_checkedIn (calls := calls)
              ⟨own0, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hthrough hown0, hB0⟩
              ⟨recAddr0, Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hthrough href0, hrb0⟩
              (fun cl hcl => hsub_fam0 cl (by rw [hcs0]; simp [hcl])) refsRun
          obtain ⟨c', idx, hc', hused, hget⟩ := hu
          have hcEq : cRb = c' :=
            hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc') hhRb hblRb hexRb
          subst c'
          have hEdge := usedIn idx (by rwa [Assembly.usedRefIdxs_eq]) xRef hget
          obtain ⟨_, _, _, _, rawX, child, extX, haX, ⟨_, permit, _⟩,
            hashX, idX, sizeX, decX, exactX, hact⟩ := hEdge
          have hrecX : recordOf E₀ xRef = some child := by
            obtain ⟨lc, hgetX, hrawX, -⟩ := hH rawX child hashX sizeX decX exactX
            rw [idX] at hgetX
            unfold recordOf; rw [hgetX]; simp [hrawX, exactX, Except.toOption]
          have hcur := (hrc0.mono hthrough).mono (extX.trans permit.heap_extends)
          have haCur := Core.BaseSeams.addr_mono permit.heap_extends haX
          rcases hact with ⟨hlocM, ax, ptr, r', h1, h2, csCi, hax, hixAx, hsubCi, evCi⟩ |
              ⟨_, _, _, lift, ⟨_, evCov⟩, hne⟩ |
              ⟨_, _, _, _, _, _, lift, ⟨_, evCov⟩, ⟨_, evCtx⟩, ⟨_, evRec, hsubRec⟩, htarget, _⟩
          · -- `LocalMember child B` loaded via `Ingress::get_ci` → canonical projection with `refs = #[]`
            obtain ⟨rawC, cC, -, hhC, hbaC, hxC, htvC, -⟩ := Claim.get_ci_head hax evCi
            have hcc : cC = child :=
              hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans (hixAx ▸ hrecX))
                (Core.hashed_mono hsubCi hhC) hbaC hxC
            subst cC
            rcases hlocM with ⟨⟨idxP, blkP⟩, hp, hblkP⟩ | ⟨⟨idxP, cidxP, blkP⟩, hp, hblkP⟩
            · dsimp only at hblkP; subst blkP
              have hproj : Assembly.IsProjInfo child.info := by rw [hp]; trivial
              have hcanon := (Claim.proj_canon hbaC hxC htvC hproj).1
              have href0 : child.refs = #[] := by rw [hcanon]
              exact Or.inr (Or.inr ⟨B, child, hrecX, Or.inr (Or.inl ⟨⟨idxP, B⟩, hp⟩), href0,
                by simp [Ix.Cert.ownerOf, hp], hRecB⟩)
            · dsimp only at hblkP; subst blkP
              have hproj : Assembly.IsProjInfo child.info := by rw [hp]; trivial
              have hcanon := (Claim.proj_canon hbaC hxC htvC hproj).1
              have href0 : child.refs = #[] := by rw [hcanon]
              exact Or.inr (Or.inr ⟨B, child, hrecX, Or.inr (Or.inr (Or.inl ⟨⟨idxP, cidxP, B⟩, hp⟩)),
                href0, by simp [Ix.Cert.ownerOf, hp], hRecB⟩)
          · exact (hncAt ((Claim.walk_covered_lim_spec (hcur.mono lift)
              (Core.BaseSeams.addr_mono lift haCur) evCov).2.resolve_left hne)).elim
          · have hpass := lift.trans evCov.heap_extends
            obtain ⟨more, hwalk⟩ := Claim.walk_ctx_lim_spec (hcur.mono hpass)
              (Core.BaseSeams.addr_mono hpass haCur) evCtx
            rcases hwalk with rfl | ⟨hcovAt, _⟩
            · obtain ⟨_, rsX, hmemX, hclX, _⟩ :=
                Claim.run_check_transitive_lim_spec (hcur.mono (hpass.trans more)) htarget evRec
              have hmemX' : xRef ∈ (rsX.map (Claim.TopRec.mono hsubRec)).map (·.addr) := by
                rwa [Claim.map_addr_topRec_mono]
              obtain ⟨rX, hrX, hrXa⟩ := List.mem_map.mp hmemX'
              exact Or.inl ⟨rsX.map (Claim.TopRec.mono hsubRec), hclX.mono hsubRec, rX, hrX, hrXa⟩
            · exact (hncAt hcovAt).elim
      · obtain ⟨c', i, hc', _, hx⟩ := hu
        have ec : cp = c' := Option.some.inj (hcp.symm.trans hc')
        rw [← ec, hrefs0] at hx; simp at hx
    | @owner _ cOwn _ hc hp ih =>
      rcases ih with ⟨rs, hclRs, r, hr, hra⟩ | ⟨B, hof, _⟩ | ⟨B, cp, hcp, _, _, ho, hRecB⟩
      · have hrecR : recordOf E₀ r.addr = some r.c := topRec_recordOf_og hH r
        rw [hra] at hrecR
        have ec : cOwn = r.c := Option.some.inj (hc.symm.trans hrecR)
        obtain ⟨r', hr', hr'a, -⟩ := (hclRs r hr).1 (by
          rw [← ec]
          rcases hp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩
          · exact Or.inl ⟨p, h⟩
          · exact Or.inr (Or.inl ⟨p, h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨p, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨p, h⟩)))
        exact Or.inl ⟨rs, hclRs, r', hr', by rw [hra, ← ec] at hr'a; exact hr'a⟩
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, recAddr', _, _, _, _, _, _, hrb', hchk',
          ⟨recBytes', c', hh', hbl', hsz', hde'⟩, _⟩ := (ordinaryFamOf_spec hof).2.2
        have hrecA' : recordOf E₀ (ixAddr recAddr') = some c' := by
          obtain ⟨lc, hget, hraw, -⟩ :=
            hH recBytes' c' hh' hsz' (Ingress.deConstant_of_deConstantExact hde') hde'
          rw [hbl', ← hrb'] at hget
          unfold recordOf; rw [hget]; simp [hraw, hde', Except.toOption]
        obtain ⟨rs', hR', _⟩ := ordinaryFamRecRecord_of_checkedRecord hS hH hrecA' hchk' hnoColl
        rw [hrb'] at hR'
        exact proj_not_block (Option.some.inj (hc.symm.trans hR'.record) ▸ hp) ⟨rs', hR'.muts⟩
      · have ec : cp = cOwn := Option.some.inj (hcp.symm.trans hc)
        rw [← ec, ho]; exact Or.inl hRecB
  rcases ordinaryGroupAdds_cases hS hH hax hw hadd with
    ⟨_, r, hr, hra⟩ | ⟨_, _, _, _, p, hp, hpp, -⟩ | ⟨ro, hro, hstd, had, -⟩ | hpay
  · exact hfinishRec recsW hw.closed r hr hra
  · exact (hnp (Option.some.inj (hcE.symm.trans hp) ▸ hpp)).elim
  · exact (hnotRole ⟨ro, hro, had, Or.inr hstd⟩).elim
  · rcases ordinaryPayAdds_cases hP hg6 hg hpay with ⟨hpr, -⟩ | ⟨_, _, _, _, _, p, hp, hpp, -⟩
    · rcases hPayReachCases A hpr with ⟨rs, hclRs, r, hr, hra⟩ | ⟨B, hof, _⟩ | ⟨_, cp, hcp, hpp, _⟩
      · exact hfinishRec rs hclRs r hr hra
      · exfalso
        have hcf : CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B A :=
          checkFamilyCallAt_of_ordinaryFamCallAt_top hH (ordinaryFamOf_spec hof).2.2
        have hIndB : OrdinaryIndBlock E₀ B := hIndOfCF B A hcf
        obtain ⟨_, _, _, _, _, _, _, recAddr', _, _, _, _, _, _, hrb', hchk',
          ⟨recBytes', c', hh', hbl', hsz', hde'⟩, _⟩ := (ordinaryFamOf_spec hof).2.2
        have hrecA' : recordOf E₀ (ixAddr recAddr') = some c' := by
          obtain ⟨lc, hget, hraw, -⟩ :=
            hH recBytes' c' hh' hsz' (Ingress.deConstant_of_deConstantExact hde') hde'
          rw [hbl', ← hrb'] at hget
          unfold recordOf; rw [hget]; simp [hraw, hde', Except.toOption]
        obtain ⟨rs', hR', hgt1⟩ := ordinaryFamRecRecord_of_checkedRecord hS hH hrecA' hchk' hnoColl
        rw [hrb'] at hR'
        have hTwP : GroupNew R R₁ A ∧ Unclaimed fam A ∧
            (∃ crb' rs', OrdinaryFamRecRecord E₀ A crb' rs' ∧ rs'.size ≠ 0) ∧
            (∃ B, IsGroupTwinOf calls bAddr t E₀ g B A) :=
          ⟨hnewA, hU, ⟨c', rs', hR', by omega⟩, ⟨B, hIndB, hcf⟩⟩
        have hsome : twin A = some (Classical.choose hTwP.2.2.2) := by
          dsimp only [twin, ordinaryGroupTwin]; exact dite_eq_left hTwP
        exact nomatch htw.symm.trans hsome
      · exact (hnp (Option.some.inj (hcE.symm.trans hcp) ▸ hpp)).elim
    · exact (hnp (Option.some.inj (hcE.symm.trans hp) ▸ hpp)).elim

/-- Running invariant of the prefix-threaded binding-group closure fold at group `g`. -/
structure OrdinaryGroupPrefixFoldInv (t : RoleTable) (R₁ : Ixon.Env) (g : Nat)
    (env₀ env : Env .anon) : Prop where
  base : OrdinaryGroupFoldInv.{u} t R₁ g env
  ext₀ : EnvExt env₀ env
  reg : ∃ Reg : NativeFam .anon → Prop,
    UniformEnvInvReg.{u} t Reg env ∧
    NativeCapsRegComplete env Reg ∧
    (∀ E, RecordsFor R₁ E → UniformNativeReg t E env Reg)
  hashKeyed : HashKeyed t env
  prefixTop : ∀ E, RecordsFor R₁ E → Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env

/-- The prefix-threaded binding-group closure fold as an `OrdinaryUnitFold`. -/
def ordinaryGroupPrefixFold (t : RoleTable) (E₀ R₁ : Ixon.Env) (g : Nat)
    (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address)
    (env₀ : Env .anon) :
    OrdinaryUnitFold (Env .anon) _root_.Address _root_.Address where
  Inv := OrdinaryGroupPrefixFoldInv.{u} t R₁ g env₀
  Ext := fun env env' => ∀ ci ∈ env.consts, ci ∈ env'.consts
  Stored := StoredAt t
  Post := fun A env => ∀ x, OrdinaryOwns E₀ fam A x →
    ∃ ci ∈ env.consts, ci.name = keyOf t x ∧
      KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) x ci
  owns := OrdinaryOwns E₀ fam
  needs := OrdinaryNeeds E₀ fam twin
  rank := rank
  ext_refl := fun _ _ h => h
  ext_trans := fun h₁ h₂ ci hci => h₂ ci (h₁ ci hci)
  stored_mono := fun _ h hx => by
    obtain ⟨ci, hci, hname⟩ := hx
    exact ⟨ci, h ci hci, hname⟩
  post_mono := fun _ h hp x hx => by
    obtain ⟨ci, hci, hname, hk⟩ := hp x hx
    exact ⟨ci, h ci hci, hname, hk⟩

private theorem unitStoreHolds_of_recordsFor_R1_top {calls : List (Call F)} {t : RoleTable}
    {E₀ R₁ Ec E : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    (hclosed₁ : UsedClosed R₁) (hle1E : GroupStoreLe R₁ E₀)
    (hblobs1E : ∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b)
    (hst : StepStore calls t E₀ Ec)
    (hR₁A : recordOf R₁ A = some c) (hE : RecordsFor R₁ E) :
    UnitStoreHolds Ec E₀ E A c := by
  refine ⟨hE.1, fun x cx hx hEc => ?_, fun x b hb => hE.2.2.1 x b (hblobs1E x b hb)⟩
  have hR₁x : recordOf R₁ x = some cx := by
    rcases hx with hxA | hca | hu
    · subst x
      have hE₀A : recordOf E₀ A = some c := recordOf_of_storeLe_top hle1E hR₁A
      have e : c = cx := Option.some.inj ((hst.runRecord A c hE₀A).symm.trans hEc)
      rw [← e]; exact hR₁A
    · rcases hca with ⟨hxA, _⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · subst x
        have hE₀A : recordOf E₀ A = some c := recordOf_of_storeLe_top hle1E hR₁A
        have e : c = cx := Option.some.inj ((hst.runRecord A c hE₀A).symm.trans hEc)
        rw [← e]; exact hR₁A
      · rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
        · have hP := (hclosed₁.2 A c ms hR₁A hms i m hm).1
          have e := Option.some.inj
            ((hst.runRecord _ _ (recordOf_of_storeLe_top hle1E hP)).symm.trans hEc)
          rw [← e]; exact hP
        · have hP := (hclosed₁.2 A c ms hR₁A hms i (.indc ind) hm).2 ind rfl j hj
          have e := Option.some.inj
            ((hst.runRecord _ _ (recordOf_of_storeLe_top hle1E hP)).symm.trans hEc)
          rw [← e]; exact hP
    · obtain ⟨c', i, hc', hi, hget⟩ := hu
      have e : c = c' := Option.some.inj ((recordOf_of_storeLe_top hle1E hR₁A).symm.trans hc')
      subst e
      obtain ⟨cx₁, hcx₁⟩ := Option.isSome_iff_exists.mp ((hclosed₁.1 A c hR₁A).2 i hi x hget)
      have e2 := Option.some.inj
        ((hst.runRecord x cx₁ (recordOf_of_storeLe_top hle1E hcx₁)).symm.trans hEc)
      rw [← e2]; exact hcx₁
  exact hE.2.1 x cx hR₁x

private theorem famStoreHolds_of_recordsFor_R1_top {E₀ R₁ E : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    (hclosed₁ : UsedClosed R₁) (hle1E : GroupStoreLe R₁ E₀)
    (hblobs1E : ∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b)
    (hR₁A : recordOf R₁ A = some c) (hR₁rb : recordOf R₁ rb = some crb)
    (hE : RecordsFor R₁ E) :
    FamStoreHolds E₀ E A c rb crb := by
  refine ⟨hE.1, fun x cx hx hE₀ => ?_, fun x b hb => hE.2.2.1 x b (hblobs1E x b hb)⟩
  have hrec : ∀ {D : _root_.Address} {cD : Ixon.Constant}, recordOf R₁ D = some cD →
      (x = D ∨ ConstAddrOf D cD x ∨ UsedRef E₀ D x) → recordOf R₁ x = some cx := by
    intro D cD hD hcase
    rcases hcase with rfl | hca | hu
    · have e := Option.some.inj ((recordOf_of_storeLe_top hle1E hD).symm.trans hE₀)
      rw [← e]; exact hD
    · rcases hca with ⟨rfl, _⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · have e := Option.some.inj ((recordOf_of_storeLe_top hle1E hD).symm.trans hE₀)
        rw [← e]; exact hD
      · rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
        · have hP := (hclosed₁.2 D cD ms hD hms i m hm).1
          have e := Option.some.inj ((recordOf_of_storeLe_top hle1E hP).symm.trans hE₀)
          rw [← e]; exact hP
        · have hP := (hclosed₁.2 D cD ms hD hms i (.indc ind) hm).2 ind rfl j hj
          have e := Option.some.inj ((recordOf_of_storeLe_top hle1E hP).symm.trans hE₀)
          rw [← e]; exact hP
    · obtain ⟨c', i, hc', hi, hget⟩ := hu
      have e : cD = c' := Option.some.inj ((recordOf_of_storeLe_top hle1E hD).symm.trans hc')
      subst e
      obtain ⟨cx₁, hcx₁⟩ := Option.isSome_iff_exists.mp ((hclosed₁.1 D cD hD).2 i hi x hget)
      have e2 := Option.some.inj ((recordOf_of_storeLe_top hle1E hcx₁).symm.trans hE₀)
      rw [← e2]; exact hcx₁
  have hR₁x : recordOf R₁ x = some cx := by
    rcases hx with h | h | h | h | h | h
    · exact hrec hR₁A (Or.inl h)
    · exact hrec hR₁rb (Or.inl h)
    · exact hrec hR₁A (Or.inr (Or.inl h))
    · exact hrec hR₁rb (Or.inr (Or.inl h))
    · exact hrec hR₁A (Or.inr (Or.inr h))
    · exact hrec hR₁rb (Or.inr (Or.inr h))
  exact hE.2.1 x cx hR₁x

private theorem opRoles_sub_ordinaryOpRoles_top :
    ∀ r : Ix.Kernel.Role, r ∈ RoleOps.opRoles → r ∈ ordinaryOpRoles := by
  intro r; cases r <;> decide

private theorem reservedBasis_prelude_lt6_top :
    ∀ r : Ix.Kernel.Role, (Ix.Kernel.reservedBasisNames : List KKey).contains (.role r) = true →
      r ∈ IxVM.Consistency.preludeRoles ∧ Ix.SpecDigest.groupOf r < 6 := by
  intro r; cases r <;> decide

private theorem natOpNames_sub_opRoles_top :
    ∀ r : Ix.Kernel.Role, (Ix.Kernel.natOpNames : List KKey).contains (.role r) = true →
      r ∈ RoleOps.opRoles := by
  intro r; cases r <;> decide

private theorem natDivModNames_sub_opRoles_top :
    ∀ r : Ix.Kernel.Role, (Ix.Kernel.natDivModNames : List KKey).contains (.role r) = true →
      r ∈ RoleOps.opRoles := by
  intro r; cases r <;> decide

/-- **Prefix-threaded binding-group closure fold** at group `g` (`6 ≤ g < 80`):
runs `ordinaryGroupPrefixFold` over `R₁ = closureStoreOf t g (Rs g) (Rs (g + 1))` using ONLY
`OrdinaryAssemblyHooks.{u}`, producing `env₁` with `ClosureFoldResult`, `EnvExt env₀ env₁`,
`UniformEnvInvReg` + `NativeCapsRegComplete` + `UniformNativeReg`, `HashKeyed`, and
store-polymorphic `Decl.UniformPrefixInv E t (Binding.topLim g) env₁` for all `RecordsFor R₁ E`. -/
private theorem ordinary_group_prefix_closure_fold (hooks : OrdinaryAssemblyHooks.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ Ec : Ixon.Env}
    {Rs : Nat → Ixon.Env} {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    {env₀ : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hg6 : 6 ≤ g) (hg : g < 80)
    (hcl : OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (hpb : OrdinaryPrefixBnd.{u} t (· < g) (Rs g) env₀)
    (hEc' : RecordsFor (Rs (g + 1)) Ec)
    (hst : StepStore calls t E₀ Ec) :
    let R₁ := closureStoreOf t g (Rs g) (Rs (g + 1))
    ∃ env₁,
      ClosureFoldResult.{u} t R₁ g env₀ env₁ ∧
      EnvExt env₀ env₁ ∧
      (∃ Reg : NativeFam .anon → Prop,
        UniformEnvInvReg.{u} t Reg env₁ ∧
        NativeCapsRegComplete env₁ Reg ∧
        (∀ E, RecordsFor R₁ E → UniformNativeReg t E env₁ Reg)) ∧
      HashKeyed t env₁ ∧
      (∀ E, RecordsFor R₁ E → Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₁) := by
  classical
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  let lim : Option Nat := some (RoleVal.groupValLimit g)
  have hlimEq : Binding.topLim g = lim := Binding.topLim_valLimit hg
  have hb : OrdinaryBnd.{u} t (· < g) R env₀ := hpb.toOrdinaryBnd
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hbd := hrun.bounded
  have hobs := hrun.callObs
  have hfamMod := hrun.famModeled
  have hcanonCov : Ingress.CanonicalHashCoverage Ec calls :=
    Binding.stepStore_canonicalHashCoverage hS hH hst
  have hleR : GroupStoreLe R R' := by
    show GroupStoreLe (Rs g) (Rs (g + 1))
    rw [hrun.rsDef g, hrun.rsDef (g + 1)]
    exact groupStore_mono_top hrun.basisLoaded hg6
  have hleE' : GroupStoreLe R' E₀ := by
    show GroupStoreLe (Rs (g + 1)) E₀
    rw [hrun.rsDef (g + 1)]
    exact groupStore_loaded_top hrun.basisLoaded (by omega)
  have hdecR : ∀ x lc, R.consts.get? x = some lc → ∃ c, Ixon.deConstantExact lc.rawBytes = .ok c := by
    intro x lc hx
    obtain ⟨c, -, hdec⟩ := hS.decoded x lc (hleE'.1 x lc (hleR.1 x lc hx))
    exact ⟨c, hdec⟩
  have hle1 : GroupStoreLe R R₁ := closureStoreOf_le_left_top hdecR hleR
  have hle1E : GroupStoreLe R₁ E₀ :=
    ⟨fun x lc h => hleE'.1 x lc (closureStoreOf_le_right_top.1 x lc h),
     fun x b h => hleE'.2 x b (closureStoreOf_le_right_top.2 x b h)⟩
  have hblobs1E : ∀ x b, E₀.blobs.get? x = some b → R₁.blobs.get? x = some b := by
    intro x b hbE
    show (Rs (g + 1)).blobs.get? x = some b
    rw [hrun.rsDef (g + 1), groupStore_above_top (by omega)]
    exact hbE
  have hEc1 : RecordsFor R₁ Ec := recordsFor_of_storeLe_top closureStoreOf_le_right_top hEc'
  let fam := ordinaryGroupFam calls bAddr t env₀ E₀ R R₁ g
  let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
  obtain ⟨rank, hG, hSF⟩ := ordinaryGroupGraph_explicit_top hrun hg6 hg hb
  -- Enumerate the finite list of new group units in `R₁`
  obtain ⟨us, hus⟩ : ∃ us : List _root_.Address,
      ∀ A, A ∈ us ↔ OrdinaryGroupUnit t env₀ R R₁ fam A := by
    refine ⟨(R₁.consts.toList.map (·.1)).filter (fun a => decide (OrdinaryGroupUnit t env₀ R R₁ fam a)),
      fun a => ?_⟩
    rw [List.mem_filter]
    constructor
    · rintro ⟨_, hd⟩; exact of_decide_eq_true hd
    · intro hU
      refine ⟨?_, decide_eq_true hU⟩
      obtain ⟨_, _, c, hc, _⟩ := hU
      unfold recordOf at hc
      cases hg : R₁.consts.get? a with
      | none => rw [hg] at hc; cases hc
      | some lc =>
        rw [Std.HashMap.get?_eq_getElem?] at hg
        exact List.mem_map.mpr ⟨(a, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩
  -- Initial invariant at `env₀`
  have hprov₀ : ∀ ci ∈ (claimedEnv env₀).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci := by
    intro ci hci
    rcases hb.shape.reading.provenance ci hci with h1 | h2 | ⟨a, hk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, keptIn_of_storeLe_top hle1 hk⟩)
  have hwhole₀ : ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₀.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₀ B ms :=
    fun E hagree => hb.facts.whole E (storesAgree_of_storeLe_top hle1 hagree)
  have hsf₀ : ∃ famOf, StoredOrdinaryFamilies t R₁ env₀ famOf := by
    obtain ⟨famOf, hsf⟩ := hb.facts.storedFams
    refine ⟨famOf, storedOrdinaryFamilies_lift_top hle1 hG.usedClosed₁ (fun _ h => h)
      hb.facts.envInv.nodup hsf ?_⟩
    intro B cb hB hroute hstB
    cases hRB : recordOf R B with
    | some cbR =>
      have e : cbR = cb := Option.some.inj ((recordOf_of_storeLe_top hle1 hRB).symm.trans hB)
      subst e
      have hrouteR : Route.blockRoute R B = some true :=
        Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe_top hle1)
          hb.shape.usedClosed (by unfold Binding.FamilyFlat.Held; rw [hRB]; rfl) true hroute
      exact hsf.selected B cbR hRB hrouteR hstB
    | none =>
      exfalso
      have hnewB : GroupNew R R₁ B := ⟨by rw [hB]; rfl, hRB⟩
      by_cases hU : Unclaimed fam B
      · have hne := hG.famModeled B cb hnewB hU hB hroute
        cases hfb : fam B with
        | none => exact hne hfb
        | some rb =>
          obtain ⟨-, -, cb', hcb', -, -, x₀, hx₀, hun⟩ := hG.famNew B rb hfb
          have e : cb' = cb := Option.some.inj (hcb'.symm.trans hB)
          subst e
          exact hun (hstB x₀ hx₀)
      · have hclB : ∃ B', fam B' = some B := by
          by_contra h; exact hU (fun B' hB' => h ⟨B', hB'⟩)
        obtain ⟨B', hB'⟩ := hclB
        obtain ⟨crb, rs, hR, hcrb₁, -⟩ := hG.famRecord B' B hB'
        have e : cb = crb := Option.some.inj (hB.symm.trans hcrb₁)
        subst e
        exact blockRoute_ne_true_of_recrs_top hcrb₁ hR.muts hR.recs hroute
  have hUp₀_all : ∀ E, RecordsFor R₁ E → Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env₀ := by
    intro E hE1
    have hcar : Binding.Carried (Binding.topLim g) := by
      rw [hlimEq]; exact Or.inr (Or.inr ⟨g, rfl⟩)
    have hlim : LimWithin (· < g) t (Binding.topLim g) := by
      rw [hlimEq]
      intro r' _ hlt
      have hle : RoleVal.groupValLimit g ≤ g := by
        unfold RoleVal.groupValLimit
        split
        · omega
        · split
          · omega
          · split <;> omega
      have hlt' := hlt (RoleVal.groupValLimit g) rfl
      omega
    exact hpb.facts.prefixCarried E (recordsFor_of_storeLe_top hle1 hE1) (Binding.topLim g) hcar hlim
  obtain ⟨Reg₀, hinvReg₀, hcomp₀, hnat₀⟩ := hpb.facts.reg
  have h₀ : OrdinaryGroupPrefixFoldInv.{u} t R₁ g env₀ env₀ :=
    ⟨⟨hb.facts.envInv, hprov₀, hwhole₀, hb.facts.opsAdmitted, hsf₀⟩,
     EnvExt.refl env₀,
     ⟨Reg₀, hinvReg₀, hcomp₀, fun E hE1 => hnat₀ E (recordsFor_of_storeLe_top hle1 hE1)⟩,
     hpb.facts.hashKeyed, hUp₀_all⟩
  -- Fold axioms (owns_apart, fresh_at, needs_earlier)
  have hOwnsApart : (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).OwnsApart us := by
    intro A hA B hB x hxA hxB
    obtain ⟨_, hUA, cA, hcA₁, _⟩ := (hus A).mp hA
    obtain ⟨_, hUB, cB, hcB₁, _⟩ := (hus B).mp hB
    obtain ⟨cA', hcA', hA1 | ⟨rbA, crbA, hfaA, hcrbA, hrxA⟩⟩ := hxA
    · have eA : cA' = cA := Option.some.inj (hcA'.symm.trans (recordOf_of_storeLe_top hle1E hcA₁))
      rw [eA] at hA1
      obtain ⟨cB', hcB', hB1 | ⟨rbB, crbB, hfaB, hcrbB, hrxB⟩⟩ := hxB
      · have eB : cB' = cB := Option.some.inj (hcB'.symm.trans (recordOf_of_storeLe_top hle1E hcB₁))
        rw [eB] at hB1
        exact group_constAddr_inj_top hG.usedClosed₁ hcA₁ hcB₁ hA1 hB1
      · obtain ⟨crbB', _, _, hcrbB₁, _⟩ := hG.famRecord B rbB hfaB
        have eR : crbB' = crbB := Option.some.inj ((recordOf_of_storeLe_top hle1E hcrbB₁).symm.trans hcrbB)
        rw [eR] at hcrbB₁
        have eEq := group_constAddr_inj_top hG.usedClosed₁ hcA₁ hcrbB₁ hA1 hrxB
        exact absurd (eEq ▸ hfaB) (hUA B)
    · obtain ⟨crbA', _, _, hcrbA₁, _⟩ := hG.famRecord A rbA hfaA
      have eRA : crbA' = crbA := Option.some.inj ((recordOf_of_storeLe_top hle1E hcrbA₁).symm.trans hcrbA)
      rw [eRA] at hcrbA₁
      obtain ⟨cB', hcB', hB1 | ⟨rbB, crbB, hfaB, hcrbB, hrxB⟩⟩ := hxB
      · have eB : cB' = cB := Option.some.inj (hcB'.symm.trans (recordOf_of_storeLe_top hle1E hcB₁))
        rw [eB] at hB1
        have eEq := group_constAddr_inj_top hG.usedClosed₁ hcrbA₁ hcB₁ hrxA hB1
        exact absurd (eEq.symm ▸ hfaA) (hUB A)
      · obtain ⟨crbB', _, _, hcrbB₁, _⟩ := hG.famRecord B rbB hfaB
        have eRB : crbB' = crbB := Option.some.inj ((recordOf_of_storeLe_top hle1E hcrbB₁).symm.trans hcrbB)
        rw [eRB] at hcrbB₁
        have eEq := group_constAddr_inj_top hG.usedClosed₁ hcrbA₁ hcrbB₁ hrxA hrxB
        subst eEq
        exact hG.famInj A B rbA x crbA hfaA hfaB hcrbA hrxA
  have hFreshAt : (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).FreshAt env₀ us := by
    intro A hA x hx hst
    obtain ⟨_, _, cA, hcA₁, _, _, x₀, hx₀, hun⟩ := (hus A).mp hA
    obtain ⟨cA', hcA', hca | ⟨rb, crb, hfb, hcrb, hrx⟩⟩ := hx
    · have e : cA' = cA := Option.some.inj (hcA'.symm.trans (recordOf_of_storeLe_top hle1E hcA₁))
      rw [e] at hca
      rcases hca with ⟨rfl, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · rcases hx₀ with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
        · exact hun hst
        · exact standalone_not_block hs ⟨ms, hms⟩
      · have hP : ∃ P, recordOf R₁ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A := by
          rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
          · exact ⟨_, (hG.usedClosed₁.2 A cA ms hcA₁ hms i m hm).1,
              memberProjection_isProj A i m, ownerOf_memberProjection _ A i m⟩
          · exact ⟨_, (hG.usedClosed₁.2 A cA ms hcA₁ hms i (.indc ind) hm).2 ind rfl j hj,
              constructorProjection_isProj A i j, ownerOf_constructorProjection _ A i j⟩
        obtain ⟨P, hP, hPp, hPo⟩ := hP
        have hne : A ≠ x := by
          intro heq; subst heq; rw [hcA₁] at hP
          exact proj_not_block (Option.some.inj hP ▸ hPp) ⟨ms, hms⟩
        have hblk := hwhole₀ R₁ ⟨fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2),
            fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)⟩
          x A P cA ms (find_isSome_of_storedAt hst) hP hPo hne hcA₁ hms
        rcases hx₀ with ⟨_, hs⟩ | ⟨ms', i', m', hms', hm', hxm'⟩
        · exact standalone_not_block hs ⟨ms, hms⟩
        · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
          subst ems
          rcases hxm' with rfl | ⟨ind', j', rfl, hj', rfl⟩
          · exact hun (storedAt_of_find_isSome_top (hblk i' m' hm').1)
          · exact hun (storedAt_of_find_isSome_top ((hblk i' (.indc ind') hm').2 ind' j' rfl hj'))
    · exact hG.famFresh A rb crb x hfb hcrb hrx hst
  have hNeedsEarlier : (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).NeedsEarlier env₀ us := by
    intro A hA x hneed
    obtain ⟨hnewA, hUA, cA, hcA₁, _, _, _, _, _⟩ := (hus A).mp hA
    have hunitOfOwn : ∀ D, GroupNew R R₁ D → Unclaimed fam D → OrdinaryOwns E₀ fam D x →
        ¬ StoredAt t env₀ x → D ∈ us := by
      intro D hnewD hUD hownD hns
      obtain ⟨cD', hcD', hca | ⟨rb, crb, hfb, hcrb, hrx⟩⟩ := hownD
      · obtain ⟨cD, hcD₁⟩ := Option.isSome_iff_exists.mp hnewD.1
        have e : cD' = cD := Option.some.inj (hcD'.symm.trans (recordOf_of_storeLe_top hle1E hcD₁))
        rw [e] at hca
        have hkd : UnitKind cD := by
          rcases Typing.kind_cases cD with hsa | hpr | hbl
          · rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ax, h⟩ | ⟨q, h⟩
            · exact Or.inl ⟨d, h⟩
            · exact Or.inr (Or.inl ⟨rc, h⟩)
            · exact (hG.newNotAxiom D cD ax hnewD hcD₁ h).elim
            · exact (hG.newNotQuot D cD q hnewD hcD₁ h).elim
          · rcases hca with ⟨_, hs⟩ | ⟨ms, _, _, hms, _, _⟩
            · exact (standalone_not_proj hs hpr).elim
            · exact (proj_not_block hpr ⟨ms, hms⟩).elim
          · exact Or.inr (Or.inr hbl)
        exact (hus D).mpr ⟨hnewD, hUD, cD, hcD₁, hG.newInLogic D cD hnewD hcD₁, hkd, x, hca, hns⟩
      · obtain ⟨hnewD', hUD', cD, hcD₁, hlogD, hkdD, y, hy, hnsY⟩ := hG.famNew D rb hfb
        exact (hus D).mpr ⟨hnewD', hUD', cD, hcD₁, hlogD, hkdD, y, hy, hnsY⟩
    rcases hneed with ⟨hused, hok⟩ | ⟨rb, hfa, hused, hok⟩ | ⟨B, rb, crb, htw, hfb, hcrb, hrx⟩
    · rcases hG.rankUsed A x hnewA hUA hused hok with hst | ⟨cA', hcA', hca⟩ | ⟨D, hnewD, hUD, hlt, hownD⟩
      · exact Or.inl hst
      · have e : cA' = cA := Option.some.inj (hcA'.symm.trans hcA₁)
        exact Or.inr (Or.inl ⟨cA, recordOf_of_storeLe_top hle1E hcA₁, Or.inl (e ▸ hca)⟩)
      · by_cases hst : StoredAt t env₀ x
        · exact Or.inl hst
        · exact Or.inr (Or.inr ⟨D, hunitOfOwn D hnewD hUD hownD hst, hownD, hlt⟩)
    · rcases hG.famClosed A rb x hfa hused hok with
        hst | ⟨cA', hcA', hca⟩ | ⟨crb', hcrb', hrx⟩ | ⟨D, hnewD, hUD, hlt, hownD⟩
      · exact Or.inl hst
      · exact Or.inr (Or.inl ⟨cA', recordOf_of_storeLe_top hle1E hcA', Or.inl hca⟩)
      · exact Or.inr (Or.inl ⟨cA, recordOf_of_storeLe_top hle1E hcA₁,
          Or.inr ⟨rb, crb', hfa, recordOf_of_storeLe_top hle1E hcrb', hrx⟩⟩)
      · by_cases hst : StoredAt t env₀ x
        · exact Or.inl hst
        · exact Or.inr (Or.inr ⟨D, hunitOfOwn D hnewD hUD hownD hst, hownD, hlt⟩)
    · rcases hG.twinBlock A B htw with ⟨rb', hfb', _, hlt⟩ | hnone
      · have e : rb' = rb := Option.some.inj (hfb'.symm.trans hfb)
        subst rb'
        obtain ⟨hnewB, hUB, cB, hcB₁, hlogB, hkdB, y, hy, hnsY⟩ := hG.famNew B rb hfb
        exact Or.inr (Or.inr ⟨B, (hus B).mpr ⟨hnewB, hUB, cB, hcB₁, hlogB, hkdB, y, hy, hnsY⟩,
          ⟨cB, recordOf_of_storeLe_top hle1E hcB₁, Or.inr ⟨rb, crb, hfb, hcrb, hrx⟩⟩, hlt⟩)
      · exact nomatch hfb.symm.trans hnone
  -- Step obligations of `ordinaryGroupPrefixFold`
  have hSteps : (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).Steps env₀ us := by
    intro env A hA hFI hext₀ hneed hfr
    obtain ⟨hnewA, hUA, c, hc₁, hlog, hkind, x₀, hx₀, -⟩ := (hus A).mp hA
    have hcE : recordOf E₀ A = some c := recordOf_of_storeLe_top hle1E hc₁
    obtain ⟨Reg, hinvReg, hcomp, hnatAll⟩ := hFI.reg
    have hUpEc : Decl.UniformPrefixInv.{u} Ec t lim env := hlimEq ▸ hFI.prefixTop Ec hEc1
    have hstepInv : OrdinaryStepInv.{u} t Ec lim Reg env :=
      ⟨hinvReg, hcomp, hFI.hashKeyed, hUpEc, hnatAll Ec hEc1⟩
    have hnaxOf : ∀ (D : _root_.Address) (cD : Ixon.Constant),
        recordOf R₁ D = some cD → UnitKind cD → ∀ x, ConstAddrOf D cD x →
          (recordOf R₁ x).isSome = true ∧
          ∀ c' ax, recordOf R₁ x = some c' → c'.info = .axio ax → False := by
      intro D cD hcD hkd x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · refine ⟨by rw [hcD]; rfl, fun c' ax hc' hinfo => ?_⟩
        have e : cD = c' := Option.some.inj (hcD.symm.trans hc')
        rw [← e] at hinfo
        rcases hkd with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ms, h⟩ <;> (rw [h] at hinfo; cases hinfo)
      · rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
        · have hP := (hG.usedClosed₁.2 D cD ms hcD hms i m hm).1
          refine ⟨by rw [hP]; rfl, fun c' ax hc' hinfo => ?_⟩
          have e := Option.some.inj (hP.symm.trans hc')
          rw [← e] at hinfo; cases m <;> simp [memberProjection] at hinfo
        · have hP := (hG.usedClosed₁.2 D cD ms hcD hms i (.indc ind) hm).2 ind rfl j hj
          refine ⟨by rw [hP]; rfl, fun c' ax hc' hinfo => ?_⟩
          have e := Option.some.inj (hP.symm.trans hc')
          rw [← e] at hinfo; simp [constructorProjection] at hinfo
    have hfinish : ∀ (new : List (ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop)
        (Own : _root_.Address → Prop),
        (∀ x, Own x ↔ OrdinaryOwns E₀ fam A x) →
        (new.map (·.name)).Nodup → (∀ ci ∈ new, env.find? ci.name = none) →
        EnvExt env ⟨new ++ env.consts⟩ →
        UniformEnvInvReg.{u} t Reg' ⟨new ++ env.consts⟩ →
        NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg' →
        (∀ E, RecordsFor R₁ E → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg') →
        HashKeyed t ⟨new ++ env.consts⟩ →
        (∀ E, RecordsFor R₁ E → Decl.UniformPrefixInv.{u} E t (Binding.topLim g) ⟨new ++ env.consts⟩) →
        (∀ x, Own x → ∃ ci ∈ new, ci.name = keyOf t x ∧
          KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) x ci) →
        (∀ ci ∈ new, (∃ x, Own x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
        (∀ ci ∈ new, (∃ B cb x, recordOf R₁ B = some cb ∧ ConstAddrOf B cb x ∧ ci.name = keyOf t x ∧
            ∀ y, ConstAddrOf B cb y → ∃ ci' ∈ new, ci'.name = keyOf t y) ∨
          ∃ k s, ci.name = .aux k s) →
        (∀ x, Own x → GroupNew R R₁ x) →
        (∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf') →
        ∃ s', (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).Inv s' ∧
          (∀ ci ∈ env.consts, ci ∈ s'.consts) ∧
          (∀ x, OrdinaryOwns E₀ fam A x → StoredAt t s' x) ∧
          (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).Post A s' ∧
          ∀ x, StoredAt t s' x → StoredAt t env x ∨ OrdinaryOwns E₀ fam A x := by
      intro new Reg' Own hOwn hnd' hfr' hextStep hinvReg' hcomp' hnatAll' hhk' hUpAll'
        hkept hnames hwholeUnits hnewOwn hsf'
      have hinv' : UniformEnvInv.{u} t ⟨new ++ env.consts⟩ := UniformEnvInv.ofReg hinvReg' hcomp'
      have hprov' : ∀ ci ∈ (claimedEnv ⟨new ++ env.consts⟩).consts,
          (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
            ∃ a, KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci := by
        intro ci hci
        obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
        rcases List.mem_append.mp hmem with hnew | hold
        · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
          · obtain ⟨ci', hci', hname', hk⟩ := hkept x hx
            have e : ci' = ci := eq_of_name_eq_top hnd' hci' hnew (hname'.trans hname.symm)
            rw [e] at hk; exact Or.inr (Or.inr ⟨x, hk⟩)
          · exact Or.inl (projInfo_of_aux_top haux (by simpa using hkeep))
        · exact hFI.base.prov ci (List.mem_filter.mpr ⟨hold, hkeep⟩)
      have hwhole' : ∀ (E : Ixon.Env), StoresAgree R₁ E →
          ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
            ((⟨new ++ env.consts⟩ : Env .anon).find? (keyOf t a)).isSome = true →
            recordOf E a = some c → Ix.Cert.ownerOf a c = B → B ≠ a →
            recordOf E B = some cb → cb.info = .muts ms →
            BlockStored t ⟨new ++ env.consts⟩ B ms :=
        whole_preserve_of_units ht hG.usedClosed₁ hinv'.nodup hFI.base.whole hwholeUnits
      have hops' : ∀ r ∈ RoleOps.opRoles,
          ((⟨new ++ env.consts⟩ : Env .anon).find? (.role r)).isSome = true →
          Ix.SpecDigest.groupOf r < g := by
        intro r hr hfd
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
        have hmem := Env.find?_mem hci
        have hname := Env.find?_name hci
        rcases List.mem_append.mp hmem with hnew | hold
        · rcases hnames ci hnew with ⟨x, hx, hnm⟩ | ⟨_, _, haux⟩
          · have hkeyx : keyOf t x = .role r := hnm.symm.trans hname
            have hax : t.addressOf? r = some x := Core.addressOf_of_keyOf htwf hkeyx
            have hnewx : GroupNew R R₁ x := hnewOwn x hx
            have hR1_x : ∃ lc, R₁.consts.get? x = some lc := by
              obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewx.1
              unfold recordOf at hcx
              cases hg : R₁.consts.get? x with
              | none => rw [hg] at hcx; cases hcx
              | some lc => exact ⟨lc, rfl⟩
            obtain ⟨lcx, hlcx1⟩ := hR1_x
            obtain ⟨hnrux, hlcx'⟩ := ordinaryRecordsAt_consts_top.mp hlcx1
            have hnewx' : GroupNew R R' x :=
              ⟨by obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewx.1
                  unfold recordOf at hcx ⊢; rw [hlcx1] at hcx; rw [hlcx']; rw [hcx]; rfl,
               hnewx.2⟩
            have hrg : r ∈ roleGroup g := hG.opsOwn x r hnewx' hax hr
            exfalso; exact hnrux ⟨⟨r, hrg, hax, Or.inl hr⟩, hnewx'⟩
          · exact absurd (hname.symm.trans haux) (by intro h; cases h)
        · have hf := Typing.find_of_mem_nodup hFI.base.inv.nodup hold
          rw [hname] at hf
          exact hFI.base.opsAdmitted r hr (by rw [hf]; rfl)
      refine ⟨⟨new ++ env.consts⟩,
        ⟨⟨hinv', hprov', hwhole', hops', hsf'⟩, hFI.ext₀.trans hextStep,
         ⟨Reg', hinvReg', hcomp', hnatAll'⟩, hhk', hUpAll'⟩,
        fun ci hci => List.mem_append_right _ hci, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨ci, hci, hname, -⟩ := hkept x ((hOwn x).mpr hx)
        exact ⟨ci, List.mem_append_left _ hci, hname⟩
      · intro x hx
        obtain ⟨ci, hci, hname, hk⟩ := hkept x ((hOwn x).mpr hx)
        exact ⟨ci, List.mem_append_left _ hci, hname, hk⟩
      · intro x hx
        obtain ⟨ci, hci, hname⟩ := hx
        rcases List.mem_append.mp hci with hnew | hold
        · rcases hnames ci hnew with ⟨x', hx', hname'⟩ | ⟨k, s, haux⟩
          · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hname')
            rw [e]; exact Or.inr ((hOwn x').mp hx')
          · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s)
        · exact Or.inl ⟨ci, hold, hname⟩
    have hnewConstAddr : ∀ (D : _root_.Address) (cD : Ixon.Constant),
        GroupNew R R₁ D → recordOf R₁ D = some cD →
        ∀ x, ConstAddrOf D cD x → GroupNew R R₁ x := by
      intro D cD hnewD hcD x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · exact hnewD
      · have hP : ∃ P, recordOf R₁ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = D := by
          rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
          · exact ⟨_, (hG.usedClosed₁.2 D cD ms hcD hms i m hm).1,
              memberProjection_isProj D i m, ownerOf_memberProjection _ D i m⟩
          · exact ⟨_, (hG.usedClosed₁.2 D cD ms hcD hms i (.indc ind) hm).2 ind rfl j hj,
              constructorProjection_isProj D i j, ownerOf_constructorProjection _ D i j⟩
        obtain ⟨P, hP, hPp, hPo⟩ := hP
        refine ⟨by rw [hP]; rfl, ?_⟩
        cases hRx : recordOf R x with
        | none => rfl
        | some Px =>
          exfalso
          have eP : Px = P := Option.some.inj ((recordOf_of_storeLe_top hle1 hRx).symm.trans hP)
          obtain ⟨cD', hcD'⟩ := Option.isSome_iff_exists.mp (hb.shape.usedClosed.1 x Px hRx).1
          rw [eP, hPo] at hcD'
          have h2 := hnewD.2; rw [hcD'] at h2; cases h2
    have hsfPreservePlain : ∀ (new : List (ConstantInfo .anon)),
        ((new ++ env.consts).map (·.name)).Nodup →
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
        fam A = none →
        (Route.blockRoute R₁ A ≠ some true) →
        ∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf' := by
      intro new hnd₂ hnames hfa hnr
      obtain ⟨famOf, hsf⟩ := hFI.base.storedFams
      refine ⟨famOf, storedOrdinaryFamilies_lift_top ⟨fun _ _ h => h, fun _ _ h => h⟩
        hG.usedClosed₁ (fun _ h => List.mem_append_right _ h) hnd₂ hsf ?_⟩
      intro B cb hB hroute hstB
      have hBA : B ≠ A := by rintro rfl; exact hnr hroute
      have hstOld : ∀ x, ConstAddrOf B cb x → StoredAt t env x := by
        intro x hx
        obtain ⟨ci, hci, hname⟩ := hstB x hx
        rcases List.mem_append.mp hci with hnew | hold
        · rcases hnames ci hnew with ⟨x', hxA, hnm'⟩ | ⟨k, s, haux⟩
          · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
            subst e
            exact absurd (group_constAddr_inj_top hG.usedClosed₁ hB hc₁ hx hxA) hBA
          · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s)
        · exact ⟨ci, hold, hname⟩
      exact hsf.selected B cb hB hroute hstOld
    have hkeyFreeOfNewFresh : ∀ x, GroupNew R R₁ x → ¬ StoredAt t env₀ x →
        Decl.KeyFree (keyOf t x) := by
      intro x hnewX hns0
      cases hk : keyOf t x with
      | id _ =>
        exact ⟨by simp [Ix.Kernel.reservedBasisNames],
               by simp [Ix.Kernel.natOpNames],
               by simp [Ix.Kernel.natDivModNames]⟩
      | aux k s => exact absurd hk (keyOf_nonAux t x k s)
      | role ro =>
        have ha : t.addressOf? ro = some x := Core.addressOf_of_keyOf htwf hk
        have hnotOp : ro ∉ RoleOps.opRoles := by
          intro hop
          have hR1_x : ∃ lc, R₁.consts.get? x = some lc := by
            obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewX.1
            unfold recordOf at hcx
            cases hg' : R₁.consts.get? x with
            | none => rw [hg'] at hcx; cases hcx
            | some lc => exact ⟨lc, rfl⟩
          obtain ⟨lcx, hlcx1⟩ := hR1_x
          obtain ⟨hnrux, hlcx'⟩ := ordinaryRecordsAt_consts_top.mp hlcx1
          have hnewx' : GroupNew R R' x :=
            ⟨by obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewX.1
                unfold recordOf at hcx ⊢; rw [hlcx1] at hcx; rw [hlcx']; rw [hcx]; rfl,
             hnewX.2⟩
          have hrg : ro ∈ roleGroup g := hG.opsOwn x ro hnewx' ha hop
          exact hnrux ⟨⟨ro, hrg, ha, Or.inl (opRoles_sub_ordinaryOpRoles_top ro hop)⟩, hnewx'⟩
        refine ⟨?_, ?_, ?_⟩
        · by_contra hres
          have htrue : Ix.Kernel.reservedBasisNames.contains (.role ro) = true :=
            Bool.eq_true_of_not_eq_false hres
          obtain ⟨hpre, h6⟩ := reservedBasis_prelude_lt6_top ro htrue
          have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
            simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
          obtain ⟨ci, hf, _⟩ := hb.shape.preludeKept _ ro x (by omega) hrg hpre ha
          exact hns0 ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hk.symm⟩
        · by_contra hno
          exact hnotOp (natOpNames_sub_opRoles_top ro (Bool.eq_true_of_not_eq_false hno))
        · by_contra hdm
          exact hnotOp (natDivModNames_sub_opRoles_top ro (Bool.eq_true_of_not_eq_false hdm))
    have hEc1_rec : ∀ y cy, recordOf R₁ y = some cy → recordOf Ec y = some cy :=
      fun y cy hy => (recordOf_eq_recordAt_of_decoded hEc1.1 y).trans (hEc1.2.1 y cy hy)
    -- Case split on `fam A` and `twin A`
    cases hfa : fam A with
    | none =>
      have hOwn : ∀ x, ConstAddrOf A c x ↔ OrdinaryOwns E₀ fam A x := by
        intro x; constructor
        · intro hx; exact ⟨c, hcE, Or.inl hx⟩
        · rintro ⟨c', hc', hca | ⟨_, _, hfb, _⟩⟩
          · exact Option.some.inj (hcE.symm.trans hc') ▸ hca
          · rw [hfa] at hfb; cases hfb
      have hrefs : ∀ x, UsedRef E₀ A x →
          (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x := by
        intro x hused
        by_cases hok : NeedOk E₀ x
        · rcases hneed x (Or.inl ⟨hused, hok⟩) with hs | hown
          · exact Or.inl (find_isSome_of_storedAt hs)
          · exact Or.inr (Or.inl ((hOwn x).mpr hown))
        · exact Or.inr (Or.inr hok)
      have hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
        fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp hx))
      have hns_of_fresh : ∀ x, ConstAddrOf A c x → ¬ StoredAt t env₀ x := by
        intro x hx ⟨ci, hci, hname⟩
        have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext₀ ci hci, hname⟩
        rw [hfresh x hx] at hs; cases hs
      have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
        fun x hx => hkeyFreeOfNewFresh x (hnewConstAddr A c hnewA hc₁ x hx) (hns_of_fresh x hx)
      have hnrA : Route.blockRoute R₁ A ≠ some true := fun hrt => hG.famModeled A c hnewA hUA hc₁ hrt hfa
      cases htw : twin A with
      | none =>
        obtain ⟨rsA, rA, hclRs, hrA, hrAa, hrAc, hrAmin, hinert⟩ :=
          topRec_of_groupNew_plain_top hrun hg6 hg hcl hb hnewA hUA hc₁ hkind htw
        have hcover : ∀ env', Typing.HandedRefs t env₀ E₀ A c env' → Typing.CoverAt t env' c := by
          intro env' hhand i hi x hx hnin
          by_cases hst0 : StoredAt t env₀ x
          · obtain ⟨ci, hci, hname⟩ := hst0
            exact Option.isSome_iff_exists.mp
              (find_isSome_of_storedAt (t := t) (env := env') (x := x) ⟨ci, hhand.ext ci hci, hname⟩)
          · have hi' : i ∈ Core.BaseSeams.usedRefIdxs rA.c := by
              rw [hrAc, Assembly.usedRefIdxs_eq]; exact hi
            have hx' : rA.c.refs[i]? = some x := by
              rw [hrAc, ← Array.getElem?_toList]; exact hx
            obtain ⟨-, hbody⟩ := (hclRs rA hrA).2 i hi' x hx'
            rcases hbody with ⟨hnbX, r', hr', hr'a, hlt⟩ | hcovAt
            · have hnotOwn : ¬ ConstAddrOf A c x := by
                intro hownX
                rcases hownX with ⟨hxA, _⟩ | ⟨ms, j, m, hms, hm, hxm⟩
                · have hle : Claim.topRank rsA A ≤ r'.depth :=
                    Nat.sInf_le ⟨r', hr', hr'a.trans hxA, rfl⟩
                  omega
                · have hP : ∃ P, recordOf R₁ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A := by
                    rcases hxm with rfl | ⟨ind, k, rfl, hk, rfl⟩
                    · exact ⟨_, (hG.usedClosed₁.2 A c ms hc₁ hms j m hm).1,
                        memberProjection_isProj A j m, ownerOf_memberProjection _ A j m⟩
                    · exact ⟨_, (hG.usedClosed₁.2 A c ms hc₁ hms j (.indc ind) hm).2 ind rfl k hk,
                        constructorProjection_isProj A j k, ownerOf_constructorProjection _ A j k⟩
                  obtain ⟨P, hP₁, hPp, hPo⟩ := hP
                  have hPE : recordOf E₀ x = some P := recordOf_of_storeLe_top hle1E hP₁
                  have hr'E : recordOf E₀ x = some r'.c := hr'a ▸ topRec_recordOf_og hH r'
                  have eP : r'.c = P := Option.some.inj (hr'E.symm.trans hPE)
                  obtain ⟨r'', hr'', hr''a, hlt''⟩ := (hclRs r' hr').1 (by
                    rw [eP]
                    rcases hPp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩
                    · exact Or.inl ⟨p, h⟩
                    · exact Or.inr (Or.inl ⟨p, h⟩)
                    · exact Or.inr (Or.inr (Or.inl ⟨p, h⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨p, h⟩)))
                  rw [hr'a, eP, hPo] at hr''a
                  have hle : Claim.topRank rsA A ≤ r''.depth :=
                    Nat.sInf_le ⟨r'', hr'', hr''a, rfl⟩
                  omega
              have hokX : NeedOk E₀ x := by
                obtain ⟨cx, hcx₁⟩ := Option.isSome_iff_exists.mp
                  ((hG.usedClosed₁.1 A c hc₁).2 i hi x (by rw [← Array.getElem?_toList]; exact hx))
                have hcxE : recordOf E₀ x = some cx := recordOf_of_storeLe_top hle1E hcx₁
                have hnotM : ∀ ms, cx.info ≠ .muts ms := by
                  obtain ⟨raw, c', hh, hbl, hde, hnm⟩ := hnbX
                  have ec : c' = cx := by
                    unfold recordOf at hcxE
                    cases hget : E₀.consts.get? x with
                    | none => rw [hget] at hcxE; cases hcxE
                    | some lc =>
                      rw [hget] at hcxE; dsimp only [Option.bind] at hcxE
                      obtain ⟨hlcH, hlcB⟩ := hS.loaded.1 x lc hget
                      have eraw : raw = lc.rawBytes := hS.hashed_inj hh hlcH (hbl.trans hlcB.symm)
                      cases hdeE : Ixon.deConstantExact lc.rawBytes with
                      | error _ => simp [hdeE, Except.toOption] at hcxE
                      | ok cx' =>
                        simp only [hdeE, Except.toOption, Option.some.injEq] at hcxE
                        subst cx'
                        have hde' := Ingress.deConstant_of_deConstantExact hdeE
                        rw [← eraw, hde] at hde'
                        exact Except.ok.inj hde'
                  rw [← ec]; exact hnm
                have hnewX : GroupNew R R₁ x := by
                  refine ⟨by rw [hcx₁]; rfl, ?_⟩
                  cases hRx : recordOf R x with
                  | none => rfl
                  | some cxR =>
                    have e : cxR = cx := Option.some.inj ((recordOf_of_storeLe_top hle1 hRx).symm.trans hcx₁)
                    subst e
                    exact absurd (hb.facts.allStored x cxR hRx hnotM) hst0
                refine ⟨cx, hcxE, fun ⟨ms, hms⟩ => hnotM ms hms, hG.newInLogic x cx hnewX hcx₁, ?_⟩
                intro cb hcbE
                by_cases hprX : IsProj cx
                · obtain ⟨cb₁, hcb₁, hcaX⟩ := hG.newProjMember x cx hnewX hcx₁ hprX
                  have ecb : cb₁ = cb :=
                    Option.some.inj ((recordOf_of_storeLe_top hle1E hcb₁).symm.trans hcbE)
                  rw [← ecb]
                  have hnewB : GroupNew R R₁ (Ix.Cert.ownerOf x cx) := by
                    refine ⟨by rw [hcb₁]; rfl, ?_⟩
                    cases hRB : recordOf R (Ix.Cert.ownerOf x cx) with
                    | none => rfl
                    | some cbR =>
                      exfalso
                      have eR : cbR = cb₁ :=
                        Option.some.inj ((recordOf_of_storeLe_top hle1 hRB).symm.trans hcb₁)
                      subst eR
                      rcases hcaX with ⟨hBx, hs⟩ | ⟨ms, j, m, hms, hm, hxm⟩
                      · rw [← hBx, hnewX.2] at hRB; cases hRB
                      · obtain ⟨hmemR, hctorR⟩ := hb.shape.usedClosed.2 _ cbR ms hRB hms j m hm
                        rcases hxm with hxEq | ⟨ind, k, hind, hk, hxEq⟩
                        · rw [hxEq] at hnewX; rw [hnewX.2] at hmemR; cases hmemR
                        · have hcR := hctorR ind hind k hk
                          rw [hxEq] at hnewX; rw [hnewX.2] at hcR; cases hcR
                  exact hG.newInLogic _ cb₁ hnewB hcb₁
                · have ho : Ix.Cert.ownerOf x cx = x := by
                    unfold Ix.Cert.ownerOf
                    cases hci : cx.info with
                    | dPrj p => exact (hprX (Or.inl ⟨p, hci⟩)).elim
                    | iPrj p => exact (hprX (Or.inr (Or.inl ⟨p, hci⟩))).elim
                    | cPrj p => exact (hprX (Or.inr (Or.inr (Or.inl ⟨p, hci⟩)))).elim
                    | rPrj p => exact (hprX (Or.inr (Or.inr (Or.inr ⟨p, hci⟩)))).elim
                    | _ => rfl
                  rw [ho] at hcbE
                  have ecb : cx = cb := Option.some.inj (hcxE.symm.trans hcbE)
                  rw [← ecb]; exact hG.newInLogic x cx hnewX hcx₁
              have hused := Typing.usedRef_of_idx hcE hi hx
              rcases hhand.refs x hused with hfd | hown | hnok
              · exact Option.isSome_iff_exists.mp hfd
              · exact (hnotOwn hown).elim
              · exact (hnok hokX).elim
            · exfalso
              obtain ⟨ro, had, ⟨hw, hlt⟩ | ⟨hnone, _⟩⟩ := hcovAt
              · have hlimLe : RoleVal.groupValLimit g ≤ g := by
                  unfold RoleVal.groupValLimit
                  split
                  · omega
                  · split
                    · omega
                    · split <;> omega
                have hltG : Ix.SpecDigest.groupOf ro < g := Nat.lt_of_lt_of_le (hlt _ rfl) hlimLe
                have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
                  simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
                have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
                obtain ⟨ci, hf, _⟩ := hb.shape.kept _ ro x hltG hrg (Or.inl (Or.inl hw)) had
                exact hst0 ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
              · cases hnone
        have hstored : Decl.UsedRefsStored t env c :=
          Typing.usedRefsStored_of_cover (hcover env ⟨hext₀, hrefs, hfresh⟩) hinert
        have hchk : (∃ ms, c.info = .muts ms ∧
            ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lim) ∨
            Claim.CheckedLimAt calls bAddr t A lim := by
          have hc0 := rA.hchecked
          rw [hrAa, hrAc] at hc0
          exact hc0
        have hfinishPlain := fun (new : List (ConstantInfo .anon)) (Reg' : NativeFam .anon → Prop)
            (hnd' : (new.map (·.name)).Nodup) (hfr' : ∀ ci ∈ new, env.find? ci.name = none)
            (hextStep : EnvExt env ⟨new ++ env.consts⟩)
            (hinvReg' : UniformEnvInvReg.{u} t Reg' ⟨new ++ env.consts⟩)
            (hcomp' : NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg')
            (hnatAll' : ∀ E, RecordsFor R₁ E → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg')
            (hhk' : HashKeyed t ⟨new ++ env.consts⟩)
            (hUp' : ∀ E lim', UnitStoreHolds Ec E₀ E A c →
              Decl.UniformPrefixInv.{u} E t lim' env →
              Decl.UniformPrefixInv.{u} E t lim' ⟨new ++ env.consts⟩)
            (hreads : ∀ x, ConstAddrOf A c x →
              ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀)
            (hnames : ∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) =>
          hfinish new Reg' (ConstAddrOf A c) hOwn hnd' hfr' hextStep hinvReg' hcomp' hnatAll' hhk'
            (fun E hE1 => hUp' E (Binding.topLim g)
              (unitStoreHolds_of_recordsFor_R1_top hG.usedClosed₁ hle1E hblobs1E hst hc₁ hE1)
              (hFI.prefixTop E hE1))
            (fun x hx => by
              obtain ⟨ci, hci, ci₀, hname, hrE, hst'⟩ := hreads x hx
              obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc₁ hkind x hx
              exact ⟨ci, hci, hname,
                ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀,
                  hG.readsDownE x ci₀ hxsome hrE, hst'⟩⟩)
            hnames
            (fun ci hci => by
              rcases hnames ci hci with ⟨x, hxA, hname⟩ | haux
              · exact Or.inl ⟨A, c, x, hc₁, hxA, hname, fun y hy => by
                  obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y hy
                  exact ⟨ci', hci', hname'⟩⟩
              · exact Or.inr haux)
            (fun x hx => hnewConstAddr A c hnewA hc₁ x hx)
            (hsfPreservePlain new (nodup_append_fresh_top hnd' hinvReg.nodup hfr') hnames hfa hnrA)
        rcases hkind with ⟨d, hd⟩ | ⟨rc, hrc⟩ | ⟨ms, hms⟩
        · -- Standalone value (`defn`/`thm`/`opaque`)
          have hchkA : Claim.CheckedLimAt calls bAddr t A lim := by
            rcases hchk with ⟨ms', hms', _⟩ | hdir
            · rw [hd] at hms'; cases hms'
            · exact hdir
          have hxA : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inl ⟨d, hd⟩⟩
          obtain ⟨cn, ci₀, hname, hfreshCn, hextStep, hreads, hsto, hinvReg', hcomp', hhk', hnat', hUp'⟩ :=
            plainValue_prefixStep ht hS hst hcE hd hlog hchkA (hkeys A hxA) hstepInv hstored (hfresh A hxA)
          exact hfinishPlain [cn] Reg (List.nodup_singleton _)
            (fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfreshCn)
            hextStep hinvReg' hcomp' (fun E hE1 => hnat' E (hnatAll E hE1)) hhk' hUp'
            (fun x hx => by
              rcases hx with ⟨rfl, _⟩ | ⟨ms', _, _, hms', _, _⟩
              · exact ⟨cn, List.mem_singleton.mpr rfl, ci₀, hname, hreads, hsto⟩
              · rw [hd] at hms'; cases hms')
            (fun ci hci => by rw [List.mem_singleton.mp hci]; exact Or.inl ⟨A, hxA, hname⟩)
        · -- Standalone late recursor (`recr`)
          have hchkA : Claim.CheckedLimAt calls bAddr t A lim := by
            rcases hchk with ⟨ms', hms', _⟩ | hdir
            · rw [hrc] at hms'; cases hms'
            · exact hdir
          have hxA : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inr (Or.inl ⟨rc, hrc⟩)⟩
          have harm : Typing.RecArmRun calls t A lim :=
            Typing.recArmRun_of_limArm (recArmLimAt_of_checked_top hS hcE hrc hchkA)
          have hres : Typing.RecMajorFreshNotBasis.{u} t env₀ E₀ Ec lim A c rc :=
            Typing.recMajorFreshNotBasis_of_arm ht hS hst hcE hrc harm hinert hcover
              hb.shape.prelude (recordsFor_of_storeLe_top hle1 hEc1) (hkeys A hxA)
          obtain ⟨cn, ci₀, hname, hfreshCn, hextStep, hreads, hsto, hinvReg', hcomp', hhk', hnat', hUp'⟩ :=
            plainRecLate_prefixStep harm hcE hlog hrc ht hS hH hst hinert hcover (hkeys A hxA) hres
              hext₀ hstepInv hrefs (hfresh A hxA)
          exact hfinishPlain [cn] Reg (List.nodup_singleton _)
            (fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfreshCn)
            hextStep hinvReg' hcomp' (fun E hE1 => hnat' E (hnatAll E hE1)) hhk' hUp'
            (fun x hx => by
              rcases hx with ⟨rfl, _⟩ | ⟨ms', _, _, hms', _, _⟩
              · exact ⟨cn, List.mem_singleton.mpr rfl, ci₀, hname, hreads, hsto⟩
              · rw [hrc] at hms'; cases hms')
            (fun ci hci => by rw [List.mem_singleton.mp hci]; exact Or.inl ⟨A, hxA, hname⟩)
        · -- Mutual block (`muts ms`)
          have hchkMem : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lim := by
            rcases hchk with ⟨ms', hms', hm⟩ | hdir
            · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
              subst ems; exact hm
            · exact (Claim.checked_not_block hS hcE hms hdir).elim
          by_cases hdefs : ∀ (i : Nat) (m : Ixon.MutConst), ms[i]? = some m →
              ∃ d : Ixon.Definition, m = .defn d
          · obtain ⟨new, hnd', hfr', hextStep, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
              plainDefnBlock_prefixStep ht hS hH hst hcE hms hlog hdefs hchkMem hkeys
                hstepInv hstored hfresh
            exact hfinishPlain new Reg hnd' hfr' hextStep hinvReg' hcomp'
              (fun E hE1 => hnat' E (hnatAll E hE1)) hhk' hUp' hreads
              (fun ci hci => Or.inl (hnames ci hci))
          · by_cases hone : ∃ ind : Ixon.Inductive, ms = #[.indc ind]
            · obtain ⟨ind, rfl⟩ := hone
              have hmem0 := hG.usedClosed₁.2 A c #[.indc ind] hc₁ hms 0 (.indc ind) rfl
              have hbrec : Typing.BlockUnitRecord E₀ A c ind :=
                ⟨hcE, hms, hlog, recordOf_of_storeLe_top hle1E hmem0.1,
                 fun j hj => recordOf_of_storeLe_top hle1E (hmem0.2 ind rfl j hj)⟩
              by_cases hnat : Typing.NativeRouteAt calls A
              · obtain ⟨new, Reg', hnd', hfr', hextStep, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
                  hooks.nativeBlk ht hS hst hbrec (hchkMem 0 (by simp)) hnat hstepInv hstored
                    hfresh hkeys hcanonCov
                exact hfinishPlain new Reg' hnd' hfr' hextStep hinvReg' hcomp'
                  (fun E hE1 => hnat' E (hnatAll E hE1)) hhk' hUp' hreads hnames
              · exfalso
                have hmod : Typing.ModeledRouteAt calls A :=
                  (Typing.modeled_of_offNativeRoute hS hst hcanonCov hbrec
                    (Or.inl ⟨#[.indc ind], hms, hchkMem⟩) hnat).1
                obtain ⟨bp, r_m, h_m, h'_m, cs_m, b_m, ev_m, hsub_m, hb_m, hb_mEq⟩ :=
                  Claim.MemberCheckedLimAt.dispatch hS
                    (fun m hm => by simp at hm; exact ⟨ind, hm⟩) (hchkMem 0 (by simp))
                have hne_m : r_m ≠ .field 0 := hmod bp r_m h_m h'_m cs_m b_m ev_m hsub_m hb_m hb_mEq
                have hag := Route.block_is_modeled_agrees (E := Ec)
                  (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub_m hcol))
                  (RomBound.bounded_mono hbd hsub_m) hb_m ev_m
                have hcovM : Ingress.CanonicalHashCoverage Ec cs_m :=
                  fun bytes val hh hsz hex => hcanonCov bytes val (Core.hashed_mono hsub_m hh) hsz hex
                obtain ⟨v, hv⟩ := hag.known hcovM
                have hrv := hag.value v hv
                have hmodEc : Route.blockRoute Ec A = some true := by
                  cases v with
                  | true => rwa [hb_mEq] at hv
                  | false => exact (hne_m (hrv.trans Route.bit_false)).elim
                have hrouteR1 : Route.blockRoute R₁ A = some true :=
                  Binding.FamilyRecon.blockRoute_of_sub hEc1_rec hG.usedClosed₁
                    (by unfold Binding.FamilyFlat.Held; rw [hc₁]; rfl) true hmodEc
                exact hnrA hrouteR1
            · exfalso
              have hpos : 0 < ms.size := by
                rcases Nat.eq_zero_or_pos ms.size with hz | hp
                · exfalso; apply hdefs
                  intro i m hm; exact absurd (Array.getElem?_eq_some_iff.mp hm).1 (by omega)
                · exact hp
              obtain ⟨xk, rk, hk1, hk2, csk, hak, evk, hsubk⟩ :=
                member_zero_kinds_top hS hbd hcE hms
                  (fun m hm => recordOf_of_storeLe_top hle1E (hG.usedClosed₁.2 A c ms hc₁ hms 0 m hm).1)
                  (hchkMem 0 hpos)
              have hnotOne : ∀ ind : Ixon.Inductive, ms ≠ #[.indc ind] := fun ind h => hone ⟨ind, h⟩
              rcases Claim.check_block_member_kinds_uniform hS
                  ((hS.recordOf_eq_recordAt A).symm.trans hcE) hms hak evk hsubk with
                hallDef | hallInd | hallRec
              · exact hdefs fun i m hm => hallDef m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
              · have hsize : 2 ≤ ms.size := by
                  by_contra hlt
                  have h1 : ms.size = 1 := by omega
                  obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 := ⟨ms[0], Array.getElem?_eq_getElem hpos⟩
                  obtain ⟨ind0, rfl⟩ := hallInd m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
                  have hEq : ms = #[.indc ind0] := by
                    apply Array.ext
                    · simp [h1]
                    · intro i hi1 hi2
                      have hi0 : i = 0 := by omega
                      subst hi0
                      have hget : ms[0]? = some ms[0] := Array.getElem?_eq_getElem hpos
                      exact Option.some.inj (hget.symm.trans hm0)
                  exact hnotOne ind0 hEq
                have hrouteR1 : Route.blockRoute R₁ A = some true := by
                  unfold Route.blockRoute
                  rw [hc₁, Option.bind_some]
                  unfold Route.recordRoute
                  rw [hms]; dsimp only
                  unfold Route.mutsRoute
                  have hfilt : ms.toList.filter Core.Specs.Callees.isIndc = ms.toList := by
                    apply List.filter_eq_self.mpr
                    intro m hm
                    obtain ⟨ind, rfl⟩ := hallInd m hm
                    rfl
                  rw [hfilt]
                  cases hmsL : ms.toList with
                  | nil =>
                    have : ms.size = 0 := by rw [← Array.length_toList, hmsL]; rfl
                    omega
                  | cons m0 rest =>
                    cases rest with
                    | nil =>
                      have : ms.size = 1 := by rw [← Array.length_toList, hmsL]; rfl
                      omega
                    | cons m1 rest' => rfl
                exact hnrA hrouteR1
              · obtain ⟨B, hIndB, hcf⟩ := recBlock_checkFamilyObs_lim_top hS hH hbd hcE hms hpos
                  hallRec (hchkMem 0 hpos)
                have hRecR : OrdinaryFamRecRecord E₀ A c ms :=
                  ⟨hcE, hms, hallRec, fun i m hm =>
                    recordOf_of_storeLe_top hle1E (hG.usedClosed₁.2 A c ms hc₁ hms i m hm).1⟩
                have hTwP : GroupNew R R₁ A ∧ Unclaimed fam A ∧
                    (∃ crb' rs', OrdinaryFamRecRecord E₀ A crb' rs' ∧ rs'.size ≠ 0) ∧
                    (∃ B, IsGroupTwinOf calls bAddr t E₀ g B A) :=
                  ⟨hnewA, hUA, ⟨c, ms, hRecR, by omega⟩, ⟨B, hIndB, hcf⟩⟩
                have hsome : twin A = some (Classical.choose hTwP.2.2.2) := by
                  dsimp only [twin, ordinaryGroupTwin]; exact dite_eq_left hTwP
                exact nomatch htw.symm.trans hsome
      | some B =>
        obtain ⟨hIndB, hcf⟩ := hSF.twinCall A B htw
        cases hfb : fam B with
        | some rb =>
          obtain ⟨crb, rs, hRrb, hcrb₁, -⟩ := hG.famRecord B rb hfb
          have hcrbE : recordOf E₀ rb = some crb := recordOf_of_storeLe_top hle1E hcrb₁
          have hcrbEc : recordOf Ec rb = some crb :=
            (recordOf_eq_recordAt_of_decoded hst.decoded rb).trans (hst.runRecord rb crb hcrbE)
          have hrbSt : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true := by
            intro x hx
            rcases hneed x (Or.inr (Or.inr ⟨B, rb, crb, htw, hfb, hcrbE, hx⟩)) with hs | hown
            · exact find_isSome_of_storedAt hs
            · exfalso
              have hcaA : ConstAddrOf A c x := (hOwn x).mpr hown
              have hEq : A = rb := group_constAddr_inj_top hG.usedClosed₁ hc₁ hcrb₁ hcaA hx
              rcases hG.twinBlock A B htw with ⟨rb', hfb', hne, _⟩ | hnone
              · exact hne (hEq.trans (Option.some.inj (hfb.symm.trans hfb')))
              · exact nomatch hfb.symm.trans hnone
          obtain ⟨new, hnd', hfr', hextStep, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
            ordinaryTwinPrefixStep_of_slots hooks.twinSlots ht hbd hobs hS hH hst hIndB hcf hcE hlog
              hcrbEc hstepInv hrefs hrbSt hfresh hkeys
          exact hfinish new Reg (ConstAddrOf A c) hOwn hnd' hfr' hextStep hinvReg' hcomp'
            (fun E hE1 => hnat' E (hnatAll E hE1)) hhk'
            (fun E hE1 => hUp' E (Binding.topLim g)
              (unitStoreHolds_of_recordsFor_R1_top hG.usedClosed₁ hle1E hblobs1E hst hc₁ hE1)
              (hFI.prefixTop E hE1))
            (fun x hx => by
              obtain ⟨ci, hci, ci₀, hname, hrE, hst'⟩ := hreads x hx
              obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc₁ hkind x hx
              exact ⟨ci, hci, hname,
                ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀,
                  hG.readsDownE x ci₀ hxsome hrE, hst'⟩⟩)
            hnames
            (fun ci hci => by
              rcases hnames ci hci with ⟨x, hxA, hname⟩ | haux
              · exact Or.inl ⟨A, c, x, hc₁, hxA, hname, fun y hy => by
                  obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y hy
                  exact ⟨ci', hci', hname'⟩⟩
              · exact Or.inr haux)
            (fun x hx => hnewConstAddr A c hnewA hc₁ x hx)
            (hsfPreservePlain new (nodup_append_fresh_top hnd' hinvReg.nodup hfr') hnames hfa hnrA)
        | none =>
          obtain ⟨cb, msB, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, _, hrec0, _, _, _, _, _, _, _, _, hu0⟩ :=
            checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
          have hR₁_p0 : recordOf R₁ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) := by
            obtain ⟨c', i, hc', hi, hget⟩ := hu0
            have e : c = c' := Option.some.inj (hcE.symm.trans hc')
            subst e
            obtain ⟨cp₁, hcp₁⟩ := Option.isSome_iff_exists.mp
              ((hG.usedClosed₁.1 A c hc₁).2 i hi (Core.iprjAddr B 0) hget)
            have e2 := Option.some.inj ((recordOf_of_storeLe_top hle1E hcp₁).symm.trans hrec0)
            rw [← e2]; exact hcp₁
          have hR₁B : recordOf R₁ B = some cb := by
            obtain ⟨cb₁, hcb₁⟩ := Option.isSome_iff_exists.mp
              (hG.usedClosed₁.1 (Core.iprjAddr B 0) (memberProjection B 0 (.indc ind₀)) hR₁_p0).1
            have ho : Ix.Cert.ownerOf (Core.iprjAddr B 0) (memberProjection B 0 (.indc ind₀)) = B := rfl
            rw [ho] at hcb₁
            have e : cb₁ = cb := Option.some.inj ((recordOf_of_storeLe_top hle1E hcb₁).symm.trans hcbE)
            rw [← e]; exact hcb₁
          have hrouteEc : Route.blockRoute Ec B = some true := by
            have hcf' := hcf
            obtain ⟨rc_cf, blk_cf, recBlk_cf, _, h_cf, _, _, own_cf, _, _,
              _, hown_cf, hownEq, _, _, hcfMem, _, _, _⟩ := hcf'
            obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
              hfamMod rc_cf blk_cf recBlk_cf h_cf own_cf hcfMem hown_cf
            have hag := Route.block_is_modeled_agrees (E := Ec)
              (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub_mod hcol))
              (RomBound.bounded_mono hbd hsub_mod) hb_mod ev_mod
            have hcovMod : Ingress.CanonicalHashCoverage Ec cs_mod :=
              fun bytes val hh hsz hex => hcanonCov bytes val (Core.hashed_mono hsub_mod hh) hsz hex
            obtain ⟨v, hv⟩ := hag.known hcovMod
            have hrv := hag.value v hv
            cases v with
            | true => rwa [hownEq] at hv
            | false => exact (hne_mod (hrv.trans Route.bit_false)).elim
          have hrouteR1 : Route.blockRoute R₁ B = some true :=
            Binding.FamilyRecon.blockRoute_of_sub hEc1_rec hG.usedClosed₁
              (by unfold Binding.FamilyFlat.Held; rw [hR₁B]; rfl) true hrouteEc
          have hRB : recordOf R B = some cb := by
            cases hRB' : recordOf R B with
            | some cbR =>
              exact congrArg some (Option.some.inj ((recordOf_of_storeLe_top hle1 hRB').symm.trans hR₁B))
            | none =>
              exfalso
              have hnewB : GroupNew R R₁ B := ⟨by rw [hR₁B]; rfl, hRB'⟩
              by_cases hUB : Unclaimed fam B
              · exact hG.famModeled B cb hnewB hUB hR₁B hrouteR1 hfb
              · have hclB : ∃ B', fam B' = some B := by
                  by_contra h; exact hUB (fun B' hB' => h ⟨B', hB'⟩)
                obtain ⟨B', hB'⟩ := hclB
                obtain ⟨crb', rs', hR', hcrb'₁, -⟩ := hG.famRecord B' B hB'
                have e : cb = crb' := Option.some.inj (hR₁B.symm.trans hcrb'₁)
                subst e
                exact blockRoute_ne_true_of_recrs_top hcrb'₁ hR'.muts hR'.recs hrouteR1
          have hrouteR : Route.blockRoute R B = some true :=
            Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe_top hle1)
              hb.shape.usedClosed (by unfold Binding.FamilyFlat.Held; rw [hRB]; rfl) true hrouteR1
          have hBstored : ∀ x, ConstAddrOf B cb x → StoredAt t env₀ x := by
            intro x hx
            rcases hx with ⟨_, hs⟩ | ⟨ms', i, m, hms', hm, hxm⟩
            · exact (standalone_not_block hs ⟨msB, hmsB⟩).elim
            · rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
              · have hP := (hb.shape.usedClosed.2 B cb ms' hRB hms' i m hm).1
                exact hb.facts.allStored _ _ hP (fun ms'' h =>
                  proj_not_block (memberProjection_isProj B i m) ⟨ms'', h⟩)
              · have hP := (hb.shape.usedClosed.2 B cb ms' hRB hms' i (.indc ind) hm).2 ind rfl j hj
                exact hb.facts.allStored _ _ hP (fun ms'' h =>
                  proj_not_block (constructorProjection_isProj B i j) ⟨ms'', h⟩)
          obtain ⟨new, hnd', hfr', hextStep, hinvReg', hcomp', hhk', hreads, hnames, hnat', hUp'⟩ :=
            ordinaryTwinStoredPrefixStep_of_slots hooks.twinSlots ht hbd hobs hS hH hst
              hb.facts
              ⟨fun y c1 c2 h1 h2 => Option.some.inj (h1.symm.trans (recordOf_of_storeLe_top hle1E (recordOf_of_storeLe_top hle1 h2))),
               fun y b1 b2 h1 h2 => Option.some.inj (h1.symm.trans (hle1E.2 y b2 (hle1.2 y b2 h2)))⟩
              hRB hrouteR hBstored hIndB hcf hcE hlog hext₀ hstepInv hrefs hfresh hkeys
              (recordsFor_of_storeLe_top hle1 hEc1)
          exact hfinish new Reg (ConstAddrOf A c) hOwn hnd' hfr' hextStep hinvReg' hcomp'
            (fun E hE1 => hnat' E (hnatAll E hE1)) hhk'
            (fun E hE1 => hUp' E (Binding.topLim g)
              (unitStoreHolds_of_recordsFor_R1_top hG.usedClosed₁ hle1E hblobs1E hst hc₁ hE1)
              (hFI.prefixTop E hE1))
            (fun x hx => by
              obtain ⟨ci, hci, ci₀, hname, hrE, hst'⟩ := hreads x hx
              obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc₁ hkind x hx
              exact ⟨ci, hci, hname,
                ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀,
                  hG.readsDownE x ci₀ hxsome hrE, hst'⟩⟩)
            hnames
            (fun ci hci => by
              rcases hnames ci hci with ⟨x, hxA, hname⟩ | haux
              · exact Or.inl ⟨A, c, x, hc₁, hxA, hname, fun y hy => by
                  obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y hy
                  exact ⟨ci', hci', hname'⟩⟩
              · exact Or.inr haux)
            (fun x hx => hnewConstAddr A c hnewA hc₁ x hx)
            (hsfPreservePlain new (nodup_append_fresh_top hnd' hinvReg.nodup hfr') hnames hfa hnrA)
    | some rb =>
      obtain ⟨crb, rs, hR, hcrb₁, hnewRb⟩ := hG.famRecord A rb hfa
      have hcrbE : recordOf E₀ rb = some crb := recordOf_of_storeLe_top hle1E hcrb₁
      have hOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ↔ OrdinaryOwns E₀ fam A x := by
        intro x; constructor
        · rintro (h | h)
          · exact ⟨c, hcE, Or.inl h⟩
          · exact ⟨c, hcE, Or.inr ⟨rb, crb, hfa, hcrbE, h⟩⟩
        · rintro ⟨c', hc', hca | ⟨rb', crb', hfb', hcrb', hrx⟩⟩
          · exact Or.inl (Option.some.inj (hcE.symm.trans hc') ▸ hca)
          · have e1 : rb = rb' := Option.some.inj (hfa.symm.trans hfb')
            subst e1
            exact Or.inr (Option.some.inj (hcrbE.symm.trans hcrb') ▸ hrx)
      have hnewOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) → GroupNew R R₁ x := by
        rintro x (hxA | hxRb)
        · exact hnewConstAddr A c hnewA hc₁ x hxA
        · exact hnewConstAddr rb crb hnewRb hcrb₁ x hxRb
      have hrefsBoth : ∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
          (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
            ¬ NeedOk E₀ x := by
        intro x hux
        by_cases hok : NeedOk E₀ x
        · have hndX : OrdinaryNeeds E₀ fam twin A x := by
            rcases hux with huA | huRb
            · exact Or.inl ⟨huA, hok⟩
            · exact Or.inr (Or.inl ⟨rb, hfa, huRb, hok⟩)
          rcases hneed x hndX with hs | hown
          · exact Or.inl (find_isSome_of_storedAt hs)
          · rcases (hOwn x).mpr hown with h1 | h2
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr hok))
      have hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
        fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inl hx)))
      have hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none :=
        fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inr hx)))
      have hkeysA : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) := fun x hx =>
        hkeyFreeOfNewFresh x (hnewConstAddr A c hnewA hc₁ x hx) fun ⟨ci, hci, hname⟩ => by
          have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext₀ ci hci, hname⟩
          rw [hfreshA x hx] at hs; cases hs
      have hkeysRb : ∀ x, ConstAddrOf rb crb x → Decl.KeyFree (keyOf t x) := fun x hx =>
        hkeyFreeOfNewFresh x (hnewConstAddr rb crb hnewRb hcrb₁ x hx) fun ⟨ci, hci, hname⟩ => by
          have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext₀ ci hci, hname⟩
          rw [hfreshRb x hx] at hs; cases hs
      have hgate : OrdinaryGateAt calls t E₀ A rb := hSF.famGate A rb hfa
      have hcf : CheckFamilyCallAt calls bAddr t E₀ lim A rb :=
        checkFamilyCallAt_of_ordinaryFamCallAt_top hH (hSF.famCall A rb hfa)
      obtain ⟨new, block, nP, hnd', hfr', hnaB, hpinB, hrunB, hreads, hnames, hfamData, hUpAll⟩ :=
        hooks.famStep ht hbd hobs hfamMod hS hH hst hcanonCov hgate hR hcf hcE hlog hkind
          hstepInv hrefsBoth hfreshA hfreshRb hkeysA hkeysRb
      have hextStep : EnvExt env ⟨new ++ env.consts⟩ := blockRouteJ_envExt hrunB
      have hnd₂ : ((new ++ env.consts).map (·.name)).Nodup :=
        nodup_append_fresh_top hnd' hinvReg.nodup hfr'
      have hinvReg' : UniformEnvInvReg.{u} t Reg ⟨new ++ env.consts⟩ :=
        uniformEnvInvReg_of_blockRoute hinvReg hnaB hpinB hrunB hnd₂
      have hcomp' : NativeCapsRegComplete ⟨new ++ env.consts⟩ Reg :=
        hcomp.of_blockRouteJ hrunB
      have hhk' : HashKeyed t ⟨new ++ env.consts⟩ :=
        hashKeyed_append ht hFI.hashKeyed fun ci hci => by
          rcases hnames ci hci with ⟨x, hxA | hxRb, hnm⟩ | ⟨k, s', haux⟩
          · obtain ⟨_, _, ci₀, _, ⟨cx, hcx, _⟩, _⟩ := hreads x (Or.inl hxA)
            exact Or.inl ⟨x, hnm, address_size_of_record hS hcx⟩
          · obtain ⟨_, _, ci₀, _, ⟨cx, hcx, _⟩, _⟩ := hreads x (Or.inr hxRb)
            exact Or.inl ⟨x, hnm, address_size_of_record hS hcx⟩
          · exact Or.inr (Or.inr ⟨k, s', haux⟩)
      have hrouteEcA : Route.blockRoute Ec A = some true := by
        have hcf' := hcf
        obtain ⟨rc_cf, blk_cf, recBlk_cf, _, h_cf, _, _, own_cf, _, _,
          _, hown_cf, hownEq, _, _, hcfMem, _, _, _⟩ := hcf'
        obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
          hfamMod rc_cf blk_cf recBlk_cf h_cf own_cf hcfMem hown_cf
        have hag := Route.block_is_modeled_agrees (E := Ec)
          (fun hcol => (hst.good env lim).1 (Core.collision_mono hsub_mod hcol))
          (RomBound.bounded_mono hbd hsub_mod) hb_mod ev_mod
        have hcovMod : Ingress.CanonicalHashCoverage Ec cs_mod :=
          fun bytes val hh hsz hex => hcanonCov bytes val (Core.hashed_mono hsub_mod hh) hsz hex
        obtain ⟨v, hv⟩ := hag.known hcovMod
        have hrv := hag.value v hv
        cases v with
        | true => rwa [hownEq] at hv
        | false => exact (hne_mod (hrv.trans Route.bit_false)).elim
      have hrouteR1A : Route.blockRoute R₁ A = some true :=
        Binding.FamilyRecon.blockRoute_of_sub hEc1_rec hG.usedClosed₁
          (by unfold Binding.FamilyFlat.Held; rw [hc₁]; rfl) true hrouteEcA
      have hnatAll' : ∀ E, RecordsFor R₁ E → UniformNativeReg t E ⟨new ++ env.consts⟩ Reg := by
        intro E hE1
        have hrouteEA : Route.blockRoute E A = some true :=
          Binding.FamilyRecon.blockRoute_grow
            (fun y cy hy => (recordOf_eq_recordAt_of_decoded hE1.1 y).trans (hE1.2.1 y cy hy))
            true hrouteR1A
        have hA_notNative : ¬ Typing.NativeAt E A := by
          intro ⟨bq, h1, h1', cs1, bb, ev1, hnc1, hbd1, hbb, hbbEq⟩
          have hag1 := Route.block_is_modeled_agrees (E := E) hnc1 hbd1 hbb ev1
          rw [hbbEq] at hag1
          have hrv1 := hag1.value true hrouteEA
          exact absurd (Aiur.Value.field.inj (hrv1.trans Route.bit_true)) (by decide)
        exact uniformNativeReg_of_familyStep ht hR hcE
          (fun ms hms i m hm =>
            ⟨recordOf_of_storeLe_top hle1E (hG.usedClosed₁.2 A c ms hc₁ hms i m hm).1,
             fun ind j hmj hj => recordOf_of_storeLe_top hle1E
               ((hG.usedClosed₁.2 A c ms hc₁ hms i m hm).2 ind hmj j hj)⟩)
          hA_notNative (famStoreHolds_of_recordsFor_R1_top hG.usedClosed₁ hle1E hblobs1E hc₁ hcrb₁ hE1)
          (hnatAll E hE1) hrunB hnames
      obtain ⟨msA, rsA, esA, offA, hfamA, hrfA, hbdA, hformA, hrecsA⟩ :=
        hfamData R₁ hG.usedClosed₁ hle1E hc₁ hcrb₁ hblobs1E
      have hsf' : ∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf' := by
        obtain ⟨famOf, hsf⟩ := hFI.base.storedFams
        let famOf' : _root_.Address → Option _root_.Address := fun X => if X = A then some rb else famOf X
        refine ⟨famOf', ?_⟩
        constructor
        · intro B cb hB hroute hstB
          by_cases hBA : B = A
          · exact ⟨rb, by simp [famOf', hBA]⟩
          · have hBrb : B ≠ rb := by
              rintro rfl
              have e : cb = crb := Option.some.inj (hB.symm.trans hcrb₁)
              subst e
              exact blockRoute_ne_true_of_recrs_top hcrb₁ hR.muts hR.recs hroute
            have hstOld : ∀ x, ConstAddrOf B cb x → StoredAt t env x := by
              intro x hx
              obtain ⟨ci, hci, hname⟩ := hstB x hx
              rcases List.mem_append.mp hci with hnew | hold
              · rcases hnames ci hnew with ⟨x', hxA | hxRb, hnm'⟩ | ⟨k, s, haux⟩
                · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
                  subst e
                  exact absurd (group_constAddr_inj_top hG.usedClosed₁ hB hc₁ hx hxA) hBA
                · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
                  subst e
                  exact absurd (group_constAddr_inj_top hG.usedClosed₁ hB hcrb₁ hx hxRb) hBrb
                · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s)
              · exact ⟨ci, hold, hname⟩
            obtain ⟨rb', hrb'⟩ := hsf.selected B cb hB hroute hstOld
            exact ⟨rb', by simp [famOf', hBA, hrb']⟩
        · intro B rb' hfb'
          by_cases hBA : B = A
          · subst hBA
            simp only [famOf', ↓reduceIte] at hfb'
            have e : rb = rb' := Option.some.inj hfb'
            subst e
            exact ⟨c, msA, crb, rsA, esA.map Binding.FamilyFlat.FlatEntry.addr, hfamA⟩
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            exact hsf.family B rb' hfb'
        · intro B rb' cb hfb' hB x hx
          by_cases hBA : B = A
          · subst hBA
            have e : cb = c := Option.some.inj (hB.symm.trans hc₁)
            subst e
            obtain ⟨ci, hci, _, hnm, -, -⟩ := hreads x (Or.inl hx)
            exact ⟨ci, List.mem_append_left _ hci, hnm⟩
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            obtain ⟨ci, hci, hnm⟩ := hsf.blockStored B rb' cb hfb' hB x hx
            exact ⟨ci, List.mem_append_right _ hci, hnm⟩
        · intro B rb' crb' hfb' hrb' x hx
          by_cases hBA : B = A
          · subst hBA
            simp only [famOf', ↓reduceIte] at hfb'
            have e1 : rb = rb' := Option.some.inj hfb'
            subst e1
            have e2 : crb' = crb := Option.some.inj (hrb'.symm.trans hcrb₁)
            subst e2
            obtain ⟨ci, hci, _, hnm, -, -⟩ := hreads x (Or.inr hx)
            exact ⟨ci, List.mem_append_left _ hci, hnm⟩
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            obtain ⟨ci, hci, hnm⟩ := hsf.recStored B rb' crb' hfb' hrb' x hx
            exact ⟨ci, List.mem_append_right _ hci, hnm⟩
        · intro B rb' hfb'
          by_cases hBA : B = A
          · subst hBA
            simp only [famOf', ↓reduceIte] at hfb'
            have e : rb = rb' := Option.some.inj hfb'
            subst e
            exact ⟨c, crb, msA, rsA, esA, offA, hfamA, hrfA, hbdA⟩
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            exact hsf.flat B rb' hfb'
        · intro B rb' hfb'
          by_cases hBA : B = A
          · subst hBA
            simp only [famOf', ↓reduceIte] at hfb'
            have e : rb = rb' := Option.some.inj hfb'
            subst e
            exact hformA
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            exact hsf.form B rb' hfb'
        · intro B rb' cb crb' hfb' hB hrb'
          by_cases hBA : B = A
          · subst hBA
            simp only [famOf', ↓reduceIte] at hfb'
            have e1 : rb = rb' := Option.some.inj hfb'
            subst e1
            have e2 : cb = c := Option.some.inj (hB.symm.trans hc₁)
            have e3 : crb' = crb := Option.some.inj (hrb'.symm.trans hcrb₁)
            subst e2; subst e3
            exact hrecsA
          · simp only [famOf', hBA, ↓reduceIte] at hfb'
            exact storedOrdinaryFamilyRecs_mono_top ⟨fun _ _ h => h, fun _ _ h => h⟩
              (fun _ h => List.mem_append_right _ h) hnd₂
              (hsf.recs B rb' cb crb' hfb' hB hrb')
      have hkindRb : UnitKind crb := Or.inr (Or.inr ⟨rs, hR.muts⟩)
      exact hfinish new Reg (fun x => ConstAddrOf A c x ∨ ConstAddrOf rb crb x) hOwn hnd' hfr'
        hextStep hinvReg' hcomp' hnatAll' hhk'
        (fun E hE1 => hUpAll E (Binding.topLim g)
          (famStoreHolds_of_recordsFor_R1_top hG.usedClosed₁ hle1E hblobs1E hc₁ hcrb₁ hE1)
          (hFI.prefixTop E hE1))
        (fun x hx => by
          obtain ⟨ci, hci, ci₀, hname, hrE, hst'⟩ := hreads x hx
          rcases hx with hxA | hxRb
          · obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc₁ hkind x hxA
            exact ⟨ci, hci, hname,
              ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀,
                hG.readsDownE x ci₀ hxsome hrE, hst'⟩⟩
          · obtain ⟨hxsome, hnax⟩ := hnaxOf rb crb hcrb₁ hkindRb x hxRb
            exact ⟨ci, hci, hname,
              ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀,
                hG.readsDownE x ci₀ hxsome hrE, hst'⟩⟩)
        hnames
        (fun ci hci => by
          rcases hnames ci hci with ⟨x, hxA | hxRb, hname⟩ | haux
          · exact Or.inl ⟨A, c, x, hc₁, hxA, hname, fun y hy => by
              obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y (Or.inl hy)
              exact ⟨ci', hci', hname'⟩⟩
          · exact Or.inl ⟨rb, crb, x, hcrb₁, hxRb, hname, fun y hy => by
              obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y (Or.inr hy)
              exact ⟨ci', hci', hname'⟩⟩
          · exact Or.inr haux)
        hnewOwn hsf'
  -- Run the fold and extract `ClosureFoldResult` + prefix fields
  obtain ⟨env₁, hFI, hext₁, hdone, -⟩ :=
    (ordinaryGroupPrefixFold.{u} t E₀ R₁ g rank fam twin env₀).run h₀
      hOwnsApart hFreshAt hNeedsEarlier hSteps
  have hkeptOfNewNonBlock : ∀ a c, GroupNew R R₁ a → recordOf R₁ a = some c →
      (∀ ms, c.info ≠ .muts ms) →
      ∃ ci, env₁.find? (keyOf t a) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci) := by
    intro a c hnewa hca hnm
    by_cases hst0 : StoredAt t env₀ a
    · obtain ⟨ci, hci, hname⟩ := hst0
      have hmemC : ci ∈ (claimedEnv env₀).consts := by
        rw [hb.facts.envInv.clean.claimed]; exact hci
      have hf₁ : env₁.find? (keyOf t a) = some ci := by
        rw [← hname]; exact Typing.find_of_mem_nodup hFI.base.inv.nodup (hext₁ ci hci)
      rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
      · exact absurd hname.symm (keyOf_nonAux t a tbl.structName .projTable)
      · exact ⟨ci, hf₁, Or.inl hpin⟩
      · rcases hk with ⟨haxK, ci₀, hr, hstA⟩
        have hstNm : ci.name = ci₀.name := by
          cases ci <;> cases ci₀ <;> first | exact hstA.2.elim | exact hstA.1.1
        have e : a = a' :=
          Assembly.keyOf_injective ht
            (hname.symm.trans (hstNm.trans (Typing.readsIn_name hr)))
        subst e
        exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe_top hle1 ⟨haxK, ci₀, hr, hstA⟩)⟩
    · have hunitOfNew : ∀ D cd, GroupNew R R₁ D → recordOf R₁ D = some cd →
          UnitKind cd → ConstAddrOf D cd a →
          ∃ ci, env₁.find? (keyOf t a) = some ci ∧
            KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci := by
        intro D cd hnewD hcd hkd hcaD
        rcases Classical.em (∃ B, fam B = some D) with ⟨B, hB⟩ | hnc
        · obtain ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩ := hG.famNew B D hB
          have hBin : B ∈ us := (hus B).mpr ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩
          have hown : OrdinaryOwns E₀ fam B a :=
            ⟨cB, recordOf_of_storeLe_top hle1E hcB, Or.inr ⟨D, cd, hB, recordOf_of_storeLe_top hle1E hcd, hcaD⟩⟩
          obtain ⟨ci, hci, hname, hk⟩ := (hdone B hBin).2 a hown
          have hf := Typing.find_of_mem_nodup hFI.base.inv.nodup hci
          rw [hname] at hf
          exact ⟨ci, hf, hk⟩
        · have hU : Unclaimed fam D := fun B hB => hnc ⟨B, hB⟩
          have hDin : D ∈ us :=
            (hus D).mpr ⟨hnewD, hU, cd, hcd, hG.newInLogic D cd hnewD hcd, hkd, a, hcaD, hst0⟩
          have hown : OrdinaryOwns E₀ fam D a := ⟨cd, recordOf_of_storeLe_top hle1E hcd, Or.inl hcaD⟩
          obtain ⟨ci, hci, hname, hk⟩ := (hdone D hDin).2 a hown
          have hf := Typing.find_of_mem_nodup hFI.base.inv.nodup hci
          rw [hname] at hf
          exact ⟨ci, hf, hk⟩
      rcases Typing.kind_cases c with hsa | hpr | ⟨ms, hms⟩
      · have hkd : UnitKind c := by
          rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ax, h⟩ | ⟨q, h⟩
          · exact Or.inl ⟨d, h⟩
          · exact Or.inr (Or.inl ⟨rc, h⟩)
          · exact (hG.newNotAxiom a c ax hnewa hca h).elim
          · exact (hG.newNotQuot a c q hnewa hca h).elim
        obtain ⟨ci, hf, hk⟩ := hunitOfNew a c hnewa hca hkd (Or.inl ⟨rfl, hsa⟩)
        exact ⟨ci, hf, Or.inr hk⟩
      · obtain ⟨cb, hcb, hconst⟩ := hG.newProjMember a c hnewa hca hpr
        set B := Ix.Cert.ownerOf a c
        have hblock : IsBlock cb := by
          rcases hconst with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
          · rw [← hBa, hca] at hcb
            exact (standalone_not_proj (Option.some.inj hcb ▸ hsb) hpr).elim
          · exact ⟨ms, hms⟩
        have hnewB : GroupNew R R₁ B := by
          refine ⟨by rw [hcb]; rfl, ?_⟩
          cases hRB : recordOf R B with
          | none => rfl
          | some cbR =>
            exfalso
            have e : cbR = cb := Option.some.inj ((recordOf_of_storeLe_top hle1 hRB).symm.trans hcb)
            subst e
            rcases hconst with ⟨hBa, _⟩ | ⟨ms, i, m, hms, hm, hxm⟩
            · rw [← hBa, hnewa.2] at hRB; cases hRB
            · obtain ⟨hmemR, hctorR⟩ := hb.shape.usedClosed.2 B cbR ms hRB hms i m hm
              rcases hxm with haEq | ⟨ind, j, hind, hj, haEq⟩
              · rw [haEq] at hnewa; rw [hnewa.2] at hmemR; cases hmemR
              · have hcR := hctorR ind hind j hj
                rw [haEq] at hnewa; rw [hnewa.2] at hcR; cases hcR
        obtain ⟨ci, hf, hk⟩ := hunitOfNew B cb hnewB hcb (Or.inr (Or.inr hblock)) hconst
        exact ⟨ci, hf, Or.inr hk⟩
      · exact (hnm ms hms).elim
  refine ⟨env₁,
    ⟨hext₁, hFI.base.inv, hFI.base.prov, ?_, hFI.base.whole, hFI.base.opsAdmitted,
      hFI.base.storedFams, ?_, ?_⟩,
    hFI.ext₀, hFI.reg, hFI.hashKeyed, hFI.prefixTop⟩
  · intro a ⟨ci₀, hr₁⟩
    obtain ⟨c, hca, hinfo⟩ := hr₁
    cases hRa : recordOf R a with
    | some cR =>
      have hrR : Reads t R a ci₀ := hG.readsDownR a ci₀ (by rw [hRa]; rfl) ⟨c, hca, hinfo⟩
      obtain ⟨ci, hf, hpin | ⟨ci₀', hrR', hst'⟩⟩ := hb.shape.reading.stored a ⟨ci₀, hrR⟩
      · exact ⟨ci, hFI.ext₀.find hf, Or.inl hpin⟩
      · exact ⟨ci, hFI.ext₀.find hf,
          Or.inr ⟨ci₀', readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle1)
            (fun _ _ => hle1.2 _ _) hrR', hst'⟩⟩
    | none =>
      have hnm : ∀ ms, c.info ≠ .muts ms := by
        intro ms hms; rw [hms] at hinfo; exact hinfo
      obtain ⟨ci, hf, hpin | hk⟩ := hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm
      · exact ⟨ci, hf, Or.inl hpin⟩
      · exact ⟨ci, hf, Or.inr hk.2⟩
  · intro a c hca hnm
    cases hRa : recordOf R a with
    | some cR =>
      have e : cR = c := Option.some.inj ((recordOf_of_storeLe_top hle1 hRa).symm.trans hca)
      subst e
      obtain ⟨ci, hci, hname⟩ := hb.facts.allStored a cR hRa hnm
      exact ⟨ci, hext₁ ci hci, hname⟩
    | none =>
      obtain ⟨ci, hf, -⟩ := hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm
      exact ⟨ci, Env.find?_mem hf, Env.find?_name hf⟩
  · intro r hr hkp hnotru a ha
    have hkey : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
    obtain ⟨c, hca, hnm, -, hstoredIfOld⟩ := hG.keptInClosure r hr hkp hnotru a ha
    rw [← hkey]
    cases hRa : recordOf R a with
    | some cR =>
      obtain ⟨ci, hci, hname⟩ := hstoredIfOld (by rw [hRa]; rfl)
      have hmemC : ci ∈ (claimedEnv env₀).consts := by
        rw [hb.facts.envInv.clean.claimed]; exact hci
      have hf₁ : env₁.find? (keyOf t a) = some ci := by
        rw [← hname]; exact Typing.find_of_mem_nodup hFI.base.inv.nodup (hext₁ ci hci)
      rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
      · exact absurd hname.symm (keyOf_nonAux t a tbl.structName .projTable)
      · exact ⟨ci, hf₁, Or.inl hpin⟩
      · rcases hk with ⟨haxK, ci₀, hr', hstA⟩
        have hstNm : ci.name = ci₀.name := by
          cases ci <;> cases ci₀ <;> first | exact hstA.2.elim | exact hstA.1.1
        have e : a = a' :=
          Assembly.keyOf_injective ht
            (hname.symm.trans (hstNm.trans (Typing.readsIn_name hr')))
        subst e
        exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe_top hle1 ⟨haxK, ci₀, hr', hstA⟩)⟩
    | none =>
      exact hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm

/-! ### Section 5C: Prefix-Threaded Binding Group Step (`6..79`) and Top-Level Binding Exports -/

set_option maxRecDepth 100000 in
private theorem groupNeeded_lt_all_top :
    (List.range 80).all (fun g =>
      (groupNeeded g).all (fun r => decide (Ix.SpecDigest.groupOf r < g))) = true := by
  decide +kernel

private theorem groupNeeded_lt_g_top {g : Nat} (hg : g < 80) {r : Ix.Kernel.Role}
    (hr : r ∈ groupNeeded g) : Ix.SpecDigest.groupOf r < g := by
  have h1 := List.all_eq_true.mp groupNeeded_lt_all_top g (List.mem_range.mpr hg)
  exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)

set_option maxRecDepth 100000 in
private theorem roleUnit_group_singleton_all_top :
    (List.range 80).all (fun g =>
      (roleGroup g).all (fun r =>
        !(r ∈ ordinaryOpRoles || r ∈ standardAxioms) || (roleGroup g == [r]))) = true := by
  decide +kernel

private theorem roleUnit_group_singleton_top {g : Nat} (hg : g < 80) {r : Ix.Kernel.Role}
    (hr : r ∈ roleGroup g) (hru : r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) :
    roleGroup g = [r] := by
  have h1 := List.all_eq_true.mp roleUnit_group_singleton_all_top g (List.mem_range.mpr hg)
  have h2 := List.all_eq_true.mp h1 r hr
  have hdisj : (r ∈ ordinaryOpRoles || r ∈ standardAxioms) = true := by
    rcases hru with h | h <;> simp [h]
  simp only [hdisj, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact h2

private theorem standardAxioms_subset_axiomRoles_top {r : Ix.Kernel.Role}
    (h : r ∈ standardAxioms) : r ∈ axiomRoles := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact List.mem_cons_self
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases h2

private theorem standardAxioms_disjoint_opRoles_top {r : Ix.Kernel.Role}
    (hs : r ∈ standardAxioms) (ho : r ∈ RoleOps.opRoles) : False := by
  rcases List.mem_cons.mp hs with rfl | hs'
  · simp [RoleOps.opRoles] at ho
  · rcases List.mem_cons.mp hs' with rfl | hs''
    · simp [RoleOps.opRoles] at ho
    · cases hs''

private theorem alreadyStored_kept_or_prelude_top :
    ∀ r : Ix.Kernel.Role,
      ((r ∈ standardAxioms ∨ RoleVal.isQuotRole r = true) →
        keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) ∧
      (RoleVal.anchorWalked r = true →
        keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles ∨ 6 ≤ Ix.SpecDigest.groupOf r) ∧
      (RoleVal.roleSpecKindNat r = 2 → IxVM.Consistency.walkedRole r = true) := by
  intro r; unfold keptRole IxVM.Consistency.modelRead; cases r <;> decide

private theorem stdAxiomNeeds_lt_group_top :
    ∀ r ∈ standardAxioms, ∀ r' ∈ stdAxiomNeeds r,
      Ix.SpecDigest.groupOf r' < Ix.SpecDigest.groupOf r ∧
      (keptRole r' ∨ r' ∈ IxVM.Consistency.preludeRoles) := by
  unfold keptRole IxVM.Consistency.modelRead; decide

private theorem storedAs_name_top {ci ci₀ : ConstantInfo .anon} (h : StoredAs ci ci₀) :
    ci.name = ci₀.name := by
  cases ci <;> cases ci₀ <;> first | exact h.2.elim | exact h.1.1

private theorem natAdd_mem_opRoles_top : Ix.Kernel.Role.natAdd ∈ RoleOps.opRoles := by
  decide

private theorem recordOf_ne_of_addsAt_top {R₁ R' : Ixon.Env} {a x : _root_.Address}
    (hadds : GroupAddsAt R₁ R' a) (hne : x ≠ a) {c : Ixon.Constant}
    (h : recordOf R' x = some c) : recordOf R₁ x = some c := by
  unfold recordOf at h ⊢
  cases hg : R'.consts.get? x with
  | none => rw [hg] at h; cases h
  | some lc =>
    rw [hg] at h
    rcases hadds.2.1 x lc hg with h1 | rfl
    · rw [h1]; exact h
    · exact absurd rfl hne

private theorem readsIn_of_addsAt_nonProjNonBlock_top {t : RoleTable} {R₁ R' : Ixon.Env}
    {a x : _root_.Address} {cA : Ixon.Constant} {ci₀ : ConstantInfo .anon}
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA)
    (hnb : ∀ ms, cA.info ≠ .muts ms) (hnp : ¬ IsProj cA)
    (hne : x ≠ a) (h : Reads t R' x ci₀) : Reads t R₁ x ci₀ := by
  have hblobs : ∀ y b, R'.blobs.get? y = some b → R₁.blobs.get? y = some b :=
    fun y b hb => (hadds.2.2 y b).mp hb
  have hneBlock : ∀ y cy ms, recordOf R' y = some cy → cy.info = .muts ms → y ≠ a := by
    intro y cy ms hy hms rfl
    exact hnb ms (Option.some.inj (hy.symm.trans hcA) ▸ hms)
  have hneProj : ∀ y cy, recordOf R' y = some cy → IsProj cy → y ≠ a := by
    intro y cy hy hp rfl
    exact hnp (Option.some.inj (hy.symm.trans hcA) ▸ hp)
  have hmem : ∀ {y cy B cb ms i m}, MemberAt (recordOf R') y cy B cb ms i m →
      MemberAt (recordOf R₁) y cy B cb ms i m := by
    intro y cy B cb ms i m ⟨hB, hms, hm, hown, h1, h2⟩
    exact ⟨recordOf_ne_of_addsAt_top hadds (hneBlock B cb ms hB hms) hB, hms, hm, hown, h1, h2⟩
  have hindK : ∀ {k B i ind}, IndKeyAt t (recordOf R') k B i ind →
      IndKeyAt t (recordOf R₁) k B i ind := by
    intro k B i ind ⟨y, cy, p, cb, ms, hk, hy, hinfo, h1, h2, hm⟩
    exact ⟨y, cy, p, cb, ms, hk,
      recordOf_ne_of_addsAt_top hadds (hneProj y cy hy (Or.inr (Or.inl ⟨p, hinfo⟩))) hy,
      hinfo, h1, h2, hmem hm⟩
  have hrec : ∀ {src : Ixon.Constant}
      {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
      {name : Key .anon} {rc : Ixon.Recursor} {ci₀ : ConstantInfo .anon},
      RecReads t (recordOf R') (fun y => R'.blobs.get? y) src self name rc ci₀ →
      RecReads t (recordOf R₁) (fun y => R₁.blobs.get? y) src self name rc ci₀ := by
    intro src self name rc ci₀ hrr
    obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
    refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      ReaderReads.exprReader_mono hblobs h1, h2, hindK h3, h4, hindK h5, h6,
      ReaderReads.exprReader_mono hblobs h7, h8, ?_, h10⟩
    exact List.Forall₂.imp (fun _ _ ⟨rhs, r1, r2⟩ => ⟨rhs, ReaderReads.exprReader_mono hblobs r1, r2⟩) h9
  obtain ⟨c, hc, hinfo⟩ := h
  refine ⟨c, recordOf_ne_of_addsAt_top hadds hne hc, ?_⟩
  generalize c.info = info at hinfo ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := hinfo
    exact ⟨h1, ty, val, ReaderReads.exprReader_mono hblobs r1, ReaderReads.exprReader_mono hblobs r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := hinfo
    exact ⟨h1, h0, ty, ReaderReads.exprReader_mono hblobs r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := hinfo
    exact ⟨ty, ReaderReads.exprReader_mono hblobs r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := hinfo
    exact ⟨h1, hrec h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := hinfo
    exact ⟨cb, ms, d, hmem hm, ty, val, ReaderReads.exprReader_mono hblobs r1,
      ReaderReads.exprReader_mono hblobs r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := hinfo
    exact ⟨cb, ms, ind, hmem hm, ty, caps, ReaderReads.exprReader_mono hblobs r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, hB, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := hinfo
    exact ⟨cb, ms, ind, ct, recordOf_ne_of_addsAt_top hadds (hneBlock _ cb ms hB h2) hB,
      h2, h3, h4, h5, h6, h7, h8, ty, ReaderReads.exprReader_mono hblobs r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := hinfo
    exact ⟨cb, ms, rc, hmem hm, hrec hr⟩
  | muts ms => exact False.elim hinfo

private theorem whole_preserve_of_standalone_role_top {t : RoleTable} {R₁ R' : Ixon.Env}
    {env₁ : Env .anon} {ciNew : ConstantInfo .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    {cA : Ixon.Constant}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (ha : t.addressOf? r = some a)
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA)
    (hsa : Standalone cA)
    (hname : ciNew.name = .role r)
    (hnd' : ((⟨ciNew :: env₁.consts⟩ : Env .anon).consts.map (·.name)).Nodup)
    (hwhole₁ : ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (x B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₁.find? (keyOf t x)).isSome = true → recordOf E x = some c →
        Ix.Cert.ownerOf x c = B → B ≠ x → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₁ B ms) :
    ∀ (E : Ixon.Env), StoresAgree R' E →
      ∀ (x B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        ((⟨ciNew :: env₁.consts⟩ : Env .anon).find? (keyOf t x)).isSome = true →
        recordOf E x = some c → Ix.Cert.ownerOf x c = B → B ≠ x →
        recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t ⟨ciNew :: env₁.consts⟩ B ms := by
  have hle : GroupStoreLe R₁ R' := ⟨hadds.1, fun y b hb => (hadds.2.2 y b).mpr hb⟩
  have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
  intro E hagree x B c cb ms hst hrec hown hne hrecB hms
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hst
  have hmem := Env.find?_mem hci
  have hciName := Env.find?_name hci
  rcases List.mem_cons.mp hmem with rfl | hold
  · have hxa : x = a := Assembly.keyOf_injective ht (hciName.symm.trans (hname.trans hkeya.symm))
    subst hxa
    have hceq : c = cA := hagree.1 x c cA hrec hcA
    subst hceq
    have ho : Ix.Cert.ownerOf x c = x := by
      unfold Ix.Cert.ownerOf
      rcases hsa with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    exact absurd (hown.symm.trans ho) hne
  · have hstOld : (env₁.find? (keyOf t x)).isSome = true :=
      find_isSome_of_storedAt ⟨ci, hold, hciName⟩
    have hbs := hwhole₁ E (storesAgree_of_storeLe_top hle hagree) x B c cb ms hstOld hrec hown hne hrecB hms
    intro i m hm
    refine ⟨?_, fun ind j hind hj => ?_⟩
    · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.mp (hbs i m hm).1
      exact find_isSome_of_storedAt ⟨ci', List.mem_cons_of_mem _ (Env.find?_mem hci'), Env.find?_name hci'⟩
    · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.mp ((hbs i m hm).2 ind j hind hj)
      exact find_isSome_of_storedAt ⟨ci', List.mem_cons_of_mem _ (Env.find?_mem hci'), Env.find?_name hci'⟩

private theorem storedFams_lift_addsStandalone_top {t : RoleTable} {R₁ R' : Ixon.Env}
    {env₁ env' : Env .anon} {a : _root_.Address} {cA : Ixon.Constant}
    (ht : t.check = .ok ())
    (hused₁ : UsedClosed R₁) (hused' : UsedClosed R')
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA) (hnb : ∀ ms, cA.info ≠ .muts ms) (hnp : ¬ IsProj cA)
    (hext : ∀ ci ∈ env₁.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    (hnewName : ∀ ci ∈ env'.consts, ci ∈ env₁.consts ∨ ci.name = keyOf t a)
    (hsf₁ : ∃ famOf, StoredOrdinaryFamilies t R₁ env₁ famOf) :
    ∃ famOf, StoredOrdinaryFamilies t R' env' famOf := by
  have hle1' : GroupStoreLe R₁ R' := ⟨hadds.1, fun y b hb => (hadds.2.2 y b).mpr hb⟩
  obtain ⟨famOf, hsf⟩ := hsf₁
  refine ⟨famOf, storedOrdinaryFamilies_lift_top hle1' hused' hext hnd' hsf ?_⟩
  intro B cb hB hroute hstB
  have hBa : B ≠ a := by
    rintro rfl
    have e : cb = cA := Option.some.inj (hB.symm.trans hcA)
    subst e
    unfold Route.blockRoute at hroute
    rw [hcA, Option.bind_some, Route.recordRoute_of_not_muts hnb] at hroute
    cases hroute
  have hB1 : recordOf R₁ B = some cb := recordOf_ne_of_addsAt_top hadds hBa hB
  have hroute1 : Route.blockRoute R₁ B = some true :=
    Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe_top hle1') hused₁
      (by unfold Binding.FamilyFlat.Held; rw [hB1]; rfl) true hroute
  refine hsf.selected B cb hB1 hroute1 (fun x hx => ?_)
  obtain ⟨ci, hci, hname⟩ := hstB x hx
  rcases hnewName ci hci with hold | hna
  · exact ⟨ci, hold, hname⟩
  · exfalso
    have hxa : x = a := Assembly.keyOf_injective ht (hname.symm.trans hna)
    subst hxa
    rcases hx with ⟨rfl, -⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · exact hBa rfl
    · obtain ⟨hmem, hctor⟩ := hused₁.2 B cb ms hB1 hms i m hm
      rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
      · have hproj := recordOf_of_storeLe_top hle1' hmem
        have e : cA = memberProjection B i m := Option.some.inj (hcA.symm.trans hproj)
        exact hnp (e ▸ memberProjection_isProj B i m)
      · have hproj := recordOf_of_storeLe_top hle1' (hctor ind hind j hj)
        have e : cA = constructorProjection B i j := Option.some.inj (hcA.symm.trans hproj)
        exact hnp (e ▸ constructorProjection_isProj B i j)

private theorem ordinaryBnd_succ_of_parts_top
    {t : RoleTable} {g : Nat} {R R' : Ixon.Env} {env₀ env₁ env' : Env .anon}
    (hg : g < 80) (hall : AllBound t)
    (hb : OrdinaryBnd.{u} t (· < g) R env₀)
    (hleR : GroupStoreLe R R')
    (hext01 : ∀ ci ∈ env₀.consts, ci ∈ env₁.consts)
    (hext1' : ∀ ci ∈ env₁.consts, ci ∈ env'.consts)
    (hhashed : EnvSelfHashed R') (husedClosed : UsedClosed R')
    (hcommitted : AgreesCommitted R')
    (hzeroFree : R'.consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      R'.blobs.get? Ix.HostAdmission.Merkle.padding = none)
    (hinv' : UniformEnvInv.{u} t env')
    (hprov' : ∀ ci ∈ (claimedEnv env').consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ci)
    (hstored' : ∀ a, (∃ ci₀, Reads t R' a ci₀) →
      ∃ ci, env'.find? (keyOf t a) = some ci ∧
        (PinnedBasis ci ∨ ∃ ci₀, Reads t R' a ci₀ ∧ StoredAs ci ci₀))
    (hwhole' : ∀ (E : Ixon.Env), StoresAgree R' E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env'.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env' B ms)
    (hops' : ∀ r ∈ RoleOps.opRoles, (env'.find? (.role r)).isSome = true →
      Ix.SpecDigest.groupOf r < g + 1)
    (hlvp' : OrdinaryLevelsParams t R')
    (hsf' : ∃ famOf, StoredOrdinaryFamilies t R' env' famOf)
    (hallStored' : ∀ a c, recordOf R' a = some c → (∀ ms, c.info ≠ .muts ms) → StoredAt t env' a)
    (hkeptG : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) →
      ∀ a, t.addressOf? r = some a →
      ∃ ci, env'.find? (.role r) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ci)) :
    OrdinaryBnd.{u} t (· < g + 1) R' env' := by
  have hext0' : ∀ ci ∈ env₀.consts, ci ∈ env'.consts := fun ci h => hext1' ci (hext01 ci h)
  have hfindExt : ∀ {k : KKey} {ci : ConstantInfo .anon},
      env₀.find? k = some ci → env'.find? k = some ci := by
    intro k ci hf
    have hf' := Typing.find_of_mem_nodup hinv'.nodup (hext0' ci (Env.find?_mem hf))
    rwa [Env.find?_name hf] at hf'
  refine ⟨{
    needsClosed := fun k hk r hr => Nat.lt_trans (groupNeeded_lt_g_top (by omega) hr) hk
    bound := fun _ _ r _ => hall r
    prelude := hb.shape.prelude
    literals := hb.shape.literals
    hashed := hhashed
    usedClosed := husedClosed
    committed := hcommitted
    zeroFree := hzeroFree
    kept := fun k r a hk hr hkr ha => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · obtain ⟨ci, hf, hpin | hkR⟩ := hb.shape.kept k r a hlt hr hkr ha
        · exact ⟨ci, hfindExt hf, Or.inl hpin⟩
        · exact ⟨ci, hfindExt hf, Or.inr (keptIn_of_storeLe_top hleR hkR)⟩
      · exact hkeptG r hr (Or.inl hkr) a ha
    reading := {
      nodup := hinv'.nodup
      provenance := hprov'
      stored := hstored' }
    pins := fun kind ci hci => hext0' ci (hb.shape.pins kind ci hci)
    preludeKept := fun k r a hk hr hpr ha => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · obtain ⟨ci, hf, hpin | hkR⟩ := hb.shape.preludeKept k r a hlt hr hpr ha
        · exact ⟨ci, hfindExt hf, Or.inl hpin⟩
        · exact ⟨ci, hfindExt hf, Or.inr (keptIn_of_storeLe_top hleR hkR)⟩
      · exact hkeptG r hr (Or.inr hpr) a ha
    model := hinv'.model }, ⟨hinv', hwhole', hops', hlvp', hsf', hallStored'⟩⟩

private theorem finish_group_prefix_step_top {t : RoleTable} {R' Ec : Ixon.Env} {g : Nat}
    {env₀ env₁ env' : Env .anon}
    (hall : AllBound t) (hg6 : 6 ≤ g) (hg : g < 80)
    (hEc' : RecordsFor R' Ec)
    (hext₀₁ : EnvExt env₀ env₁) (hext1' : EnvExt env₁ env')
    (hshapes₁ : Binding.Shapes (· < g + 1) env₁)
    (hb' : OrdinaryBnd.{u} t (· < g + 1) R' env')
    (hreg' : ∃ Reg' : NativeFam .anon → Prop,
      UniformEnvInvReg.{u} t Reg' env' ∧
      NativeCapsRegComplete env' Reg' ∧
      (∀ E, RecordsFor R' E → UniformNativeReg t E env' Reg'))
    (hhk' : HashKeyed t env')
    (hopsPinned' : ∀ r ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r < g + 1 →
      Ix.Kernel.natOpStoredOk env' (.role r) = true)
    (hnatAddOk' : Ix.SpecDigest.groupOf .natAdd < g + 1 →
      Ix.Kernel.Rules.natAddTyOk (env'.find? Ix.Kernel.natAddName) = true)
    (hUpTop_g : ∀ E, RecordsFor R' E → Decl.UniformPrefixInv.{u} E t (Binding.topLim g) env') :
    ∃ env'', EnvExt env₀ env'' ∧ OrdinaryPrefixBnd.{u} t (· < g + 1) R' env'' := by
  have hshapes' : Binding.Shapes (· < g + 1) env' := shapes_mono_top hext1' hshapes₁
  have hUpEc' : Decl.UniformPrefixInv.{u} Ec t (Binding.topLim g) env' := hUpTop_g Ec hEc'
  have hinF6 : ∀ r' : Ix.Kernel.Role, Ix.SpecDigest.groupOf r' < 6 →
      Core.Ctx.inForce ⟨Ec, env', t, Binding.topLim g⟩ r' := by
    intro r' hlt
    refine ⟨hall r', fun n hn => ?_⟩
    rw [Binding.topLim_valLimit hg] at hn
    obtain rfl := Option.some.inj hn
    have h6le : 6 ≤ Binding.valLimit g := by
      unfold Binding.valLimit RoleVal.groupValLimit
      split
      · omega
      · split
        · omega
        · split <;> omega
    omega
  have hnatLit' : Ix.Kernel.natLitSupported env' = true :=
    hUpEc'.companions.natLit
      (hinF6 .nat basic_roles_lt_six_top.1)
      (hinF6 .natZero basic_roles_lt_six_top.2.1)
      (hinF6 .natSucc basic_roles_lt_six_top.2.2)
  have hRaise : Binding.RaiseAt t env' g :=
    raiseAt_of_prefixBnd_top hg6 hg hb'.shape hb'.facts.envInv
      hUpEc'.scopedCoreFacts.env.storeClosed hshapes' hopsPinned' hnatAddOk' hnatLit'
  have hUpTop_succ : ∀ E, RecordsFor R' E →
      Decl.UniformPrefixInv.{u} E t (Binding.topLim (g + 1)) env' :=
    fun E hE => uniformPrefixInv_top_succ hg (hUpTop_g E hE) hRaise
  exact ⟨env', hext₀₁.trans hext1',
    ⟨hb'.shape,
      ⟨hb'.facts, hreg', hhk',
       uniformPrefixCarried_of_topLim hall hUpTop_succ,
       hshapes', hopsPinned', hnatAddOk'⟩⟩⟩

/-- **Prefix-threaded binding group step (`g → g + 1`)** for `6 ≤ g < 80`:
runs `ordinary_group_prefix_closure_fold`, dispatches the optional role-unit step (none /
operation / standard axiom), computes `Binding.Shapes (· < g + 1)` via `groupShapes_succ_of_hook`,
and raises `Decl.UniformPrefixInv` from `topLim g` to `topLim (g + 1)` across all record stores
for `Rs (g + 1)`. -/
private theorem ordinary_group_prefix_step (hooks : OrdinaryAssemblyHooks.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    {env₀ : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hall : AllBound t) (hg6 : 6 ≤ g) (hg : g < 80)
    (hcl : OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (hpb : OrdinaryPrefixBnd.{u} t (· < g) (Rs g) env₀)
    (hStepStores : Binding.RunStepStores calls t E₀) :
    ∃ env', EnvExt env₀ env' ∧ OrdinaryPrefixBnd.{u} t (· < g + 1) (Rs (g + 1)) env' := by
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  have hb : OrdinaryBnd.{u} t (· < g) R env₀ := hpb.toOrdinaryBnd
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hleR : GroupStoreLe R R' := by
    show GroupStoreLe (Rs g) (Rs (g + 1))
    rw [hrun.rsDef g, hrun.rsDef (g + 1)]
    exact groupStore_mono_top hrun.basisLoaded hg6
  have hleE' : GroupStoreLe R' E₀ := by
    show GroupStoreLe (Rs (g + 1)) E₀
    rw [hrun.rsDef (g + 1)]
    exact groupStore_loaded_top hrun.basisLoaded (by omega)
  have hhashed : EnvSelfHashed R' := by
    show EnvSelfHashed (Rs (g + 1))
    rw [hrun.rsDef (g + 1)]
    exact groupStore_hashed_top hS hrun.basisLoaded (by omega)
  have hcommitted : AgreesCommitted R' := by
    show AgreesCommitted (Rs (g + 1))
    rw [hrun.rsDef (g + 1)]
    exact groupStore_committed_top hrun.collisionFree hrun.basisLoaded (by omega)
  have hzeroFree : R'.consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      R'.blobs.get? Ix.HostAdmission.Merkle.padding = none := by
    show (Rs (g + 1)).consts.get? _ = none ∧ (Rs (g + 1)).blobs.get? _ = none
    rw [hrun.rsDef (g + 1)]
    exact groupStore_zeroFree_top hrun.collisionFree hrun.basisLoaded (by omega)
  obtain ⟨Ec, hEc', hst⟩ := hStepStores R' hleE'.1 hleE'.2 hcommitted hzeroFree
  have hle1' : GroupStoreLe R₁ R' := closureStoreOf_le_right_top
  have hEc1 : RecordsFor R₁ Ec := recordsFor_of_storeLe_top hle1' hEc'
  obtain ⟨env₁, hclos, hext₀₁, ⟨Reg₁, hinvReg₁, hcomp₁, hnatAll₁⟩, hhk₁, hUp₁⟩ :=
    ordinary_group_prefix_closure_fold hooks hrun hg6 hg hcl hpb hEc' hst
  have hshapes₁ : Binding.Shapes (· < g + 1) env₁ :=
    groupShapes_succ_of_hook hooks.groupShapes hrun hg6 hg hpb.shape hpb.facts hclos hext₀₁ hUp₁
  obtain ⟨_, hG, -⟩ := ordinaryGroupGraph_explicit_top hrun hg6 hg hb
  have hlimLe : RoleVal.groupValLimit g ≤ g := by
    unfold RoleVal.groupValLimit
    split
    · omega
    · split
      · omega
      · split <;> omega
  have hCoveredStored : ∀ x, Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → StoredAt t env₀ x := by
    intro x ⟨ro, had, hcase⟩
    rcases hcase with ⟨hw, hlt⟩ | ⟨hnone, _⟩
    · have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
        simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
      have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
      obtain ⟨ci, hf, _⟩ := hb.shape.kept _ ro x (Nat.lt_of_lt_of_le (hlt _ rfl) hlimLe) hrg (Or.inl (Or.inl hw)) had
      exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
    · cases hnone
  have hAlreadyStored : ∀ x cx, recordOf E₀ x = some cx → (∀ ms, cx.info ≠ .muts ms) →
      OrdinaryAlreadyStoredRole t g x → StoredAt t env₀ x := by
    intro x cx hcxE hnotM has
    rcases has with hcov | ⟨ro, had, hlt, hkind⟩ | ⟨ro, had, hk2, hlt⟩
    · exact hCoveredStored x hcov
    · have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
        simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
      have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
      rcases hkind with hanch | hstdOrQuot
      · rcases (alreadyStored_kept_or_prelude_top ro).2.1 hanch with hkp | hpr | hge6
        · obtain ⟨ci, hf, _⟩ := hb.shape.kept _ ro x (Nat.lt_of_lt_of_le hlt hlimLe) hrg hkp had
          exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
        · obtain ⟨ci, hf, _⟩ := hb.shape.preludeKept _ ro x (Nat.lt_of_lt_of_le hlt hlimLe) hrg hpr had
          exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
        · have hreach : OrdinaryGroupReach t E₀ (Ix.SpecDigest.groupOf ro) x :=
            OrdinaryGroupReach.root hrg (Or.inr hanch) had
          have hcxR : recordOf R x = some cx := by
            show recordOf (Rs g) x = some cx
            rw [hrun.rsDef g]
            exact (ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mpr
              ⟨Or.inr ⟨Ix.SpecDigest.groupOf ro, hge6, Nat.lt_of_lt_of_le hlt hlimLe,
                Or.inl (Or.inl hreach)⟩, hcxE⟩
          exact hb.facts.allStored x cx hcxR hnotM
      · rcases (alreadyStored_kept_or_prelude_top ro).1 hstdOrQuot with hkp | hpr
        · obtain ⟨ci, hf, _⟩ := hb.shape.kept _ ro x (Nat.lt_of_lt_of_le hlt hlimLe) hrg hkp had
          exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
        · obtain ⟨ci, hf, _⟩ := hb.shape.preludeKept _ ro x (Nat.lt_of_lt_of_le hlt hlimLe) hrg hpr had
          exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
    · have hrg : ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) := by
        simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf ro
      have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
      have hw := (alreadyStored_kept_or_prelude_top ro).2.2 hk2
      obtain ⟨ci, hf, _⟩ := hb.shape.kept _ ro x hlt hrg (Or.inl (Or.inl hw)) had
      exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkey.symm⟩
  have hblobsR' : R'.blobs = E₀.blobs := by
    show (Rs (g + 1)).blobs = E₀.blobs
    rw [hrun.rsDef (g + 1), groupStore_above_top (by omega)]
    rfl
  by_cases hru : ∃ a, GroupRoleUnitAt t g a ∧ GroupNew R R' a
  · obtain ⟨a, ⟨r, hr, ha, hkind⟩, hnewA⟩ := hru
    have hgrp : roleGroup g = [r] := roleUnit_group_singleton_top hg hr hkind
    have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
    have hgr : Ix.SpecDigest.groupOf r = g :=
      IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hr
    have hadds : GroupAddsAt R₁ R' a := by
      refine ⟨hle1'.1, fun x lc hx => ?_, fun _ _ => Iff.rfl⟩
      by_cases hxa : x = a
      · exact Or.inr hxa
      · left
        refine ordinaryRecordsAt_consts_top.mpr ⟨?_, hx⟩
        rintro ⟨⟨r', hr', ha', -⟩, -⟩
        rw [hgrp, List.mem_singleton] at hr'
        subst hr'
        rw [ha] at ha'
        exact hxa (Option.some.inj ha').symm
    have hrecR'Eq : recordOf R' a = recordOf E₀ a := by
      obtain ⟨cA, hcA⟩ := Option.isSome_iff_exists.mp hnewA.1
      rw [hcA, (recordOf_of_storeLe_top hleE' hcA).symm]
    rcases hkind with hop | hstd
    · -- Case 2: Operation role unit (`r ∈ ordinaryOpRoles`)
      have hpre : RoleOps.WfPrefix env₁ (.role r) :=
        wfPrefix_of_prefixFacts_top hall hg6 hg hr hop hpb (recordsFor_of_storeLe_top hleR hEc')
          hext₀₁ hclos.envInv.nodup hclos.opsAdmitted
      have hstored : ∀ c, recordOf E₀ a = some c → Decl.UsedRefsStored t env₁ c := by
        intro c hcE
        have hcR' : recordOf R' a = some c := hrecR'Eq.trans hcE
        obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
        have hwr : RoleVal.roleWalksBound r = true := by
          rw [← Claim.walkedRole_eq_roleWalksBound]; exact op_walked_top r hop
        obtain ⟨ra₀, hra₀, hra₀a⟩ := (OrdinaryGroupReach.root hr (Or.inl hwr) ha).listed hH hw
        obtain ⟨rA, hrA, hrAa, hrAmin⟩ : ∃ r' ∈ recsW, r'.addr = a ∧ r'.depth = Claim.topRank recsW a :=
          Nat.sInf_mem (s := {d | ∃ r' ∈ recsW, r'.addr = a ∧ r'.depth = d}) ⟨ra₀.depth, ra₀, hra₀, hra₀a, rfl⟩
        have hrAc : rA.c = c := Option.some.inj ((hrAa ▸ topRec_recordOf_og hH rA).symm.trans hcE)
        have hinert : Typing.InertClause t c := by
          intro i hi x hx
          have hi' : i ∈ Core.BaseSeams.usedRefIdxs rA.c := by rw [hrAc, Assembly.usedRefIdxs_eq]; exact hi
          have hx' : rA.c.refs[i]? = some x := by rw [hrAc, ← Array.getElem?_toList]; exact hx
          obtain ⟨hallow, hrest⟩ := (hw.closed rA hrA).2 i hi' x hx'
          have hni : ¬ InertAt t x := by
            rintro ⟨ro, hin, hof⟩
            obtain ⟨n, hn, hle⟩ := Claim.refAllowed_inert hallow hin hof
            have e : n = RoleVal.groupValLimit g := (Option.some.inj hn).symm
            rw [e] at hle
            rcases hrest with ⟨-, y', hy', hya', -⟩ | ⟨r', had, ⟨-, hlt⟩ | ⟨hnone, -⟩⟩
            · have hv := hrun.validated _ (RoleVal.groupOf_lt_80 ro) ro (RoleVal.mem_groupRoles_groupOf ro)
              obtain ⟨a', raw, cx, ax, had, hsz, hh, hbl, hde, hdeE, hinfo, hsafe⟩ :=
                validate_role_inert_record_top hv (specKind_four_of_inert_top ro hin)
              have ea : a' = x := Option.some.inj (had.symm.trans hof)
              have hcx : recordOf E₀ x = some cx := by
                rw [← ea, ← hbl]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
              have hl : InLogic cx := by simp only [InLogic, hinfo, hsafe]
              have hyc : y'.c = cx := Option.some.inj ((hya' ▸ topRec_recordOf_og hH y').symm.trans hcx)
              have hchk : Claim.CheckedLimAt calls bAddr t x (some (RoleVal.groupValLimit g)) := by
                rcases y'.hchecked with ⟨ms, hms, -⟩ | hck
                · rw [hyc, hinfo] at hms; cases hms
                · rw [hya'] at hck; exact hck
              obtain ⟨ro', hb', hcase⟩ :=
                Claim.checkedLimAt_standing_role hS hcx hl (Or.inl ⟨ax, hinfo⟩) hchk
              rcases hcase with ⟨-, hforce, -⟩ | ⟨⟨q, hq⟩, -⟩
              · have e' : ro' = ro :=
                  Ix.Kernel.Key.role.inj ((Core.keyOf_of_addressOf htwf hb').symm.trans (Core.keyOf_of_addressOf htwf hof))
                have hlt := hforce _ rfl; rw [e'] at hlt
                exact absurd hlt (Nat.not_lt.mpr hle)
              · rw [hinfo] at hq; cases hq
            · have e' : r' = ro :=
                Ix.Kernel.Key.role.inj ((Core.keyOf_of_addressOf htwf had).symm.trans (Core.keyOf_of_addressOf htwf hof))
              have hlt' := hlt _ rfl; rw [e'] at hlt'
              exact absurd hlt' (Nat.not_lt.mpr hle)
            · cases hnone
          exact Claim.inertKey_keyOf_false ht hni
        refine Decl.usedRefsStored_of_clauses ?_ hinert
        intro i hi x hx _
        have hi' : i ∈ Core.BaseSeams.usedRefIdxs rA.c := by rw [hrAc, Assembly.usedRefIdxs_eq]; exact hi
        have hx' : rA.c.refs[i]? = some x := by rw [hrAc, ← Array.getElem?_toList]; exact hx
        obtain ⟨-, hrest⟩ := (hw.closed rA hrA).2 i hi' x hx'
        rcases hrest with ⟨hnbX, r', hr', hr'a, hlt⟩ | hcovAt
        · have hxa : x ≠ a := by
            intro hxa
            have hle : Claim.topRank recsW a ≤ r'.depth := Nat.sInf_le ⟨r', hr', hr'a.trans hxa, rfl⟩
            omega
          obtain ⟨cx, hcxR'⟩ := Option.isSome_iff_exists.mp
            ((hG.usedClosed.1 a c hcR').2 i hi x (by rw [← Array.getElem?_toList]; exact hx))
          have hcxR₁ : recordOf R₁ x = some cx := recordOf_ne_of_addsAt_top hadds hxa hcxR'
          have hcxE : recordOf E₀ x = some cx := recordOf_of_storeLe_top hleE' hcxR'
          have hnotM : ∀ ms, cx.info ≠ .muts ms := by
            obtain ⟨raw, c', hh, hbl, hde, hnm⟩ := hnbX
            have ec : c' = cx := by
              unfold recordOf at hcxE
              cases hget : E₀.consts.get? x with
              | none => rw [hget] at hcxE; cases hcxE
              | some lc =>
                rw [hget] at hcxE; dsimp only [Option.bind] at hcxE
                obtain ⟨hlcH, hlcB⟩ := hS.loaded.1 x lc hget
                have eraw : raw = lc.rawBytes := hS.hashed_inj hh hlcH (hbl.trans hlcB.symm)
                cases hdeE : Ixon.deConstantExact lc.rawBytes with
                | error _ => simp [hdeE, Except.toOption] at hcxE
                | ok cx' =>
                  simp only [hdeE, Except.toOption, Option.some.injEq] at hcxE
                  subst cx'
                  have hde' := Ingress.deConstant_of_deConstantExact hdeE
                  rw [← eraw, hde] at hde'; exact Except.ok.inj hde'
            rw [← ec]; exact hnm
          obtain ⟨ci, hci, hnm⟩ := hclos.allStored x cx hcxR₁ hnotM
          exact Option.isSome_iff_exists.mp (find_isSome_of_storedAt ⟨ci, hci, hnm⟩)
        · obtain ⟨ci, hci, hnm⟩ := hCoveredStored x hcovAt
          exact Option.isSome_iff_exists.mp (find_isSome_of_storedAt ⟨ci, hclos.ext ci hci, hnm⟩)
      have hcertRef : ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
          (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
          UsedRef E₀ thm x → x ≠ a →
          (Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
            ∃ (cx : Ixon.Constant) (r' : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
              recordOf E₀ x = some cx ∧ (∀ ms, cx.info ≠ .muts ms) ∧ InLogic cx ∧
              (∀ cb, recordOf E₀ (Ix.Cert.ownerOf x cx) = some cb → InLogic cb) ∧
              r'.addr = x ∧ r'.c = cx) →
          ∃ ci, env₁.find? (Core.keyOf t x) = some ci := by
        intro arr thm x hmemArr hmemThm hused hxa hcase
        rcases hcase with hcov | ⟨cx, _, hcxE, hnotM, _⟩
        · obtain ⟨ci, hci, hnm⟩ := hCoveredStored x hcov
          exact Option.isSome_iff_exists.mp (find_isSome_of_storedAt ⟨ci, hclos.ext ci hci, hnm⟩)
        · by_cases has : OrdinaryAlreadyStoredRole t g x
          · obtain ⟨ci, hci, hnm⟩ := hAlreadyStored x cx hcxE hnotM has
            exact Option.isSome_iff_exists.mp (find_isSome_of_storedAt ⟨ci, hclos.ext ci hci, hnm⟩)
          · have hreach : OrdinaryGroupReach t E₀ g x :=
              OrdinaryGroupReach.evidenceRef hr hmemArr hmemThm hused
                (fun he => hxa (Option.some.inj (he.symm.trans ha))) has
            have haddX : OrdinaryGroupAdds calls bAddr t E₀ g x := Or.inl (Or.inl hreach)
            have hcxR' : recordOf R' x = some cx := by
              show recordOf (Rs (g + 1)) x = some cx
              rw [hrun.rsDef (g + 1)]
              exact (ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mpr
                ⟨Or.inr ⟨g, hg6, Nat.lt_succ_self g, haddX⟩, hcxE⟩
            have hcxR₁ : recordOf R₁ x = some cx := recordOf_ne_of_addsAt_top hadds hxa hcxR'
            obtain ⟨ci, hci, hnm⟩ := hclos.allStored x cx hcxR₁ hnotM
            exact Option.isSome_iff_exists.mp (find_isSome_of_storedAt ⟨ci, hci, hnm⟩)
      obtain ⟨ty, val, hfresh, hnonAux, hrunDecl, ⟨ci₀, hr', hst'⟩, ⟨cA, dA, hcA, hdA⟩,
          hnatOp, hnatAdd, hUpAll⟩ :=
        opRoleStep_prefix_allStores (R₁ := R₁) hrun hg6 hg hgrp hop ha hEc' hst (hUp₁ Ec hEc1)
          hpre hstored hcertRef hrecR'Eq hblobsR'
      let ciNew : ConstantInfo .anon := .defnInfo ⟨.role r, [], ty⟩ val .opaque
      let env' : Env .anon := ⟨ciNew :: env₁.consts⟩
      have hnd' : (env'.consts.map (·.name)).Nodup := nodup_cons_fresh_top hinvReg₁.nodup hfresh
      have hext1' : EnvExt env₁ env' := EnvExt.cons hfresh (fun _ => by
        show (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName _
        rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a))
      have hinvReg' : UniformEnvInvReg.{u} t Reg₁ env' :=
        uniformEnvInvReg_of_plainStep hinvReg₁ hnonAux hrunDecl hnd'
      have hcomp' : NativeCapsRegComplete env' Reg₁ := hcomp₁.of_declRunJ hrunDecl
      have hinv' : UniformEnvInv.{u} t env' := UniformEnvInv.ofReg hinvReg' hcomp'
      have hnatAll' : ∀ E, RecordsFor R' E → UniformNativeReg t E env' Reg₁ := fun E hE' =>
        uniformNativeReg_of_noNewInd (hnatAll₁ E (recordsFor_of_storeLe_top hle1' hE')) hext1'
          (NewSat.cons (fun _ _ h => nomatch h))
      have hhk' : HashKeyed t env' :=
        hashKeyed_cons ht hhk₁ (Or.inl ⟨a, hkeya.symm,
          address_size_of_record hS (recordOf_of_storeLe_top hleE' hcA)⟩)
      have hself : env'.find? (.role r) = some ciNew := by
        change (⟨ciNew :: env₁.consts⟩ : Env .anon).find? (.role r) = some ciNew
        rw [Env.find?_cons]; exact ite_eq_left rfl
      have hkeptNew : KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ciNew := by
        refine ⟨fun c' ax hc' hinfo => ?_, ci₀, hr', hst'⟩
        have e : cA = c' := Option.some.inj (hcA.symm.trans hc')
        rw [← e, hdA] at hinfo; cases hinfo
      have hsa : Standalone cA := Or.inl ⟨dA, hdA⟩
      have hnb : ∀ ms, cA.info ≠ .muts ms := fun ms h => by rw [hdA] at h; cases h
      have hnp : ¬ IsProj cA := standalone_not_proj hsa
      have hb' : OrdinaryBnd.{u} t (· < g + 1) R' env' := by
        refine ordinaryBnd_succ_of_parts_top hg hall hb hleR hclos.ext
          (fun _ h => List.mem_cons_of_mem _ h) hhashed hG.usedClosed hcommitted hzeroFree hinv'
          ?_ ?_ ?_ ?_ hG.levelsParams ?_ ?_ ?_
        · intro ci hci
          rw [hinv'.clean.claimed] at hci
          rcases List.mem_cons.mp hci with rfl | hold
          · exact Or.inr (Or.inr ⟨a, hkeptNew⟩)
          · have holdC : ci ∈ (claimedEnv env₁).consts := by rw [hclos.envInv.clean.claimed]; exact hold
            rcases hclos.prov ci holdC with h1 | h2 | ⟨x, hk⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe_top hle1' hk⟩)
        · intro x ⟨ci₀', hrx⟩
          by_cases hxa : x = a
          · subst hxa; rw [hkeya]; exact ⟨ciNew, hself, Or.inr ⟨ci₀, hr', hst'⟩⟩
          · have hr1 := readsIn_of_addsAt_nonProjNonBlock_top hadds hcA hnb hnp hxa hrx
            obtain ⟨ci, hf, hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
            · exact ⟨ci, hext1'.find hf, Or.inl hpin⟩
            · exact ⟨ci, hext1'.find hf,
                Or.inr ⟨ci₀'', readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle1')
                  (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
        · exact whole_preserve_of_standalone_role_top ht htwf ha hadds hcA hsa rfl hnd' hclos.whole
        · intro r' hr' hfd
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
          rcases List.mem_cons.mp (Env.find?_mem hci) with rfl | hold
          · have er : r = r' := Ix.Kernel.Key.role.inj (Env.find?_name hci)
            subst er; omega
          · have hf1 := Typing.find_of_mem_nodup hclos.envInv.nodup hold
            rw [Env.find?_name hci] at hf1
            exact Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' (by rw [hf1]; rfl))
        · exact storedFams_lift_addsStandalone_top ht hG.usedClosed₁ hG.usedClosed hadds hcA hnb hnp
            (fun _ h => List.mem_cons_of_mem _ h) hnd'
            (fun ci hci => by
              rcases List.mem_cons.mp hci with rfl | hold
              · exact Or.inr hkeya.symm
              · exact Or.inl hold)
            hclos.storedFams
        · intro x cx hx hnm
          by_cases hxa : x = a
          · subst hxa; exact ⟨ciNew, Env.find?_mem hself, (Env.find?_name hself).trans hkeya.symm⟩
          · obtain ⟨ci, hci, hname⟩ := hclos.allStored x cx (recordOf_ne_of_addsAt_top hadds hxa hx) hnm
            exact ⟨ci, List.mem_cons_of_mem _ hci, hname⟩
        · intro r' hr' _ a' ha'
          rw [hgrp, List.mem_singleton] at hr'; subst hr'
          have ea : a' = a := Option.some.inj (ha'.symm.trans ha); subst ea
          exact ⟨ciNew, hself, Or.inr hkeptNew⟩
      have hopsPinned' : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' < g + 1 →
          Ix.Kernel.natOpStoredOk env' (.role r') = true := by
        intro r' hr' hlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact RoleOps.natOpStoredOk_mono (hext₀₁.trans hext1') (hpb.facts.opsPinned r' hr' hlt')
        · have hmem : r' ∈ roleGroup g := by
            rw [← heq]; simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r'
          rw [hgrp, List.mem_singleton] at hmem; subst hmem
          exact hnatOp
      have hnatAddOk' : Ix.SpecDigest.groupOf .natAdd < g + 1 →
          Ix.Kernel.Rules.natAddTyOk (env'.find? Ix.Kernel.natAddName) = true := by
        intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · have h0 := hpb.facts.natAddOk hlt'
          cases hf : env₀.find? Ix.Kernel.natAddName with
          | none => rw [hf] at h0; cases h0
          | some ci => rw [(hext₀₁.trans hext1').find hf]; rw [hf] at h0; exact h0
        · have hmem : Ix.Kernel.Role.natAdd ∈ roleGroup g := by
            rw [← heq]; simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf .natAdd
          rw [hgrp, List.mem_singleton] at hmem
          exact hnatAdd hmem.symm
      exact finish_group_prefix_step_top hall hg6 hg hEc' hext₀₁ hext1' hshapes₁ hb'
        ⟨Reg₁, hinvReg', hcomp', hnatAll'⟩ hhk' hopsPinned' hnatAddOk'
        (fun E hE' => hUpAll E hE' (hUp₁ E (recordsFor_of_storeLe_top hle1' hE')))
    · -- Case 3: Standard axiom role unit (`r ∈ standardAxioms`)
      have hneeds : ∀ r' ∈ stdAxiomNeeds r, (env₁.find? (.role r')).isSome = true := by
        intro r' hr'
        obtain ⟨hlt, hkr⟩ := stdAxiomNeeds_lt_group_top r hstd r' hr'
        obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hall r')
        have hrg' : r' ∈ roleGroup (Ix.SpecDigest.groupOf r') := by
          simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r'
        rw [hgr] at hlt
        rcases hkr with hkp | hpr
        · obtain ⟨ci, hf, _⟩ := hb.shape.kept _ r' a' hlt hrg' hkp ha'
          rw [hext₀₁.find hf]; rfl
        · obtain ⟨ci, hf, _⟩ := hb.shape.preludeKept _ r' a' hlt hrg' hpr ha'
          rw [hext₀₁.find hf]; rfl
      obtain ⟨⟨cA, axA, hcA, hdA⟩, hfreshAx, hstoredAx⟩ :=
        axiomRoleStep_prefix_allStores hrun hg6 hg hgrp hstd ha hb hclos hadds hEc' hst
          (hUp₁ Ec hEc1) (shapes_mono_top hext₀₁ hpb.facts.shapes) hneeds hrecR'Eq hblobsR'
      have hsa : Standalone cA := Or.inr (Or.inr (Or.inl ⟨axA, hdA⟩))
      have hnb : ∀ ms, cA.info ≠ .muts ms := fun ms h => by rw [hdA] at h; cases h
      have hnp : ¬ IsProj cA := standalone_not_proj hsa
      have hnoOpG : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' ≠ g := by
        intro r' hr' heq
        have hmem : r' ∈ roleGroup g := by
          rw [← heq]; simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r'
        rw [hgrp, List.mem_singleton] at hmem; subst hmem
        exact standardAxioms_disjoint_opRoles_top hstd hr'
      cases hf : env₁.find? (.role r) with
      | none =>
        obtain ⟨lps, ty, hnonAux, hrunDecl, ⟨ci₀, hr', hst'⟩, hUpAll⟩ := hfreshAx hf
        let ciNew : ConstantInfo .anon := .axiomInfo ⟨.role r, lps, ty⟩
        let env' : Env .anon := ⟨ciNew :: env₁.consts⟩
        have hnd' : (env'.consts.map (·.name)).Nodup := nodup_cons_fresh_top hinvReg₁.nodup hf
        have hext1' : EnvExt env₁ env' := EnvExt.cons hf (fun _ => by
          show (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName _
          rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a))
        have hinvReg' : UniformEnvInvReg.{u} t Reg₁ env' :=
          uniformEnvInvReg_of_plainStep hinvReg₁ hnonAux hrunDecl hnd'
        have hcomp' : NativeCapsRegComplete env' Reg₁ := hcomp₁.of_declRunJ hrunDecl
        have hinv' : UniformEnvInv.{u} t env' := UniformEnvInv.ofReg hinvReg' hcomp'
        have hnatAll' : ∀ E, RecordsFor R' E → UniformNativeReg t E env' Reg₁ := fun E hE' =>
          uniformNativeReg_of_noNewInd (hnatAll₁ E (recordsFor_of_storeLe_top hle1' hE')) hext1'
            (NewSat.cons (fun _ _ h => nomatch h))
        have hhk' : HashKeyed t env' :=
          hashKeyed_cons ht hhk₁ (Or.inl ⟨a, hkeya.symm,
            address_size_of_record hS (recordOf_of_storeLe_top hleE' hcA)⟩)
        have hself : env'.find? (.role r) = some ciNew := by
          change (⟨ciNew :: env₁.consts⟩ : Env .anon).find? (.role r) = some ciNew
          rw [Env.find?_cons]; exact ite_eq_left rfl
        have hkeptNew : KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ciNew :=
          ⟨fun _ _ _ _ => ⟨r, standardAxioms_subset_axiomRoles_top hstd, hkeya⟩, ci₀, hr', hst'⟩
        have hb' : OrdinaryBnd.{u} t (· < g + 1) R' env' := by
          refine ordinaryBnd_succ_of_parts_top hg hall hb hleR hclos.ext
            (fun _ h => List.mem_cons_of_mem _ h) hhashed hG.usedClosed hcommitted hzeroFree hinv'
            ?_ ?_ ?_ ?_ hG.levelsParams ?_ ?_ ?_
          · intro ci hci
            rw [hinv'.clean.claimed] at hci
            rcases List.mem_cons.mp hci with rfl | hold
            · exact Or.inr (Or.inr ⟨a, hkeptNew⟩)
            · have holdC : ci ∈ (claimedEnv env₁).consts := by rw [hclos.envInv.clean.claimed]; exact hold
              rcases hclos.prov ci holdC with h1 | h2 | ⟨x, hk⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe_top hle1' hk⟩)
          · intro x ⟨ci₀', hrx⟩
            by_cases hxa : x = a
            · subst hxa; rw [hkeya]; exact ⟨ciNew, hself, Or.inr ⟨ci₀, hr', hst'⟩⟩
            · have hr1 := readsIn_of_addsAt_nonProjNonBlock_top hadds hcA hnb hnp hxa hrx
              obtain ⟨ci, hf', hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
              · exact ⟨ci, hext1'.find hf', Or.inl hpin⟩
              · exact ⟨ci, hext1'.find hf',
                  Or.inr ⟨ci₀'', readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle1')
                    (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
          · exact whole_preserve_of_standalone_role_top ht htwf ha hadds hcA hsa rfl hnd' hclos.whole
          · intro r' hr' hfd
            obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
            rcases List.mem_cons.mp (Env.find?_mem hci) with rfl | hold
            · have er : r = r' := Ix.Kernel.Key.role.inj (Env.find?_name hci)
              subst er; exact (standardAxioms_disjoint_opRoles_top hstd hr').elim
            · have hf1 := Typing.find_of_mem_nodup hclos.envInv.nodup hold
              rw [Env.find?_name hci] at hf1
              exact Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' (by rw [hf1]; rfl))
          · exact storedFams_lift_addsStandalone_top ht hG.usedClosed₁ hG.usedClosed hadds hcA hnb hnp
              (fun _ h => List.mem_cons_of_mem _ h) hnd'
              (fun ci hci => by
                rcases List.mem_cons.mp hci with rfl | hold
                · exact Or.inr hkeya.symm
                · exact Or.inl hold)
              hclos.storedFams
          · intro x cx hx hnm
            by_cases hxa : x = a
            · subst hxa; exact ⟨ciNew, Env.find?_mem hself, (Env.find?_name hself).trans hkeya.symm⟩
            · obtain ⟨ci, hci, hname⟩ := hclos.allStored x cx (recordOf_ne_of_addsAt_top hadds hxa hx) hnm
              exact ⟨ci, List.mem_cons_of_mem _ hci, hname⟩
          · intro r' hr' _ a' ha'
            rw [hgrp, List.mem_singleton] at hr'; subst hr'
            have ea : a' = a := Option.some.inj (ha'.symm.trans ha); subst ea
            exact ⟨ciNew, hself, Or.inr hkeptNew⟩
        have hopsPinned' : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' < g + 1 →
            Ix.Kernel.natOpStoredOk env' (.role r') = true := fun r' hr' hlt =>
          RoleOps.natOpStoredOk_mono (hext₀₁.trans hext1')
            (hpb.facts.opsPinned r' hr' (by have := hnoOpG r' hr'; omega))
        have hnatAddOk' : Ix.SpecDigest.groupOf .natAdd < g + 1 →
            Ix.Kernel.Rules.natAddTyOk (env'.find? Ix.Kernel.natAddName) = true := fun hlt => by
          have h0 := hpb.facts.natAddOk (by have := hnoOpG .natAdd natAdd_mem_opRoles_top; omega)
          cases hf0 : env₀.find? Ix.Kernel.natAddName with
          | none => rw [hf0] at h0; cases h0
          | some ci => rw [(hext₀₁.trans hext1').find hf0]; rw [hf0] at h0; exact h0
        exact finish_group_prefix_step_top hall hg6 hg hEc' hext₀₁ hext1' hshapes₁ hb'
          ⟨Reg₁, hinvReg', hcomp', hnatAll'⟩ hhk' hopsPinned' hnatAddOk'
          (fun E hE' => hUpAll E hE' (hUp₁ E (recordsFor_of_storeLe_top hle1' hE')))
      | some ci =>
        have hres := hstoredAx ci hf
        have hb' : OrdinaryBnd.{u} t (· < g + 1) R' env₁ := by
          refine ordinaryBnd_succ_of_parts_top hg hall hb hleR hclos.ext (fun _ h => h)
            hhashed hG.usedClosed hcommitted hzeroFree hclos.envInv ?_ ?_ ?_
            (fun r' hr' hfd => Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' hfd)) hG.levelsParams ?_ ?_ ?_
          · intro ci' hci'
            rcases hclos.prov ci' hci' with h1 | h2 | ⟨x, hk⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe_top hle1' hk⟩)
          · intro x ⟨ci₀', hrx⟩
            by_cases hxa : x = a
            · subst hxa; rw [hkeya]; exact ⟨ci, hf, hres⟩
            · have hr1 := readsIn_of_addsAt_nonProjNonBlock_top hadds hcA hnb hnp hxa hrx
              obtain ⟨ci', hf', hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
              · exact ⟨ci', hf', Or.inl hpin⟩
              · exact ⟨ci', hf',
                  Or.inr ⟨ci₀'', readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle1')
                    (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
          · exact fun E hagree => hclos.whole E (storesAgree_of_storeLe_top hle1' hagree)
          · exact storedFams_lift_addsStandalone_top ht hG.usedClosed₁ hG.usedClosed hadds hcA hnb hnp
              (fun _ h => h) hclos.envInv.nodup (fun _ h => Or.inl h) hclos.storedFams
          · intro x cx hx hnm
            by_cases hxa : x = a
            · subst hxa; exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkeya.symm⟩
            · exact hclos.allStored x cx (recordOf_ne_of_addsAt_top hadds hxa hx) hnm
          · intro r' hr' _ a' ha'
            rw [hgrp, List.mem_singleton] at hr'; subst r'
            have ea : a' = a := Option.some.inj (ha'.symm.trans ha); subst ea
            rcases hres with hpin | ⟨ci₀, hr', hst'⟩
            · exact ⟨ci, hf, Or.inl hpin⟩
            · exact ⟨ci, hf, Or.inr ⟨fun _ _ _ _ => ⟨r, standardAxioms_subset_axiomRoles_top hstd, hkeya⟩,
                ci₀, hr', hst'⟩⟩
        have hopsPinned' : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' < g + 1 →
            Ix.Kernel.natOpStoredOk env₁ (.role r') = true := fun r' hr' hlt =>
          RoleOps.natOpStoredOk_mono hext₀₁
            (hpb.facts.opsPinned r' hr' (by have := hnoOpG r' hr'; omega))
        have hnatAddOk' : Ix.SpecDigest.groupOf .natAdd < g + 1 →
            Ix.Kernel.Rules.natAddTyOk (env₁.find? Ix.Kernel.natAddName) = true := fun hlt => by
          have h0 := hpb.facts.natAddOk (by have := hnoOpG .natAdd natAdd_mem_opRoles_top; omega)
          cases hf0 : env₀.find? Ix.Kernel.natAddName with
          | none => rw [hf0] at h0; cases h0
          | some ci0 => rw [hext₀₁.find hf0]; rw [hf0] at h0; exact h0
        exact finish_group_prefix_step_top hall hg6 hg hEc' hext₀₁ (EnvExt.refl env₁) hshapes₁ hb'
          ⟨Reg₁, hinvReg₁, hcomp₁, fun E hE' => hnatAll₁ E (recordsFor_of_storeLe_top hle1' hE')⟩
          hhk₁ hopsPinned' hnatAddOk'
          (fun E hE' => hUp₁ E (recordsFor_of_storeLe_top hle1' hE'))
  · -- Case 1: No new role unit in group `g`: `R₁` and `R'` agree
    have hle'1 : GroupStoreLe R' R₁ := by
      refine ⟨fun x lc hx => ordinaryRecordsAt_consts_top.mpr ⟨?_, hx⟩, fun _ _ hb => hb⟩
      rintro ⟨hru', hnew'⟩
      exact hru ⟨x, hru', hnew'⟩
    have hnoOpG : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' ≠ g := by
      intro r' hr' heq
      have hrg' : r' ∈ roleGroup g := by
        rw [← heq]; simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r'
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hall r')
      have hnotNew : ¬ GroupNew R R' a' := fun hn =>
        hru ⟨a', ⟨r', hrg', ha', Or.inl (opRoles_sub_ordinaryOpRoles_top r' hr')⟩, hn⟩
      obtain ⟨ci, hci, hnm⟩ := hG.roleUnitOldStored r' hrg' (Or.inl (opRoles_sub_ordinaryOpRoles_top r' hr'))
        a' ha' hnotNew
      have hfd : (env₀.find? (.role r')).isSome = true := by
        rw [← Core.keyOf_of_addressOf htwf ha']
        exact find_isSome_of_storedAt ⟨ci, hci, hnm⟩
      have hlt := hb.facts.opsAdmitted r' hr' hfd
      omega
    have hb' : OrdinaryBnd.{u} t (· < g + 1) R' env₁ := by
      refine ordinaryBnd_succ_of_parts_top hg hall hb hleR hclos.ext (fun _ h => h)
        hhashed hG.usedClosed hcommitted hzeroFree hclos.envInv ?_ ?_ ?_
        (fun r' hr' hfd => Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' hfd)) hG.levelsParams ?_ ?_ ?_
      · intro ci hci
        rcases hclos.prov ci hci with h1 | h2 | ⟨x, hk⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe_top hle1' hk⟩)
      · intro x ⟨ci₀', hrx⟩
        have hr1 := readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle'1) (fun _ _ => hle'1.2 _ _) hrx
        obtain ⟨ci, hf, hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
        · exact ⟨ci, hf, Or.inl hpin⟩
        · exact ⟨ci, hf,
            Or.inr ⟨ci₀'', readsIn_mono_top (fun _ _ => recordOf_of_storeLe_top hle1')
              (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
      · exact fun E hagree => hclos.whole E (storesAgree_of_storeLe_top hle1' hagree)
      · obtain ⟨famOf, hsf⟩ := hclos.storedFams
        refine ⟨famOf, storedOrdinaryFamilies_lift_top hle1' hG.usedClosed (fun _ h => h)
          hclos.envInv.nodup hsf ?_⟩
        intro B cb hB hroute hstB
        have hB1 : recordOf R₁ B = some cb := recordOf_of_storeLe_top hle'1 hB
        have hroute1 : Route.blockRoute R₁ B = some true :=
          Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe_top hle1') hG.usedClosed₁
            (by unfold Binding.FamilyFlat.Held; rw [hB1]; rfl) true hroute
        exact hsf.selected B cb hB1 hroute1 hstB
      · intro x cx hx hnm
        exact hclos.allStored x cx (recordOf_of_storeLe_top hle'1 hx) hnm
      · intro r hr hkp a ha
        by_cases hru' : r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms
        · have hnotNew : ¬ GroupNew R R' a := fun hn => hru ⟨a, ⟨r, hr, ha, hru'⟩, hn⟩
          have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
          obtain ⟨ci, hci, hname⟩ := hG.roleUnitOldStored r hr hru' a ha hnotNew
          have hmemC : ci ∈ (claimedEnv env₀).consts := by rw [hb.facts.envInv.clean.claimed]; exact hci
          have hf₁ : env₁.find? (.role r) = some ci := by
            rw [← hkeya, ← hname]; exact Typing.find_of_mem_nodup hclos.envInv.nodup (hclos.ext ci hci)
          rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
          · exact absurd hname.symm (keyOf_nonAux t a tbl.structName .projTable)
          · exact ⟨ci, hf₁, Or.inl hpin⟩
          · rcases hk with ⟨haxK, ci₀, hr', hstA⟩
            have e : a = a' :=
              Assembly.keyOf_injective ht
                (hname.symm.trans ((storedAs_name_top hstA).trans (Typing.readsIn_name hr')))
            subst e
            exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe_top hleR ⟨haxK, ci₀, hr', hstA⟩)⟩
        · obtain ⟨ci, hf, hpin | hk⟩ := hclos.groupKept r hr hkp hru' a ha
          · exact ⟨ci, hf, Or.inl hpin⟩
          · exact ⟨ci, hf, Or.inr (keptIn_of_storeLe_top hle1' hk)⟩
    have hopsPinned' : ∀ r' ∈ RoleOps.opRoles, Ix.SpecDigest.groupOf r' < g + 1 →
        Ix.Kernel.natOpStoredOk env₁ (.role r') = true := fun r' hr' hlt =>
      RoleOps.natOpStoredOk_mono hext₀₁
        (hpb.facts.opsPinned r' hr' (by have := hnoOpG r' hr'; omega))
    have hnatAddOk' : Ix.SpecDigest.groupOf .natAdd < g + 1 →
        Ix.Kernel.Rules.natAddTyOk (env₁.find? Ix.Kernel.natAddName) = true := fun hlt => by
      have h0 := hpb.facts.natAddOk (by have := hnoOpG .natAdd natAdd_mem_opRoles_top; omega)
      cases hf0 : env₀.find? Ix.Kernel.natAddName with
      | none => rw [hf0] at h0; cases h0
      | some ci0 => rw [hext₀₁.find hf0]; rw [hf0] at h0; exact h0
    exact finish_group_prefix_step_top hall hg6 hg hEc' hext₀₁ (EnvExt.refl env₁) hshapes₁ hb'
      ⟨Reg₁, hinvReg₁, hcomp₁, fun E hE' => hnatAll₁ E (recordsFor_of_storeLe_top hle1' hE')⟩
      hhk₁ hopsPinned' hnatAddOk'
      (fun E hE' => hUp₁ E (recordsFor_of_storeLe_top hle1' hE'))

/-- Induction folding `OrdinaryPrefixBnd` across groups `6..n` (`n ≤ 80`). -/
private theorem ordinary_fold_prefix_groups (hooks : OrdinaryAssemblyHooks.{u})
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {env₆ : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (hall : AllBound t)
    (hStepStores : Binding.RunStepStores calls t E₀)
    (hbase : OrdinaryPrefixBnd.{u} t (· < 6) (Rs 6) env₆)
    (hclos : ∀ g, 6 ≤ g → g < 80 → ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (n : Nat) (h6 : 6 ≤ n) (hn : n ≤ 80) :
    ∃ env, EnvExt env₆ env ∧ OrdinaryPrefixBnd.{u} t (· < n) (Rs n) env := by
  induction h6 with
  | refl => exact ⟨env₆, EnvExt.refl env₆, hbase⟩
  | @step m hm ih =>
    obtain ⟨env, hext, hpb⟩ := ih (by omega)
    obtain ⟨recs, hcl⟩ := hclos m hm (by omega)
    obtain ⟨env', hext', hpb'⟩ :=
      ordinary_group_prefix_step hooks hrun hall hm (by omega) hcl hpb hStepStores
    exact ⟨env', hext.trans hext', hpb'⟩

/-- Widens `OrdinaryPrefixBnd` on groups `0..79` (`· < 80`) to a full `TableWitness` over
`OrdinaryPrefixFacts.{u}` on all groups (`fun _ => True`). -/
theorem ordinaryPrefixWitness_of_bnd {t : RoleTable} {R : Ixon.Env} {env : Env .anon}
    (h : OrdinaryPrefixBnd.{u} t (· < 80) R env) :
    TableWitness.{u} OrdinaryPrefixFacts.{u} t (fun _ => True) R env := by
  have hlen : Ix.SpecDigest.groups.length = 80 := by decide
  have h' : TableWitness.{u} OrdinaryPrefixFacts.{u} t (fun g => g < Ix.SpecDigest.groups.length) R env := by
    rw [hlen]; exact ⟨h.shape, h.facts⟩
  exact h'.of_all_groups fun hf =>
    { facts := ⟨hf.facts.envInv, hf.facts.whole, fun _ _ _ => trivial,
        hf.facts.levelsParams, hf.facts.storedFams, hf.facts.allStored⟩
      reg := hf.reg
      hashKeyed := hf.hashKeyed
      prefixCarried := fun E hE lim hcar _ =>
        hf.prefixCarried E hE lim hcar (fun r _ _ => by
          have hlt := RoleVal.groupOf_lt_80 r; omega)
      shapes :=
        { bool := fun _ => hf.shapes.bool (by rw [hlen]; exact RoleVal.groupOf_lt_80 .bool)
          char := fun _ => hf.shapes.char (by rw [hlen]; exact RoleVal.groupOf_lt_80 .char)
          string := fun _ => hf.shapes.string (by rw [hlen]; exact RoleVal.groupOf_lt_80 .string)
          list := fun _ => hf.shapes.list (by rw [hlen]; exact RoleVal.groupOf_lt_80 .list)
          charOfNat := fun _ => hf.shapes.charOfNat (by rw [hlen]; exact RoleVal.groupOf_lt_80 .charOfNat)
          stringOfList := fun _ => hf.shapes.stringOfList (by rw [hlen]; exact RoleVal.groupOf_lt_80 .stringOfList)
          iff := fun _ => hf.shapes.iff (by rw [hlen]; exact RoleVal.groupOf_lt_80 .iff)
          nonempty := fun _ => hf.shapes.nonempty (by rw [hlen]; exact RoleVal.groupOf_lt_80 .nonempty)
          eqns := fun r h46 _ => hf.shapes.eqns r h46 (by
            have hlt := RoleVal.groupOf_lt_80 r; omega) }
      opsPinned := fun r hr _ => hf.opsPinned r hr (by
        have hlt := RoleVal.groupOf_lt_80 r; omega)
      natAddOk := fun _ => hf.natAddOk (by rw [hlen]; exact RoleVal.groupOf_lt_80 .natAdd) }

/-- **Top-level prefix-threaded binding half**: proves
`SourceSoundBounded (BindingSpecOn.{u} OrdinaryPrefixFacts.{u})` from `OrdinaryAssemblyHooks.{u}`
alone (zero graph, closure, plain-step, twin-step, or role-step hypotheses). -/
theorem ordinary_bindingSpecPrefix_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    SourceSoundBounded (BindingSpecOn.{u} OrdinaryPrefixFacts.{u}) := by
  intro d value heap calls ev hb bytes spec a hde hdig V
  by_cases hcol : V.HashedCollision (bytes :: committedFootprint) calls
  · exact Or.inl hcol
  · rcases ordinaryBindingClaimExport' d value heap calls ev hb bytes spec a hde hdig V with
      hcol' | ⟨tb, t, htb, hadmt, hall, E₀, Rs, hload, hsubC, hsubB, hrun⟩
    · exact Or.inl hcol'
    · have ht : t.check = .ok () :=
        ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadmt).wellFormed
      have hStepStores : Binding.RunStepStores calls t E₀ :=
        Binding.runStepStores_of_noCollision t hrun.collisionFree.runStore hrun.bounded
          (fun _ hx => List.mem_cons_of_mem _ hx) hcol
      have h6 : Rs 6 = IxVM.Refinement.StoreInhabit.basisStore := by
        rw [hrun.rsDef 6]; exact groupStore_six_top calls a t E₀
      have hb6 : OrdinaryBnd.{u} t (· < 6) (Rs 6) TableInhabit.basisEnv :=
        ordinaryBnd_basis_at ht hrun.preludePinned hall (fun x => by rw [h6]) (fun x => by rw [h6])
      have hpf6 : OrdinaryPrefixFacts.{u} t (· < 6) (Rs 6) TableInhabit.basisEnv :=
        ordinaryPrefixFacts_basis_at ht hrun.preludePinned hall (fun x => by rw [h6]) (fun x => by rw [h6])
      obtain ⟨env, -, hpb80⟩ :=
        ordinary_fold_prefix_groups hooks hrun hall hStepStores ⟨hb6.shape, hpf6⟩
          (ordinaryGroupClosures' calls a t E₀ Rs hrun) 80 (by omega) (Nat.le_refl 80)
      have hload80 : LoadedBy calls (Rs 80) :=
        ⟨fun x lc hx => hload.1 x lc (hsubC x lc hx), fun x b hx => hload.2 x b (hsubB x b hx)⟩
      exact Or.inr ⟨tb, t, Rs 80, env, htb, hadmt, hall, hload80, ordinaryPrefixWitness_of_bnd hpb80⟩

/-- **Top-level binding half over `OrdinaryFacts`**: projects
`ordinary_bindingSpecPrefix_of_hooks` directly onto `SourceSoundBounded (BindingSpecOn.{u} OrdinaryFacts.{u})`. -/
theorem ordinary_bindingSpec_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    SourceSoundBounded (BindingSpecOn.{u} OrdinaryFacts.{u}) := by
  intro d value heap calls ev hb bytes spec a hde hdig V
  rcases ordinary_bindingSpecPrefix_of_hooks hooks d value heap calls ev hb bytes spec a hde hdig V with
    hcol | ⟨tb, t, R, env, htb, hadmt, hall, hload, hw⟩
  · exact Or.inl hcol
  · exact Or.inr ⟨tb, t, R, env, htb, hadmt, hall, hload, ⟨hw.shape, hw.facts.toOrdinaryFacts⟩⟩

/-! ## Section 7: Top-Level `CircuitConsistentOn` and `CircuitComposed` -/

/-- **Top-level consistency halves over `OrdinaryPrefixFacts.{u}`** from `OrdinaryAssemblyHooks.{u}`
alone: joins `ordinary_bindingSpecPrefix_of_hooks` and `ordinary_typingSpecPrefix_of_hooks`
through `circuitSound_of_bounded circuitToSource`. -/
theorem ordinary_circuitConsistentOn_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    IxVM.Consistency.CircuitConsistentOn.{u} :=
  ⟨OrdinaryPrefixFacts.{u},
   circuitSound_of_bounded circuitToSource (ordinary_bindingSpecPrefix_of_hooks hooks),
   circuitSound_of_bounded circuitToSource (ordinary_typingSpecPrefix_of_hooks hooks)⟩

/-- **Top-level model-free `IxVM.Consistency.CircuitComposed.{u}`** parameterized ONLY by
`OrdinaryAssemblyHooks.{u}` (zero graph, closure, plain-step, twin-step, or role-step hypotheses). -/
theorem ordinary_circuitComposed_of_hooks (hooks : OrdinaryAssemblyHooks.{u}) :
    IxVM.Consistency.CircuitComposed.{u} :=
  IxVM.Consistency.circuitComposed_of_halves (ordinary_circuitConsistentOn_of_hooks hooks)

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinary_typingStepsPrefix_of_hooks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_typingSpecPrefix_of_hooks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_bindingSpecPrefix_of_hooks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_bindingSpec_of_hooks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitConsistentOn_of_hooks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed_of_hooks [propext, Classical.choice, Quot.sound]
