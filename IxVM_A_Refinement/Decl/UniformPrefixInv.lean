import IxVM_A_Refinement.Decl.UniformNative
import IxVM_A_Refinement.Decl.PrefixLoads
import IxVM_A_Refinement.Decl.PrefixInv
import IxCK.Kernel.Audit.Axioms

/-! # Model-free uniform prefix invariant (`UniformPrefixInv`)

Model-free, channel-7-free prefix invariant built directly over `UniformStoreInv` and
`IxVM_A.Ordinary.UniformEnvInv` (with zero `FullDeclInv`, zero `RecK`, and zero `HasModel`):

1. `UniformCoreCompanions (c : Core.Ctx)`: the 9 role and record companions of `Core.CoreEnvFacts`
   (`natLit`, `strLit`, `natOps`, `natAdd`, `eqStored`, `primEqn`, `quotBasis`, `recMajorRecord`,
   `recRulesNodupAndProj`). `recPlain` and `ruleCtorHead` are discharged unconditionally from
   `UniformStoreInv` (`Clean.noModel` + `store` + `recShape`).
2. `UniformStoreInv.toCoreEnvFacts`: assembles `Core.CoreEnvFacts c` from `UniformStoreInv c.env`,
   `c.t.wf = true`, and `UniformCoreCompanions c` with zero `FullDeclInv`, zero `RecK`, and
   zero `HasModel`.
3. `UniformPrefixInv E t lim env`: bundles `UniformEnvInv.{u} t env`, `env.find? unresolvedKey = none`,
   `UniformCoreCompanions`, and `ScopedLoadFacts`, with `.etaStable`, `.scopedCoreFacts`, `.empty`,
   and `.cons_value` (plus companion preservation helpers across `cons_value`, `BlockRouteJ`,
   `DeclRecTwinRunJ`, `DeclNativeBlockNoRecRunJ`, `DeclNativeNoRecRunJ`, and `DeclNativeRecLateRunJ`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace IxVM.Refinement.Decl

open IxVM.Refinement.Core
open IxVM.Refinement.Decl.Uniform
open IxVM_A.Ordinary (UniformEnvInv UniformEnvInvReg NativeCapsRegComplete
  auxRootSynced_of_declRunJ storeArR_declRunJU)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

universe u

/-! ## Section 1: `UniformCoreCompanions` and `UniformStoreInv.toCoreEnvFacts` -/

/-- The 9 role and record companions of `Core.CoreEnvFacts` not supplied by `UniformStoreInv`.
Under `Clean` (zero `.model` companions), `recPlain` and `ruleCtorHead` are derived directly from
`UniformStoreInv` and need not be carried as companions. -/
structure UniformCoreCompanions (c : Ctx) : Prop where
  natLit : c.inForce .nat → c.inForce .natZero → c.inForce .natSucc →
    Ix.Kernel.natLitSupported c.env = true
  strLit : c.inForce .string → Ix.Kernel.strLitSupported c.env = true
  natOps : ∀ r, c.inForce r → (.role r : KKey) ∈ Ix.Kernel.natPredName :: Ix.Kernel.Rules.natBinOpNames →
    Ix.Kernel.natOpStored c.env (.role r) = true
  natAdd : c.inForce .natAdd → Ix.Kernel.Rules.natAddTyOk (c.env.find? Ix.Kernel.natAddName) = true
  eqStored : c.inForce .eq → ∃ ci, c.env.find? Ix.Kernel.eqName = some ci
  primEqn : (∃ r, 46 ≤ Ix.SpecDigest.groupOf r ∧ c.inForce r) → Core.PrimEqnEnv c.env
  quotBasis : c.inForce .quot → ∀ ci ∈ BasisKind.declsA (md := .anon) .quotK,
    c.env.find? ci.name = some ci
  recMajorRecord : ∀ k cv mI rP rls (p : _root_.Address) us,
    c.env.find? k = some (.recInfo cv mI rP rls) → rls ≠ [] →
    (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
    ∃ cm, Ix.Cert.recordAt c.E p = some cm
  recRulesNodupAndProj : ∀ k cv mI rP rls, c.env.find? k = some (.recInfo cv mI rP rls) →
    (rls.map (·.ctor)).Nodup ∧
    ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
      ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)

namespace Uniform

/-- `CoreEnvFacts.recPlain` directly from `UniformStoreInv` (via `Clean.noModel`). -/
theorem UniformStoreInv.recPlain {env : Ix.Kernel.Env .anon} (h : UniformStoreInv env)
    {k : KKey} {cv cvj : ConstantVal .anon} {mI rP nP nF : Nat} {rls : List (RecRule .anon)}
    {rl : RecRule .anon}
    (hf : env.find? k = some (.recInfo cv mI rP rls))
    (hrl : rl ∈ rls) (hfire : rl.fire = .plain)
    (hc : env.find? rl.ctor = some (.ctorInfo cvj nP nF)) :
    ∃ D T, piDomAt mI cv.type = some D ∧
      D.getAppFn = .const T (cvj.levelParams.map .param) ∧
      D.getAppArgs.take nP = (List.range nP).map (fun i => .bvar (mI - 1 - i)) ∧
      D.getAppArgs.drop nP = (List.range (mI - rP)).map (fun i => .bvar (mI - rP - 1 - i)) := by
  have hnm : ¬ HasModel env k := h.clean.noModel k
  have hnP_eq : nP = rl.ctorParams := (h.store.ruleCtor_arity hf hrl hc).1
  obtain ⟨pre, D, body, bm, T, hst, hfn, htake⟩ := h.store.recPlain hf hrl hfire hc
  obtain ⟨bs', D', B', m', hst', hdrop⟩ := (h.recShape k cv mI rP rls hf).plainIdx hnm rl hrl hfire
  rw [hst] at hst'
  injection Option.some.inj hst' with _ heq
  injection heq with hD_eq _ _
  subst hD_eq
  rw [← hnP_eq] at hdrop
  exact ⟨D, T, (piDomAt_eq_some_iff mI cv.type D).mpr ⟨pre, body, bm, hst⟩, hfn, htake, hdrop⟩

/-- `RuleCtorHeadFact` directly from `UniformStoreInv` (via `Clean.noModel`). -/
theorem UniformStoreInv.ruleCtorHead (E : Ixon.Env) {env : Ix.Kernel.Env .anon}
    (h : UniformStoreInv env) : RuleCtorHeadFact E env := by
  intro k cv mI rP rls hf
  refine Or.inl fun rl cvj nP nF T us hrl hc hdom => ?_
  obtain ⟨D, hpD, hfn⟩ := Option.map_eq_some_iff.mp hdom
  obtain ⟨pre, body, bm, hst⟩ := (piDomAt_eq_some_iff mI cv.type D).mp hpD
  exact (h.recShape k cv mI rP rls hf).ctorHead (h.clean.noModel k) rl hrl cvj nP nF hc
    pre D body bm hst T us hfn

/-- Assembles `Core.CoreEnvFacts c` from `UniformStoreInv c.env`, table well-formedness, and
`UniformCoreCompanions c` (zero `FullDeclInv`, zero `RecK`, zero `HasModel`). -/
theorem UniformStoreInv.toCoreEnvFacts {c : Ctx} (hS : UniformStoreInv c.env)
    (htwf : c.t.wf = true) (hR : UniformCoreCompanions c) : CoreEnvFacts c where
  tableWf := htwf
  storeClosed := hS.store.storeClosed
  thmTyped := hS.thmTyped
  natLit := hR.natLit
  strLit := hR.strLit
  natOps := hR.natOps
  natAdd := hR.natAdd
  eqStored := hR.eqStored
  primEqn := hR.primEqn
  recRules := fun k cv mI rP rls hf =>
    let ⟨hnodup, hprj⟩ := hR.recRulesNodupAndProj k cv mI rP rls hf
    ⟨hnodup, fun _ hrl => hS.store.recRules_fire hf hrl, hprj⟩
  recPlain := fun _ _ _ _ _ _ _ _ _ hf hrl hfire hc => hS.recPlain hf hrl hfire hc
  store := hS.store
  recMajorRecord := hR.recMajorRecord
  ruleCtorHead := hS.ruleCtorHead c.E
  quotBasis := hR.quotBasis
  recEta := fun k cv mI rP rl hf => (hS.recShape k cv mI rP [rl] hf).eta rl List.mem_cons_self
  recArity := fun _ _ _ _ _ hf _ hrl => hS.store.recArity hf hrl
  ruleCtorArity := fun _ _ _ _ _ hf _ hrl _ _ _ hc => hS.store.ruleCtor_arity hf hrl hc
  tableCtorArity := fun _ _ _ hp _ _ _ hc => hS.store.tableCtor_arity hp hc
  familyArity := fun _ _ _ hf => hS.store.familyArity hf

end Uniform

/-! ## Section 2: `UniformCoreCompanions` initialization and step preservation -/

theorem uniformCoreCompanions_of_empty {c : Ctx} (henv : ∀ k, c.env.find? k = none)
    (hnf : ∀ r, ¬ c.inForce r) : UniformCoreCompanions c where
  natLit := fun h _ _ => absurd h (hnf _)
  strLit := fun h => absurd h (hnf _)
  natOps := fun r h _ => absurd h (hnf r)
  natAdd := fun h => absurd h (hnf _)
  eqStored := fun h => absurd h (hnf _)
  primEqn := fun ⟨r, _, h⟩ => absurd h (hnf r)
  quotBasis := fun h => absurd h (hnf _)
  recMajorRecord := fun _ _ _ _ _ _ _ hf _ _ => by rw [henv] at hf; exact nomatch hf
  recRulesNodupAndProj := fun _ _ _ _ _ hf => by rw [henv] at hf; exact nomatch hf

theorem uniformCoreCompanions_empty (E : Ixon.Env) (t : Ix.Kernel.RoleTable) :
    UniformCoreCompanions ⟨E, Ix.Kernel.Env.empty, t, some 0⟩ :=
  uniformCoreCompanions_of_empty (fun _ => rfl) (not_inForce_of_lim_zero rfl)

/-- Generic extension preservation for `UniformCoreCompanions`: role fields are monotone along
any `EnvExt`, and recursor fields need only be checked on newly installed recursors. -/
theorem UniformCoreCompanions.of_envExt {c : Ctx} (h : UniformCoreCompanions c)
    {env₂ : Ix.Kernel.Env .anon} (hext : Ix.Kernel.EnvExt c.env env₂)
    (hnewMajor : ∀ k cv mI rP rls (p : _root_.Address) us,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none → rls ≠ [] →
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      ∃ cm, Ix.Cert.recordAt c.E p = some cm)
    (hnewRules : ∀ k cv mI rP rls,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none →
      (rls.map (·.ctor)).Nodup ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ where
  natLit := fun h1 h2 h3 => hext.natLitSupported_mono (h.natLit h1 h2 h3)
  strLit := fun h1 => hext.strLitSupported_mono (h.strLit h1)
  natOps := fun r hr hm => hext.natOpStored_mono (h.natOps r hr hm)
  natAdd := fun h1 => hext.opt_mono (p := Ix.Kernel.Rules.natAddTyOk) (h.natAdd h1) rfl
  eqStored := fun h1 => let ⟨ci', hci'⟩ := h.eqStored h1; ⟨ci', hext.find hci'⟩
  primEqn := fun h1 => (h.primEqn h1).weaken hext
  quotBasis := fun h1 ci' hm => hext.find (h.quotBasis h1 ci' hm)
  recMajorRecord := fun k cv mI rP rls p us hf hne hdom => by
    cases hf0 : c.env.find? k with
    | none => exact hnewMajor k cv mI rP rls p us hf hf0 hne hdom
    | some ci =>
      have hf' := hext.find hf0
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact h.recMajorRecord k cv mI rP rls p us hf0 hne hdom
  recRulesNodupAndProj := fun k cv mI rP rls hf => by
    cases hf0 : c.env.find? k with
    | none => exact hnewRules k cv mI rP rls hf hf0
    | some ci =>
      have hf' := hext.find hf0
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact h.recRulesNodupAndProj k cv mI rP rls hf0

/-- Any `EnvExt` that adds no new recursors preserves `UniformCoreCompanions` automatically. -/
theorem UniformCoreCompanions.of_noNewRec {c : Ctx} (h : UniformCoreCompanions c)
    {env₂ : Ix.Kernel.Env .anon} (hext : Ix.Kernel.EnvExt c.env env₂)
    (hnoRec : NewSat c.env env₂ (fun x => ∀ cv mI rP rls, x ≠ .recInfo cv mI rP rls)) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_envExt hext
    (fun k cv mI rP rls _ _ hf hnone _ _ => by
      rcases hnoRec k _ hf with hold | hne
      · rw [hnone] at hold; exact nomatch hold
      · exact absurd rfl (hne cv mI rP rls))
    (fun k cv mI rP rls hf hnone => by
      rcases hnoRec k _ hf with hold | hne
      · rw [hnone] at hold; exact nomatch hold
      · exact absurd rfl (hne cv mI rP rls))

/-- Storing a fresh non-recursor, non-projection-table constant preserves `UniformCoreCompanions`. -/
theorem UniformCoreCompanions.cons_value {c : Ctx} (h : UniformCoreCompanions c)
    {ci : ConstantInfo .anon}
    (hfresh : c.env.find? ci.name = none)
    (hnt : ∀ T : KKey, ci.name ≠ Ix.Kernel.projTableName T)
    (hrec : ∀ cv mI rP rls, ci ≠ .recInfo cv mI rP rls) :
    UniformCoreCompanions ⟨c.E, ⟨ci :: c.env.consts⟩, c.t, c.lim⟩ :=
  h.of_noNewRec (Ix.Kernel.EnvExt.cons hfresh (fun _ => hnt _)) (NewSat.cons hrec)

/-- Route 1 (`DeclNativeBlockNoRecRunJ`) adds no recursors and preserves `UniformCoreCompanions`. -/
theorem UniformCoreCompanions.of_nativeBlockNoRec {c : Ctx} (h : UniformCoreCompanions c)
    {p₀ : NativeParts .anon} {env₂ : Ix.Kernel.Env .anon}
    (hrun : DeclNativeBlockNoRecRunJ rulesJ c.env p₀ env₂) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_noNewRec (declNativeBlockNoRecRunJ_envExt hrun)
    (nativeBlockNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun)

/-- Route 2 (`DeclNativeNoRecRunJ`) adds no recursors and preserves `UniformCoreCompanions`. -/
theorem UniformCoreCompanions.of_nativeNoRec {c : Ctx} (h : UniformCoreCompanions c)
    {p₀ : NativeParts .anon} {env₂ : Ix.Kernel.Env .anon}
    (hrun : DeclNativeNoRecRunJ rulesJ c.env p₀ env₂) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_noNewRec (declNativeNoRecRunJ_envExt hrun)
    (nativeNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun)

/-- Uniform block route (`BlockRouteJ rulesJ`) preserves `UniformCoreCompanions` given the
two record-correspondence checks on its newly installed recursors. -/
theorem UniformCoreCompanions.of_blockRouteJ {c : Ctx} (h : UniformCoreCompanions c)
    {block : List (ConstantInfo .anon)} {nP : Nat} {env₂ : Ix.Kernel.Env .anon}
    (hroute : BlockRouteJ rulesJ c.env block nP env₂)
    (hnewMajor : ∀ k cv mI rP rls (p : _root_.Address) us,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none → rls ≠ [] →
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      ∃ cm, Ix.Cert.recordAt c.E p = some cm)
    (hnewRules : ∀ k cv mI rP rls,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none →
      (rls.map (·.ctor)).Nodup ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_envExt (blockRouteJ_envExt hroute) hnewMajor hnewRules

/-- Twin recursor block (`DeclRecTwinRunJ rulesJ`) preserves `UniformCoreCompanions` given the
two record-correspondence checks on its newly installed recursors. -/
theorem UniformCoreCompanions.of_declRecTwinRunJ {c : Ctx} (h : UniformCoreCompanions c)
    {block : List (ConstantInfo .anon)} {env₂ : Ix.Kernel.Env .anon}
    (hstep : DeclRecTwinRunJ rulesJ c.env block env₂)
    (hnewMajor : ∀ k cv mI rP rls (p : _root_.Address) us,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none → rls ≠ [] →
      (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      ∃ cm, Ix.Cert.recordAt c.E p = some cm)
    (hnewRules : ∀ k cv mI rP rls,
      env₂.find? k = some (.recInfo cv mI rP rls) → c.env.find? k = none →
      (rls.map (·.ctor)).Nodup ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_envExt (declRecTwinRunJ_envExt hstep) hnewMajor hnewRules

/-- Route 3 (`DeclNativeRecLateRunJ rulesJ`) preserves `UniformCoreCompanions` given the
two record-correspondence checks on its newly installed recursor. -/
theorem UniformCoreCompanions.of_nativeRecLate {c : Ctx} (h : UniformCoreCompanions c)
    {fam : NativeFam .anon} {cvR : ConstantVal .anon} {mI rP : Nat}
    {rules : List (RecRule .anon)} {env₂ : Ix.Kernel.Env .anon}
    (hrun : DeclNativeRecLateRunJ rulesJ c.env fam cvR mI rP rules env₂)
    (hnewMajor : ∀ k cv mI' rP' rls' (p : _root_.Address) us,
      env₂.find? k = some (.recInfo cv mI' rP' rls') → c.env.find? k = none → rls' ≠ [] →
      (piDomAt mI' cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      ∃ cm, Ix.Cert.recordAt c.E p = some cm)
    (hnewRules : ∀ k cv mI' rP' rls',
      env₂.find? k = some (.recInfo cv mI' rP' rls') → c.env.find? k = none →
      (rls'.map (·.ctor)).Nodup ∧
      ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt mI' cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
        ∀ j rl, rls'[j]? = some rl → rl.ctor = c.κ (cprjAddr ip.block ip.idx.toNat j)) :
    UniformCoreCompanions ⟨c.E, env₂, c.t, c.lim⟩ :=
  h.of_envExt (declNativeRecLateRunJ_envExt hrun) hnewMajor hnewRules

/-! ## Section 3: `UniformPrefixInv` -/

/-- Model-free, channel-7-free standing prefix invariant over `UniformEnvInv`,
`UniformCoreCompanions`, and `ScopedLoadFacts`. -/
structure UniformPrefixInv (E : Ixon.Env) (t : Ix.Kernel.RoleTable)
    (lim : Option Nat) (env : Ix.Kernel.Env .anon) : Prop where
  envInv : UniformEnvInv.{u} t env
  unresolved : env.find? Core.unresolvedKey = none
  companions : UniformCoreCompanions ⟨E, env, t, lim⟩
  loads : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E, env, t, lim⟩)

/-- Model-free `EtaStable` directly from `UniformPrefixInv` (via `UniformEtaExtra.etaStable`). -/
theorem UniformPrefixInv.etaStable {E : Ixon.Env} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {env : Ix.Kernel.Env .anon} (h : UniformPrefixInv.{u} E t lim env) :
    Decl.EtaStable env :=
  h.envInv.etaExtra.etaStable

/-- Scoped core environment and load facts directly from `UniformPrefixInv` (zero `FullDeclInv`,
zero `RecK`, zero `HasModel`). -/
theorem UniformPrefixInv.scopedCoreFacts {E : Ixon.Env} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {env : Ix.Kernel.Env .anon} (h : UniformPrefixInv.{u} E t lim env) :
    Core.ScopedCoreFacts (Core.Ctx.stored ⟨E, env, t, lim⟩) :=
  ⟨h.envInv.storeInv.toCoreEnvFacts (c := ⟨E, env, t, lim⟩) h.envInv.tableWf h.companions,
    h.loads⟩

/-- A stored constructor's inductive is stored, in the table's keying. -/
theorem UniformPrefixInv.ctor_ind_stored {E : Ixon.Env} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {env : Ix.Kernel.Env .anon} (h : UniformPrefixInv.{u} E t lim env)
    {b : _root_.Address} {i j : Nat} {cv : ConstantVal .anon} {nP nF : Nat}
    (hb : HashedBlockAt E b)
    (hf : env.find? (keyOf t (cprjAddr b i j)) = some (.ctorInfo cv nP nF)) :
    ∃ ci, env.find? (keyOf t (iprjAddr b i)) = some ci := by
  have hk : (Ctx.stored ⟨E, env, t, lim⟩).κ (cprjAddr b i j) = keyOf t (cprjAddr b i j) :=
    Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hf
  have hr := h.loads.ctorIndRes b i j cv nP nF hb (by rw [hk]; exact hf)
  exact Ctx.stored_key_ne hr (iprjAddr_not_marker _ _)

/-- `UniformPrefixInv` holds at `Env.empty` under limit `some 0`. -/
theorem UniformPrefixInv.empty {E : Ixon.Env} (hdec : Ingress.EnvDecoded E)
    {t : Ix.Kernel.RoleTable} (htwf : t.wf = true) :
    UniformPrefixInv.{u} E t (some 0) Ix.Kernel.Env.empty where
  envInv := UniformEnvInv.empty htwf
  unresolved := rfl
  companions := uniformCoreCompanions_empty E t
  loads := storedLoads_of_empty (c := ⟨E, Ix.Kernel.Env.empty, t, some 0⟩) hdec (fun _ => rfl)
    (not_inForce_of_lim_zero rfl)

private theorem nodup_cons_of_fresh_up {env : Ix.Kernel.Env .anon} {cn : ConstantInfo .anon}
    (hnd : (env.consts.map (·.name)).Nodup) (hfresh : env.find? cn.name = none) :
    ((cn :: env.consts).map (·.name)).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, hnd⟩
  obtain ⟨ci, hci, hnm⟩ := List.mem_map.mp hmem
  have hs : (env.find? cn.name).isSome = true := by
    unfold Ix.Kernel.Env.find?
    exact List.find?_isSome.mpr ⟨ci, hci, by simpa using hnm⟩
  rw [hfresh] at hs; exact nomatch hs

private theorem isModelAux_false_of_keyOf_up {t : Ix.Kernel.RoleTable} {a : _root_.Address}
    {ci : ConstantInfo .anon} (h : ci.name = keyOf t a) :
    IxVM.Consistency.isModelAux ci = false := by
  unfold IxVM.Consistency.isModelAux
  rw [h]
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> rfl

/-- Storing a fresh value constant (`defnInfo`, `thmInfo`, or `axiomInfo`) along a
`DeclRunJ rulesJ (BlockRouteJ rulesJ env)` step preserves `UniformPrefixInv`. -/
theorem UniformPrefixInv.cons_value {E : Ixon.Env} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {env : Ix.Kernel.Env .anon} (h : UniformPrefixInv.{u} E t lim env)
    {cn : ConstantInfo .anon} {a₀ : _root_.Address} {d : Declaration .anon}
    (hname : cn.name = keyOf t a₀)
    (hfresh : env.find? cn.name = none)
    (hnt : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T)
    (hind : ∀ cv caps, cn ≠ .indInfo cv caps)
    (hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF)
    (hrec : ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls)
    (hproj : ∀ tbl, cn ≠ .projInfo tbl)
    (hnonAux : DeclNonAux d)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d ⟨cn :: env.consts⟩)
    (hreload : ReloadsAs E t ⟨cn :: env.consts⟩ cn) :
    UniformPrefixInv.{u} E t lim ⟨cn :: env.consts⟩ where
  envInv :=
    let ⟨Reg, hReg, hComp⟩ := h.envInv.reg
    { reg := ⟨Reg, fun V _ => (hReg V).step hnonAux hrun, hComp.of_declRunJ hrun⟩
      storeInv := h.envInv.storeInv.step hnonAux hrun
      clean := fun ci hci => by
        rcases List.mem_cons.mp hci with rfl | hold
        · exact isModelAux_false_of_keyOf_up hname
        · exact h.envInv.clean ci hold
      nodup := nodup_cons_of_fresh_up h.envInv.nodup hfresh
      tableWf := h.envInv.tableWf
      etaExtra := h.envInv.etaExtra.of_declRunJ hrun
      auxSynced := auxRootSynced_of_declRunJ h.envInv.auxSynced hnonAux hrun
      lvClauses := ⟨thmLevels_declRunJU h.envInv.lvClauses.1 hrun,
        storeArR_declRunJU h.envInv.storeInv.store h.envInv.lvClauses.2 hrun⟩ }
  unresolved := by
    have hne : cn.name ≠ unresolvedKey := by rw [hname]; exact Resolved.ne
    show (⟨cn :: env.consts⟩ : Ix.Kernel.Env .anon).find? unresolvedKey = none
    rw [Ix.Kernel.Env.find?_cons, ite_eq_right hne]
    exact h.unresolved
  companions := h.companions.cons_value hfresh hnt hrec
  loads := storedLoads_cons_value (c := ⟨E, env, t, lim⟩) h.loads hname hfresh hnt hind
    hctor hproj h.etaStable hreload

end IxVM.Refinement.Decl

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.recPlain [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.ruleCtorHead [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.toCoreEnvFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformCoreCompanions.cons_value [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformCoreCompanions.of_nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformCoreCompanions.of_nativeNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformPrefixInv.etaStable [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformPrefixInv.scopedCoreFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformPrefixInv.empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.UniformPrefixInv.cons_value [propext, Classical.choice, Quot.sound]
