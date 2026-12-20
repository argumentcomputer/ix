import IxVM_A_Refinement.Ordinary.ScopedCtxLift
import IxVM_A_Refinement.Ordinary.OrdinaryFamilyStep
import IxVM_A_Refinement.Decl.DeclsGlue
import IxVM_A_Refinement.Ingress.Records
import IxVM_A_Refinement.StatementRel.LoadedReadsWalked

/-! # Concrete `ScopedCtx` lift instances (`ScopedLiftInstances`)

Discharges the four remaining `ScopedCtx` lifting obligations of `OrdinaryFamilyStep`:
1. **`EtaStable`** on `cS.env` (from `Decl.EtaShape` and from `Decl.Uniform.Inv` + zero-field shape),
   and lifting `EtaStable` across `consBlockInds`, `consBlockCtors`, and `consBlockRecsT`.
2. **`NewLoads` for `consBlockInds`** (plus `hwf₁` from `FormerOk` / `BlockIndsRunJ`).
3. **`NewLoads` for `consBlockCtors`** (plus `hwf₂` from `BlockCtorsRunJ`).
4. **`NewRecEnvFacts` and `NewRecLoads` for `consBlockRecsT`**. -/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Refinement.Core
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! ## Section 1: `EtaStable` constructors and staged preservation -/

/-- `EtaStable` directly from `Decl.EtaShape`. -/
theorem etaStable_of_etaShape {env : Env .anon} (h : Decl.EtaShape env) : EtaStable env := by
  intro T kc cvT cvc caps nP nF hT heta hctor hkc env' hext d us args ty hlen hcl hinf
  obtain ⟨_, hshape⟩ := h T cvT caps hT heta
  obtain ⟨hnd, _, _, _, cbs, hstrip⟩ := hshape kc cvc nP nF hctor hkc
  exact Decl.etaType_of_closed_stored (hext.find hkc) hnd hstrip hlen hcl hinf

/-- `EtaStable` from `Decl.Uniform.Inv V env`: every η-capable family with `0 < caps.etaFields`
is discharged directly from `inv.etaTowers` and `EnvModelM.storedTables`; only the zero-field
constructor shape and constructor `levelParams.Nodup` are needed as residual inputs. -/
theorem etaStable_of_uniformInv {V : Type _} [SetTheory V] {env : Env .anon}
    (inv : Decl.Uniform.Inv V env)
    (hnd : ∀ kc cvc nP nF, env.find? kc = some (.ctorInfo cvc nP nF) → cvc.levelParams.Nodup)
    (hzero : ∀ T kc cvT cvc caps nP nF,
      env.find? T = some (.indInfo cvT caps) → caps.eta = true → caps.etaFields = 0 →
      caps.etaCtor = some kc → env.find? kc = some (.ctorInfo cvc nP nF) →
      ∃ cbs, cvc.type.stripPis (nP + nF) = some (cbs,
        Expr.mkAppN (.const T (cvc.levelParams.map .param)) (Ix.Kernel.structPsAt nF nP))) :
    EtaStable env := by
  obtain ⟨⟨mp, _, _⟩, _⟩ := inv.model
  have htabs : Ix.Kernel.Open.StoredTables env := Ix.Kernel.Open.EnvModelM.storedTables mp
  intro T kc cvT cvc caps nP nF hT heta hctor hkc env' hext d us args ty hlen hcl hinf
  have hndC : cvc.levelParams.Nodup := hnd kc cvc nP nF hkc
  cases hnfCap : caps.etaFields with
  | zero =>
    obtain ⟨cbs, hstrip⟩ := hzero T kc cvT cvc caps nP nF hT heta hnfCap hctor hkc
    exact Decl.etaType_of_closed_stored (hext.find hkc) hndC hstrip hlen hcl hinf
  | succ k =>
    have htow : Ix.Kernel.towerSlotsAll env T (k + 1) = true := by
      rw [← hnfCap]; exact inv.etaTowers T cvT caps hT heta
    have h0 : (env.findProj? T 0).isSome = true := by
      unfold Ix.Kernel.towerSlotsAll at htow
      have hmem : (0 : Nat) ∈ List.range (k + 1) := List.mem_range.mpr (Nat.zero_lt_succ k)
      exact (List.all_eq_true.mp htow) 0 hmem
    obtain ⟨entry, hP⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨_, _, hTtab, hCtab⟩ := htabs T 0 entry hP
    obtain ⟨cvT', caps', hciEq, hetaTab⟩ := hTtab _ hT
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj hciEq
    obtain ⟨hctorEq, _, _, _⟩ := hetaTab heta
    have hkcEq : entry.ctor = kc := Option.some.inj (hctorEq.symm.trans hctor)
    rw [← hkcEq] at hkc
    obtain ⟨rfl, rfl, hlpsEq, cbs, hstrip⟩ := hCtab cvc nP nF hkc
    rw [← hlpsEq] at hstrip
    have hstrip' : cvc.type.stripPis (entry.numParams + entry.numFields) =
        some (cbs, Expr.mkAppN (.const T (cvc.levelParams.map .param))
          (Ix.Kernel.structPsAt entry.numFields entry.numParams)) := by
      simpa [Ix.Kernel.structPsAt, Nat.add_comm] using hstrip
    exact Decl.etaType_of_closed_stored (hext.find (by rw [← hkcEq]; exact hkc)) hndC hstrip'
      hlen hcl hinf

private theorem find?_append_cases_inst {env : Env .anon} {added : List (ConstantInfo .anon)}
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

private theorem consBlockInds_added_idx (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockInds p₁ isRec cvTas i env = ⟨added ++ env.consts⟩) ∧
        (∀ ci ∈ added, ∃ j, ∃ hj : j < cvTas.length,
          ci = .indInfo (cvTas[j]'hj) (blockCapsAt p₁ (i + j) isRec))
  | [], _ => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | cv :: rest, i => by
    obtain ⟨added', heq', hmem'⟩ := consBlockInds_added_idx p₁ isRec rest (i + 1)
    refine ⟨added' ++ [.indInfo cv (blockCapsAt p₁ i isRec)], fun env => ?_, fun ci hci => ?_⟩
    · simp only [consBlockInds, heq', List.append_assoc, List.singleton_append]
    · rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := hmem' ci h1
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        simp [Nat.add_comm, Nat.add_left_comm]
      · simp only [List.mem_singleton] at h2
        exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩

/-- **Stage 1 `EtaStable` preservation (`env` → `consBlockInds p₁ isRec cvTas 0 env`)**:
newly added formers have their η-constructors still fresh in `env₁`, and old formers cannot gain
a new constructor from `consBlockInds`. -/
theorem etaStable_consBlockInds {env : Env .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)}
    (heta : EtaStable env)
    (hext : EnvExt env (consBlockInds p₁ isRec cvTas 0 env))
    (hfreshC : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors,
      (consBlockInds p₁ isRec cvTas 0 env).find? c.1.name = none) :
    EtaStable (consBlockInds p₁ isRec cvTas 0 env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockInds_added_idx p₁ isRec cvTas 0
  rw [heq] at hext hfreshC ⊢
  intro T kc cvT cvc caps nP nF hT hcap hctor hkc env' hext'
  rcases find?_append_cases_inst hT with hTnew | hTold
  · obtain ⟨j, hj, hciEq⟩ := hmem _ hTnew
    obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj hciEq
    simp only [Nat.zero_add] at hcap hctor
    unfold blockCapsAt at hcap hctor
    cases hget : p₁.members[j]? with
    | none =>
      have hdef : p₁.members.getD j default = default := by simp [List.getD, hget]
      rw [hdef] at hcap
      cases hcap
    | some ms =>
      have hmsEq : p₁.members.getD j default = ms := by simp [List.getD, hget]
      rw [hmsEq] at hcap hctor
      cases hcs : ms.ctors with
      | nil => simp [hcs] at hcap
      | cons c rest =>
        cases rest with
        | nil =>
          simp only [hcs] at hctor
          have hkcEq : c.1.name = kc := Option.some.inj hctor
          have hmsMem : ms ∈ p₁.members := List.mem_of_getElem? hget
          have hcMem : c ∈ ms.ctors := by rw [hcs]; exact List.mem_cons_self
          have hnone := hfreshC ms hmsMem c hcMem
          rw [hkcEq, hkc] at hnone
          cases hnone
        | cons _ _ => simp [hcs] at hcap
  · rcases find?_append_cases_inst hkc with hCnew | hCold
    · obtain ⟨_, _, hciEq⟩ := hmem _ hCnew
      cases hciEq
    · exact heta T kc cvT cvc caps nP nF hTold hcap hctor hCold env' (hext.trans hext')

private theorem levelParam_nodup_to_nodup :
    ∀ {ns : List LevelParam}, LevelParam.nodup ns = true → ns.Nodup
  | [], _ => .nil
  | n :: ns, h => by
    simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨?_, levelParam_nodup_to_nodup h.2⟩
    intro hm
    have hc : ns.contains n = true := List.contains_iff_mem.mpr hm
    rw [hc] at h
    cases h.1

private theorem constantValCheckJ_props {J : Judgements .anon}
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (h : ConstantValCheckJ J env cv cvA) :
    env.find? cv.name = none ∧
    cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧
    cvA.levelParams.Nodup ∧
    cv.type.hasFvar = false ∧
    cv.type.looseBVarsBounded 0 = true ∧
    cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
    cvA.type.constsResolve env = true ∧
    J.annot env 0 cv.type cvA.type := by
  obtain ⟨hfr, -, -, hnd, hlbb, hfv, tyA, -, -, hann, hlps, hres, -, -, hcvEq⟩ := h.inv
  subst hcvEq
  exact ⟨hfr, rfl, rfl, levelParam_nodup_to_nodup hnd, hfv, hlbb, hlps, hres, hann⟩

private theorem consBlockCtors_find?_mem {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon},
      ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup →
      ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
        (consBlockCtors nP ctorsAs env).find? x.1.name = some (.ctorInfo x.1 nP x.2) := by
  have hsum : ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon},
      (cs.map (·.1.name)).Nodup →
      ∀ x ∈ cs, (consSumCtors nP cs env).find? x.1.name = some (.ctorInfo x.1 nP x.2) := by
    intro cs
    induction cs with
    | nil => intro _ _ _ hx; cases hx
    | cons y ys ih =>
      intro env hnd x hx
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold consSumCtors
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hnot : x.1.name ∉ ys.map (·.1.name) := hnd.1
        have hkeep : ∀ {zs : List (ConstantVal .anon × Nat)} {e : Env .anon},
            x.1.name ∉ zs.map (·.1.name) →
            (consSumCtors nP zs e).find? x.1.name = e.find? x.1.name := by
          intro zs
          induction zs with
          | nil => intro _ _; rfl
          | cons z zs ihz =>
            intro e hnz
            simp only [List.map_cons, List.mem_cons, not_or] at hnz
            unfold consSumCtors
            rw [ihz hnz.2, Env.find?_cons]
            have hne : z.1.name ≠ x.1.name := Ne.symm hnz.1
            simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]
        rw [hkeep hnot, Env.find?_cons]
        simp [ConstantInfo.name, ConstantInfo.toConstantVal]
      · exact ih hnd.2 x hmem
  have hkeepBlock : ∀ {css : List (List (ConstantVal .anon × Nat))} {e : Env .anon} {k : Key .anon},
      k ∉ (css.map (·.map (·.1.name))).flatten →
      (consBlockCtors nP css e).find? k = e.find? k := by
    intro css
    induction css with
    | nil => intro _ _ _; rfl
    | cons cs rest ih =>
      intro e k hnk
      simp only [List.map_cons, List.flatten_cons, List.mem_append, not_or] at hnk
      unfold consBlockCtors
      rw [ih hnk.2]
      have hkeepSum : ∀ {zs : List (ConstantVal .anon × Nat)} {e' : Env .anon},
          k ∉ zs.map (·.1.name) →
          (consSumCtors nP zs e').find? k = e'.find? k := by
        intro zs
        induction zs with
        | nil => intro _ _; rfl
        | cons z zs ihz =>
          intro e' hnz
          simp only [List.map_cons, List.mem_cons, not_or] at hnz
          unfold consSumCtors
          rw [ihz hnz.2, Env.find?_cons]
          have hne : z.1.name ≠ k := Ne.symm hnz.1
          simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]
      exact hkeepSum hnk.1
  intro ctorsAs
  induction ctorsAs with
  | nil => intro _ _ _ hcs; cases hcs
  | cons cs rest ih =>
    intro env hnd cs' hcs' x hx
    simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
    unfold consBlockCtors
    rcases List.mem_cons.mp hcs' with rfl | hmem
    · have hnot : x.1.name ∉ (rest.map (·.map (·.1.name))).flatten :=
        fun hm => hnd.2.2 x.1.name (List.mem_map_of_mem hx) x.1.name hm rfl
      rw [hkeepBlock hnot]
      exact hsum hnd.1 x hx
    · exact ih hnd.2.1 cs' hmem x hx

private theorem etaStable_consBlockCtors_aux {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (heta : EtaStable env)
    (hext₁ : EnvExt env (consBlockInds p₁ isRec cvTas 0 env))
    (hext₂ : EnvExt (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (hnoOldEta : ∀ T cvT caps kc,
      env.find? T = some (.indInfo cvT caps) → caps.eta = true → caps.etaCtor = some kc →
      ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.name ≠ kc)
    (hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hcvNames : ∀ i (hi : i < p₁.members.length),
      (cvTas[i]'(hcvLen ▸ hi)).name = p₁.members[i].cvT.name)
    (hctorsLps : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₁.lps)
    (hCtors : BlockCtorsRunJ rulesJ env (consBlockInds p₁ isRec cvTas 0 env) p₁
      (p₁.members.zip cvTas) ctorsAs sortsss) :
    EtaStable (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)) := by
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  obtain ⟨added₁, heq₁, hmem₁⟩ := consBlockInds_added_idx p₁ isRec cvTas 0
  obtain ⟨added₂, heq₂, hmem₂⟩ := consBlockCtors_added p₁.nP ctorsAs
  intro T kc cvT cvc caps nP nF hT hcap hctor hkc env' hext' d us args ty hlen hcl hinf
  have hT_env₁ : env₁.find? T = some (.indInfo cvT caps) := by
    rw [heq₂] at hT
    rcases find?_append_cases_inst hT with hnew | hold
    · obtain ⟨_, _, _, _, he⟩ := hmem₂ _ hnew; cases he
    · exact hold
  have hT_split : ConstantInfo.indInfo cvT caps ∈ added₁ ∨ env.find? T = some (.indInfo cvT caps) := by
    have hT' : (⟨added₁ ++ env.consts⟩ : Env .anon).find? T = some (.indInfo cvT caps) := by
      simpa [env₁, heq₁] using hT_env₁
    exact find?_append_cases_inst hT'
  rcases hT_split with hTnew | hTold
  · -- New inductive member `j` from `consBlockInds`
    obtain ⟨j, hj, hciEq⟩ := hmem₁ _ hTnew
    obtain ⟨hcvTEq, rfl⟩ := ConstantInfo.indInfo.inj hciEq
    simp only [Nat.zero_add] at hcap hctor
    have hjM : j < p₁.members.length := hcvLen ▸ hj
    have hmsEq : p₁.members.getD j default = p₁.members[j]'hjM := by
      simp [List.getD, List.getElem?_eq_getElem hjM]
    unfold blockCapsAt at hcap hctor
    rw [hmsEq] at hcap hctor
    cases hcs : (p₁.members[j]'hjM).ctors with
    | nil => simp [hcs] at hcap
    | cons c rest =>
      cases rest with
      | cons _ _ => simp [hcs] at hcap
      | nil =>
        simp only [hcs, Bool.and_eq_true, beq_iff_eq] at hcap hctor
        have hnIdx0 : (p₁.members[j]'hjM).nIdx = 0 := hcap.1.1
        have hkcEq : c.1.name = kc := Option.some.inj hctor
        have hzip : (p₁.members.zip cvTas)[j]? = some (p₁.members[j]'hjM, cvTas[j]'hj) := by
          have hjz : j < (p₁.members.zip cvTas).length := by rw [List.length_zip]; omega
          rw [List.getElem?_eq_getElem hjz, List.getElem_zip]
        obtain ⟨ctorsA, sortss, hctorsA, _, hdeclCtors⟩ := hCtors.2.2 j _ hzip
        have hlenC : ctorsA.length = 1 := by rw [hdeclCtors.1, hcs]; rfl
        obtain ⟨cA, hcA_eq⟩ : ∃ cA, ctorsA = [cA] := by
          cases ctorsA with
          | nil => simp at hlenC
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp at hlenC
        have hc0 : (p₁.members[j]'hjM).ctors[0]? = some c := by simp [hcs]
        have hcA0 : ctorsA[0]? = some cA := by simp [hcA_eq]
        obtain ⟨hnF_eq, sorts, _, hrun⟩ := hdeclCtors.2.2 0 c cA hc0 hcA0
        obtain ⟨-, hnameA, hlpsA, hndA, _, _, _, _, _⟩ := constantValCheckJ_props hrun.1
        have hTname : T = (p₁.members[j]'hjM).cvT.name := by
          have hnameT : cvT.name = T := by
            unfold Env.find? at hT_env₁
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hT_env₁
          rw [← hnameT, hcvTEq, hcvNames j hjM]
        have hcA_mem : cA ∈ ctorsA := by rw [hcA_eq]; exact List.mem_cons_self
        have hctorsA_mem : ctorsA ∈ ctorsAs := List.mem_of_getElem? hctorsA
        have hfind_cA : (consBlockCtors p₁.nP ctorsAs env₁).find? kc =
            some (.ctorInfo cA.1 p₁.nP cA.2) := by
          rw [← hkcEq, ← hnameA]
          exact consBlockCtors_find?_mem hndC ctorsA hctorsA_mem cA hcA_mem
        have hci_eq : ConstantInfo.ctorInfo cvc nP nF = ConstantInfo.ctorInfo cA.1 p₁.nP cA.2 :=
          Option.some.inj (hkc.symm.trans hfind_cA)
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hci_eq
        obtain ⟨cbs, cbody, hstrip, hresid⟩ := hrun.2.1
        rw [hnIdx0] at hresid
        unfold structCtorResidOk at hresid
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_zero] at hresid
        obtain ⟨⟨hfn, hlenArgs⟩, htake⟩ := hresid
        have hargs : cbody.getAppArgs = Ix.Kernel.structPsAt c.2 p₁.nP := by
          rw [← htake, List.take_of_length_le (Nat.le_of_eq hlenArgs)]
        have hcbody : cbody = Expr.mkAppN (.const T (cA.1.levelParams.map .param))
            (Ix.Kernel.structPsAt cA.2 p₁.nP) := by
          have hlpsEq : cA.1.levelParams = p₁.lps :=
            hlpsA.trans (hctorsLps _ (List.getElem_mem hjM) c (by rw [hcs]; exact List.mem_cons_self))
          rw [← Ix.Kernel.Expr.mkAppN_getApp cbody, hfn, hargs, hTname, hlpsEq, hnF_eq]
        rw [← hnF_eq] at hstrip
        rw [hcbody] at hstrip
        exact Decl.etaType_of_closed_stored (hext'.find hkc) hndA hstrip hlen hcl hinf
  · -- Old inductive in `env`
    rw [heq₂] at hkc
    rcases find?_append_cases_inst hkc with hCnew | hCold₁
    · obtain ⟨cs, hcs, x, hx, hciEq⟩ := hmem₂ _ hCnew
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
      have hnameC : x.1.name = kc := by
        unfold Env.find? at hkc
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hkc
      exact absurd hnameC (hnoOldEta T cvT caps kc hTold hcap hctor cs hcs x hx)
    · have hCold : env.find? kc = some (.ctorInfo cvc nP nF) := by
        have hC' : (⟨added₁ ++ env.consts⟩ : Env .anon).find? kc = some (.ctorInfo cvc nP nF) := by
          simpa [env₁, heq₁] using hCold₁
        rcases find?_append_cases_inst hC' with hCnew₁ | hCold₀
        · obtain ⟨_, _, he⟩ := hmem₁ _ hCnew₁; cases he
        · exact hCold₀
      exact heta T kc cvT cvc caps nP nF hTold hcap hctor hCold env'
        (hext₁.trans (hext₂.trans hext')) d us args ty hlen hcl hinf

/-- **Stage 2 `EtaStable` preservation (`env₁` → `consBlockCtors p₁.nP ctorsAs env₁`)**
from `EtaFamiliesClosed env` (carried by `Decl.Uniform.Inv.model.2`) and `BlockCtorsRunJ`. -/
theorem etaStable_consBlockCtors_of_etaFamiliesClosed {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (heta : EtaStable env)
    (hEFC : EtaFamiliesClosed env)
    (hresOld : ∀ T cvT caps kc,
      env.find? T = some (.indInfo cvT caps) → caps.eta = true →
      reservedBasisNames.contains T = true → caps.etaCtor = some kc →
      ∀ cs ∈ ctorsAs, ∀ x ∈ cs, x.1.name ≠ kc)
    (hext₁ : EnvExt env (consBlockInds p₁ isRec cvTas 0 env))
    (hext₂ : EnvExt (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (hfreshC : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, (consBlockInds p₁ isRec cvTas 0 env).find? x.1.name = none)
    (hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hcvNames : ∀ i (hi : i < p₁.members.length),
      (cvTas[i]'(hcvLen ▸ hi)).name = p₁.members[i].cvT.name)
    (hctorsLps : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₁.lps)
    (hCtors : BlockCtorsRunJ rulesJ env (consBlockInds p₁ isRec cvTas 0 env) p₁
      (p₁.members.zip cvTas) ctorsAs sortsss) :
    EtaStable (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)) := by
  refine etaStable_consBlockCtors_aux heta hext₁ hext₂ ?_ hndC hcvLen hcvNames hctorsLps hCtors
  intro T cvT caps kc hT hcap hctor cs hcs x hx hname
  cases hres : reservedBasisNames.contains T with
  | true => exact hresOld T cvT caps kc hT hcap hres hctor cs hcs x hx hname
  | false =>
    obtain ⟨C, cvC, hC, hfC⟩ := hEFC T cvT caps hT hcap hres
    have hCeq : C = kc := Option.some.inj (hC.symm.trans hctor)
    rw [hCeq] at hfC
    have hf1 := hext₁.find hfC
    rw [← hname, hfreshC cs hcs x hx] at hf1
    cases hf1

/-- **Stage 2 `EtaStable` preservation (`env₁` → `consBlockCtors p₁.nP ctorsAs env₁`)**
from `Decl.EtaCtorStored env` and `BlockCtorsRunJ`. -/
theorem etaStable_consBlockCtors_of_etaCtorStored {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (heta : EtaStable env)
    (hECS : Decl.EtaCtorStored env)
    (hext₁ : EnvExt env (consBlockInds p₁ isRec cvTas 0 env))
    (hext₂ : EnvExt (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (hfreshC : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, (consBlockInds p₁ isRec cvTas 0 env).find? x.1.name = none)
    (hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hcvNames : ∀ i (hi : i < p₁.members.length),
      (cvTas[i]'(hcvLen ▸ hi)).name = p₁.members[i].cvT.name)
    (hctorsLps : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₁.lps)
    (hCtors : BlockCtorsRunJ rulesJ env (consBlockInds p₁ isRec cvTas 0 env) p₁
      (p₁.members.zip cvTas) ctorsAs sortsss) :
    EtaStable (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)) := by
  refine etaStable_consBlockCtors_aux heta hext₁ hext₂ ?_ hndC hcvLen hcvNames hctorsLps hCtors
  intro T cvT caps kc hT hcap hctor cs hcs x hx hname
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hECS T cvT caps kc hT hcap hctor)
  have hf1 := hext₁.find hci
  rw [← hname, hfreshC cs hcs x hx] at hf1
  cases hf1

/-- **Stage 3 `EtaStable` preservation (`env_ctors` → `consBlockRecsT ... env_ctors`)**:
`consBlockRecsT` adds only `.recInfo` entries. -/
theorem etaStable_consBlockRecsT {env : Env .anon}
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (heta : EtaStable env)
    (hext : EnvExt env (consBlockRecsT f res p 0 out env)) :
    EtaStable (consBlockRecsT f res p 0 out env) := by
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p 0 out
  rw [heq] at hext ⊢
  intro T kc cvT cvc caps nP nF hT hcap hctor hkc env' hext'
  rcases find?_append_cases_inst hT with hTnew | hTold
  · obtain ⟨_, _, _, _, _, hciEq⟩ := hmem _ hTnew
    cases hciEq
  · rcases find?_append_cases_inst hkc with hCnew | hCold
    · obtain ⟨_, _, _, _, _, hciEq⟩ := hmem _ hCnew
      cases hciEq
    · exact heta T kc cvT cvc caps nP nF hTold hcap hctor hCold env' (hext.trans hext')

/-! ## Section 2: Stage 1 (`consBlockInds`) well-formedness and `NewLoads` -/

private theorem hasFvar_false_of_fvarsBelow_zero {e : Expr .anon} :
    e.fvarsBelow 0 → e.hasFvar = false := by
  induction e with
  | bvar | sort | const | lit => intro _; rfl
  | fvar _ _ => intro h; simp [Expr.fvarsBelow] at h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.fvarsBelow] at h
    simp [Expr.hasFvar, ihf h.1, iha h.2]
  | lam _ _ _ ihd ihb | forallE _ _ _ ihd ihb =>
    intro h; simp only [Expr.fvarsBelow] at h
    simp [Expr.hasFvar, ihd h.1, ihb h.2]
  | letE _ _ _ _ ihd ihv ihb =>
    intro h; simp only [Expr.fvarsBelow] at h
    simp [Expr.hasFvar, ihd h.1, ihv h.2.1, ihb h.2.2]
  | proj _ _ _ ih =>
    intro h; simp only [Expr.fvarsBelow] at h
    exact ih h

theorem annot_hasFvar_false {env : Env .anon} {e e' : Expr .anon}
    (h : rulesJ.annot env 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  hasFvar_false_of_fvarsBelow_zero
    ((Ix.Kernel.Model.annot_wscoped h (Ix.Kernel.Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow)

theorem annot_looseBVarsBounded {env : Env .anon} {e e' : Expr .anon}
    (h : rulesJ.annot env 0 e e') (hb : e.looseBVarsBounded 0 = true) :
    e'.looseBVarsBounded 0 = true :=
  (Ix.Kernel.Model.judgeFrames_rulesJ env).annot_bounded h hb

/-- Per-member well-formedness (`hlift₁.1`) discharged from `FormerCore`. -/
theorem formerWf_of_formerCore
    {env : Env .anon} {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerCore env nP ms tyA s) :
    let cv : ConstantVal .anon := { ms.cvT with type := tyA }
    cv.type.hasFvar = false ∧
    cv.type.allLevelParamsDefined cv.levelParams = true ∧
    cv.type.constsResolve env = true ∧
    cv.type.looseBVarsBounded 0 = true ∧
    (cv.type.stripPis nP).isSome = true := by
  obtain ⟨bs', hstrip⟩ := hf.stripPis_ann
  refine ⟨annot_hasFvar_false hf.ann hf.noFvar, hf.lpsAnn, hf.constsResolve,
    annot_looseBVarsBounded hf.ann hf.bounded, ?_⟩
  exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right nP ms.nIdx) (by rw [hstrip]; rfl)

/-- Per-member well-formedness (`hlift₁.1`) discharged from `FormerOk` + `OracleSound`. -/
theorem formerWf_of_formerOk {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {nP : Nat} {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hf : FormerOk T env nP ms tyA s) :
    let cv : ConstantVal .anon := { ms.cvT with type := tyA }
    cv.type.hasFvar = false ∧
    cv.type.allLevelParamsDefined cv.levelParams = true ∧
    cv.type.constsResolve env = true ∧
    cv.type.looseBVarsBounded 0 = true ∧
    (cv.type.stripPis nP).isSome = true := by
  have hann : rulesJ.annot env 0 ms.cvT.type tyA := hT.ann env 0 ms.cvT.type tyA hf.ann
  obtain ⟨bs', hstrip⟩ := hf.stripPis_ann hT
  refine ⟨annot_hasFvar_false hann hf.noFvar, hf.lpsAnn, hf.constsResolve,
    annot_looseBVarsBounded hann hf.bounded, ?_⟩
  exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right nP ms.nIdx) (by rw [hstrip]; rfl)

private theorem consBlockInds_find?_mem {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon},
      (cvTas.map (·.name)).Nodup →
      ∀ j (hj : j < cvTas.length),
        (consBlockInds p₁ isRec cvTas i env).find? (cvTas[j]'hj).name =
          some (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ (i + j) isRec)) := by
  have hkeep : ∀ {cvs : List (ConstantVal .anon)} {i : Nat} {env : Env .anon} {k : Key .anon},
      k ∉ cvs.map (·.name) →
      (consBlockInds p₁ isRec cvs i env).find? k = env.find? k := by
    intro cvs
    induction cvs with
    | nil => intro _ _ _ _; rfl
    | cons cv rest ih =>
      intro i env k hnk
      simp only [List.map_cons, List.mem_cons, not_or] at hnk
      unfold consBlockInds
      rw [ih hnk.2, Env.find?_cons]
      have hne : cv.name ≠ k := Ne.symm hnk.1
      simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]
  intro cvTas
  induction cvTas with
  | nil => intro _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons cv rest ih =>
    intro i env hnd j hj
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      unfold consBlockInds
      rw [hkeep hnd.1, Env.find?_cons]
      simp [ConstantInfo.name, ConstantInfo.toConstantVal]
    | succ j' =>
      unfold consBlockInds
      have hih := ih (i := i + 1)
        (env := ⟨.indInfo cv (blockCapsAt p₁ i isRec) :: env.consts⟩)
        hnd.2 j' (Nat.lt_of_succ_lt_succ hj)
      simpa [Nat.add_comm, Nat.add_left_comm] using hih

private theorem list_append_cancel_right {α : Type _} {xs ys zs : List α}
    (h : xs ++ zs = ys ++ zs) : xs = ys :=
  List.append_cancel_right h

private theorem nat_toUInt64_toNat {n : Nat} (h : n < UInt64.size) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt h]

private theorem recordAt_of_hashed_eq {calls : List (Call F)} {E : Ixon.Env}
    (hstore : LoadedReads.RunStore calls E) {a : _root_.Address} {cm cm' : Ixon.Constant}
    {rawBytes : ByteArray} {cs : List (Call F)}
    (hnoCol : ¬ View.HashedCollision { env := E } [] cs)
    (hrec : Ix.Cert.recordAt E a = some cm)
    (hh : Hashed cs rawBytes)
    (ha : _root_.Address.blake3Pure rawBytes = a)
    (hex : Ixon.deConstantExact rawBytes = .ok cm') :
    cm' = cm := by
  unfold Ix.Cert.recordAt at hrec
  cases hget : E.consts.get? a with
  | none => rw [hget] at hrec; cases hrec
  | some lc =>
    rw [hget] at hrec
    simp only [Option.bind_some] at hrec
    have hesc := Core.load_escape hget hnoCol rawBytes hh ha
    obtain ⟨c₀, hc₀, hex₀⟩ := hstore.decoded a lc hget
    rw [hc₀] at hrec
    have hcmEq : c₀ = cm := Option.some.inj hrec
    rw [hesc, hex₀] at hex
    exact (Except.ok.inj hex).symm.trans hcmEq

/-- **Stage 1 `NewLoads` constructor (`env` → `consBlockInds p₁ isRec cvTas 0 env`)** with
narrowed `hnonRec` carrying the `unitLikeRaw` hypotheses (`FewInductives`, `nIdx = 0`,
`ctors = [c]`, `c.2 = 0`): discharges `inductRecord`, `inductBlock`, `unitLike`, `unitLikeRaw`,
`eta`, `etaIota`, `projTables`, `projTablesAt`, `projCtorTele`, `projFire`, `ctorIndRes`, and
the second conjunct of `getCprj` directly from `LoadedReads.RunStore`, `blockCapsAt`, freshness
of constructors, and block-modeled / no-proj-allowed guards. -/
theorem newLoads_consBlockInds_narrow {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ : Bytes.Address}
    {p₁ : BlockShape .anon} {isRec : Bool} {cvTas : List (ConstantVal .anon)}
    {cb : Ixon.Constant} {xs : Array Ixon.MutConst}
    (htwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hstore : LoadedReads.RunStore calls cS.E)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hmemLt : cvTas.length < UInt64.size)
    (hnPLt : p₁.nP < 72057594037927936)
    (hnIdxLt : ∀ ms ∈ p₁.members, ms.nIdx < 72057594037927936)
    (hnCtorLt : ∀ ms ∈ p₁.members, ms.ctors.length < 72057594037927936)
    (hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = keyOf cS.t (iprjAddr (ixAddr b₀) j))
    (hprojInd : ∀ j < cvTas.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩)
    (hheld : ∀ (b : _root_.Address), Core.HashedBlockAt cS.E b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt cS.E (iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩)
    (hblkRec : Ix.Cert.recordAt cS.E (ixAddr b₀) = some cb ∧ cb.info = .muts xs ∧
      ∀ j (hj : j < cvTas.length), ∃ ind : Ixon.Inductive,
        xs[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ind.indices.toNat = (p₁.members[j]'(hcvLen ▸ hj)).nIdx ∧
        ind.ctors.size = (p₁.members[j]'(hcvLen ▸ hj)).ctors.length)
    (hfreshC : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors,
      (consBlockInds p₁ isRec cvTas 0 cS.env).find? c.1.name = none)
    (hctorAddr : ∀ j (hj : j < p₁.members.length), ∀ k (hk : k < (p₁.members[j]'hj).ctors.length),
      ((p₁.members[j]'hj).ctors[k]'hk).1.name = keyOf cS.t (cprjAddr (ixAddr b₀) j k))
    (hresM : ∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false)
    (hmodeled : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False)
    (hnoProjAllowed : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length → False)
    (hnonRec : ∀ (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length)
      (c : ConstantVal .anon × Nat),
      ixAddr a = iprjAddr (ixAddr b₀) j →
      FewInductives (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx (ixAddr b₀) →
      (p₁.members[j]'(hcvLen ▸ hj)).nIdx = 0 →
      (p₁.members[j]'(hcvLen ▸ hj)).ctors = [c] →
      c.2 = 0 →
      NonrecursiveLoad (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) a → isRec = false)
    (hzeroField : ∀ (b : Bytes.Address) (i : F) (hj : ZMod.val i < p₁.members.length)
      (c : ConstantVal .anon × Nat),
      ixAddr b = ixAddr b₀ →
      (p₁.members[ZMod.val i]'hj).ctors = [c] →
      ZeroFieldCtorLoad (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) b i → c.2 = 0)
    (hreloadCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      ixAddr a = iprjAddr (ixAddr b₀) j →
      CIPtrRep (keyOf cS.t) h' ptr (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec)))
    (hreloadIprj : ∀ (bp ptr : SourceValue F) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hj : ZMod.val i < cvTas.length),
      ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ →
      CIPtrRep (keyOf cS.t) h' ptr (.indInfo (cvTas[ZMod.val i]'hj) (blockCapsAt p₁ (ZMod.val i) isRec)))
    (hreloadCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length →
      ∃ ci₀, CIPtrRep (keyOf cS.t) h' ptr ci₀) :
    ∀ added : List (ConstantInfo .anon),
      consBlockInds p₁ isRec cvTas 0 cS.env = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added := by
  intro added heq _
  obtain ⟨added₀, heq₀, hmem₀⟩ := consBlockInds_added_idx p₁ isRec cvTas 0
  have haddedEq : added₀ = added := by
    have h1 : added₀ ++ cS.env.consts = added ++ cS.env.consts := by
      have h' := (heq₀ cS.env).symm.trans heq
      exact congrArg Env.consts h'
    exact list_append_cancel_right h1
  subst haddedEq
  let cS₁ := liftScopedCtx cS ⟨added₀ ++ cS.env.consts⟩
  have hκ : ∀ x, cS₁.κ x = keyOf cS.t x := fun x => congrFun cS₁.κ_eq x
  have henv₁ : cS₁.env = consBlockInds p₁ isRec cvTas 0 cS.env := (heq₀ cS.env).symm
  have hcS₁_eq : cS₁ = liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env) := by
    simp [cS₁, liftScopedCtx, heq₀]
  have hmemIdx : ∀ ci ∈ added₀, ∃ j, ∃ hj : j < cvTas.length,
      ci = .indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec) := by
    intro ci hci
    obtain ⟨j, hj, hciEq⟩ := hmem₀ ci hci
    exact ⟨j, hj, by simpa using hciEq⟩
  have noCtor : ∀ cv nP nF, ConstantInfo.ctorInfo cv nP nF ∉ added₀ := by
    intro cv nP nF hm; obtain ⟨_, _, he⟩ := hmemIdx _ hm; cases he
  have noProj : ∀ tbl, ConstantInfo.projInfo tbl ∉ added₀ := by
    intro tbl hm; obtain ⟨_, _, he⟩ := hmemIdx _ hm; cases he
  have hidxOfMem : ∀ {a : _root_.Address}, (∃ cn ∈ added₀, cn.name = keyOf cS.t a) →
      ∃ j, ∃ hj : j < cvTas.length, a = iprjAddr (ixAddr b₀) j := by
    intro a ⟨cn, hcn, hname⟩
    obtain ⟨j, hj, rfl⟩ := hmemIdx cn hcn
    have h1 : keyOf cS.t (iprjAddr (ixAddr b₀) j) = keyOf cS.t a :=
      (hmemAddr j hj).symm.trans hname
    exact ⟨j, hj, (Core.keyOf_inj htwf h1).symm⟩
  have hfamIdx : ∀ {b : _root_.Address} {i : Nat},
      Core.HashedBlockAt cS.E b → i < UInt64.size → FamNew cS₁ added₀ b i →
      b = ixAddr b₀ ∧ i < cvTas.length := by
    intro b i hbh hi64 hfam
    rcases hfam with ⟨cv, caps, hf, hm⟩ | ⟨_, cv, nP, nF, _, hm⟩
    · obtain ⟨j, hj, hciEq⟩ := hmemIdx _ hm
      have hname : cv.name = cS₁.κ (iprjAddr b i) := by
        unfold Env.find? at hf
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf
      obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj hciEq
      rw [hκ, hmemAddr j hj] at hname
      have hipEq : iprjAddr (ixAddr b₀) j = iprjAddr b i := Core.keyOf_inj htwf hname
      obtain ⟨cm, hrec, hinfo⟩ := hprojInd j hj
      have hrec' : Ix.Cert.recordAt cS.E (iprjAddr b i) = some cm := by rw [← hipEq]; exact hrec
      have hinfo' := hheld b hbh i cm hrec'
      rw [hinfo] at hinfo'
      have hp := Ixon.ConstantInfo.iPrj.inj hinfo'
      have hbEq : ixAddr b₀ = b := congrArg Ixon.InductiveProj.block hp
      have hiEq64 : j.toUInt64 = i.toUInt64 := congrArg Ixon.InductiveProj.idx hp
      have hj64 : j < UInt64.size := Nat.lt_trans hj hmemLt
      have hiEq : j = i := by
        have h1 := congrArg UInt64.toNat hiEq64
        rw [nat_toUInt64_toNat hj64, nat_toUInt64_toNat hi64] at h1
        exact h1
      exact ⟨hbEq.symm, hiEq ▸ hj⟩
    · exact (noCtor cv nP nF hm).elim
  have hfindInd : ∀ j (hj : j < cvTas.length),
      cS₁.env.find? (keyOf cS.t (iprjAddr (ixAddr b₀) j)) =
        some (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec)) := by
    intro j hj
    rw [henv₁, ← hmemAddr j hj]
    simpa using consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0) hnd j hj
  have hindRec : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added₀, cn.name = keyOf cS.t (ixAddr a)) → Good cS₁.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
      ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
        Ix.Cert.recordAt cS₁.E (ixAddr a) = some cm ∧ Bytes.RepAddressRef addrTy h' b blk ∧
        idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩ := by
    intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld
    obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
    obtain ⟨cm, hrec, _⟩ := hprojInd j hj
    obtain ⟨rawBytes, _, cm', _, _, _, b, i,
      hhA, haA, hexA, _, _, _, _, _, hb_rep, hidx_eq, _, hcm'_info, _, _⟩ :=
      Ingress.inductRecord_raw_of_get_ci ev good.2 ha hld
    have hrecA : Ix.Cert.recordAt cS.E (ixAddr a) = some cm := by rw [haEq]; exact hrec
    have hcmEq : cm' = cm := recordAt_of_hashed_eq hstore good.1 hrecA hhA haA hexA
    subst hcmEq
    exact ⟨cm', b, i, hrecA, hb_rep, hidx_eq, hcm'_info⟩
  have hindBlk : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SourceValue F) (i : F),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added₀, cn.name = keyOf cS.t (ixAddr a)) → Good cS₁.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h' b blk →
      ∃ (cb' : Ixon.Constant) (xs' : Array Ixon.MutConst) (ind : Ixon.Inductive),
        Ix.Cert.recordAt cS₁.E (ixAddr b) = some cb' ∧ cb'.info = .muts xs' ∧
        xs'[ZMod.val i]? = some (.indc ind) := by
    intro addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld hb
    obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
    obtain ⟨cm, hrec, hcmInfo⟩ := hprojInd j hj
    obtain ⟨cm', b', i', hrec', hb', hi', hinfo'⟩ :=
      hindRec addr ptr h h' cs a nl ty np ni nc u blk (.field i) ev hn good ha hld
    have hbEq : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
    have hiEq : i' = i := Aiur.Value.field.inj hi'.symm
    subst hbEq hiEq
    change Ix.Cert.recordAt cS.E (ixAddr a) = some cm' at hrec'
    rw [haEq, hrec] at hrec'
    obtain rfl := Option.some.inj hrec'
    rw [hcmInfo] at hinfo'
    have hp := Ixon.ConstantInfo.iPrj.inj hinfo'
    have hbx : ixAddr b' = ixAddr b₀ := (congrArg Ixon.InductiveProj.block hp).symm
    have hi64 : ZMod.val i' < UInt64.size :=
      Nat.lt_trans (ZMod.val_lt i') (by decide)
    have hj64 : j < UInt64.size := Nat.lt_trans hj hmemLt
    have hij : ZMod.val i' = j := by
      have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hp).symm
      rw [nat_toUInt64_toNat hi64, nat_toUInt64_toNat hj64] at h1
      exact h1
    obtain ⟨hcbRec, hcbInfo, hxsMem⟩ := hblkRec
    obtain ⟨ind, hxsj, _, _, _⟩ := hxsMem j hj
    exact ⟨cb, xs, ind, by rw [hbx]; exact hcbRec, hcbInfo, by rw [hij]; exact hxsj⟩
  refine {
    getCI := by
      intro addr ptr h h' cs a ev good ha hn
      obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
      refine ⟨.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec), ?_, ?_⟩
      · rw [hκ, haEq]; exact hfindInd j hj
      · have hrep := hreloadCI addr ptr h h' cs a j hj ev (hcS₁_eq ▸ good) ha haEq
        have hκeq : cS₁.κ = keyOf cS.t := funext hκ
        rw [hκeq]; exact hrep
    getCprj := by
      intro bp ptr i j h h' cs b ev hfam good hb
      have hbh := Ingress.hashedBlockAt_of_get_ci_cprj good hb ev
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      have hκeq : cS₁.κ = keyOf cS.t := funext hκ
      refine ⟨?_, ?_⟩
      · rw [hκeq]
        exact hreloadCprj bp ptr i j h h' cs b ev (hcS₁_eq ▸ good) hb hbEq hiLt
      · intro cv nP nF hfindC
        obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, _,
          hhB, haB, hexB, _, hcb', hms', hct', _, _, _⟩ :=
          Ingress.get_ci_cprj_spec good.2 hb ev
        obtain ⟨hcbRec, hcbInfo, hxsMem⟩ := hblkRec
        have hrecB : Ix.Cert.recordAt cS.E (ixAddr b) = some cb := by rw [hbEq]; exact hcbRec
        have hcbEq : cb' = cb := recordAt_of_hashed_eq hstore good.1 hrecB hhB haB hexB
        subst hcbEq
        rw [hcbInfo] at hcb'
        obtain rfl := Ixon.ConstantInfo.muts.inj hcb'
        obtain ⟨ind, hxsI, _, _, hctSz⟩ := hxsMem (ZMod.val i) hiLt
        have hmsI : xs.toList[ZMod.val i]? = some (Ixon.MutConst.indc ind) := by simpa using hxsI
        rw [hmsI] at hms'
        obtain rfl := Ixon.MutConst.indc.inj (Option.some.inj hms')
        have hjLt : ZMod.val j < (p₁.members[ZMod.val i]'(hcvLen ▸ hiLt)).ctors.length := by
          rw [← hctSz]
          exact (List.getElem?_eq_some_iff.mp hct').1
        have hcName := hctorAddr (ZMod.val i) (hcvLen ▸ hiLt) (ZMod.val j) hjLt
        have hnone := hfreshC (p₁.members[ZMod.val i]'(hcvLen ▸ hiLt))
          (List.getElem_mem (hcvLen ▸ hiLt)) _ (List.getElem_mem hjLt)
        rw [hcName, ← hbEq] at hnone
        rw [hκ, henv₁, hnone] at hfindC
        cases hfindC
    getIprj := by
      intro bp ptr i h h' cs b ev hfam good hb
      have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      have hκeq : cS₁.κ = keyOf cS.t := funext hκ
      refine ⟨.indInfo (cvTas[ZMod.val i]'hiLt) (blockCapsAt p₁ (ZMod.val i) isRec), ?_, ?_⟩
      · rw [hκ, hbEq]; exact hfindInd (ZMod.val i) hiLt
      · rw [hκeq]
        exact hreloadIprj bp ptr i h h' cs b hiLt ev (hcS₁_eq ▸ good) hb hbEq
    inductRecord := hindRec
    projTables := by
      intro bp ip ptr h h' cs b i ev good hb hip hfam _
      subst hip
      have hbh := Ingress.hashedBlockAt_of_proj_ctor good ev hb rfl
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      obtain ⟨v_a, m_a, cs_a, _, ev_a, heq_a, _, hc_a⟩ := Obs.«KernelModeled::proj_ctor».obs ev
      rw [heq_a] at ev_a
      have good_a : Good cS₁.toCtx cs_a := good.sub (fun cl hcl => by simp [hc_a, hcl])
      exact (hnoProjAllowed bp h m_a cs_a b i ev_a (hcS₁_eq ▸ good_a) hb hbEq hiLt).elim
    projTablesAt := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      exact (noCtor _ _ _ hm).elim
    unitLike := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT _ hfC hm
      rcases hm with hTnew | hCnew
      · have hn : ∃ cn ∈ added₀, cn.name = keyOf cS.t (ixAddr a) := by
          have hname : cvT.name = keyOf cS.t (ixAddr a) := by
            unfold Env.find? at hfT
            rw [hκ] at hfT
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfT
          exact ⟨.indInfo cvT caps, hTnew, hname⟩
        obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
        obtain ⟨cm, hrec, hcmInfo⟩ := hprojInd j hj
        obtain ⟨hcbRec, hcbInfo, hxsMem⟩ := hblkRec
        obtain ⟨ind, hxsj, _, _, hctSz⟩ := hxsMem j hj
        have hj64 : j < UInt64.size := Nat.lt_trans hj hmemLt
        have hrecA : Ix.Cert.recordAt cS.E (ixAddr a) = some cm := by rw [haEq]; exact hrec
        have hxsP : xs[j.toUInt64.toNat]? = some (.indc ind) := by
          rw [nat_toUInt64_toNat hj64]; exact hxsj
        obtain ⟨_, _, _, _, _, hld', _⟩ :=
          hlf.indRecord ap ptr h h' cs a cm cb ⟨j.toUInt64, ixAddr b₀⟩ xs ind
            ev good ha hrecA hcmInfo hcbRec hcbInfo hxsP
        rw [hld] at hld'
        have hargs := Aiur.Value.construct.inj (Except.ok.inj hld')
        have hncEq : (1 : F) = (ind.ctors.size : F) := by
          have := hargs.2.2
          simp only [List.cons.injEq] at this
          exact Aiur.Value.field.inj this.2.2.2.2.1
        have hctPos : 0 < (p₁.members[j]'(hcvLen ▸ hj)).ctors.length := by
          have hlt := hnCtorLt _ (List.getElem_mem (hcvLen ▸ hj))
          rw [← hctSz] at hlt ⊢
          have hv : ind.ctors.size = 1 := by
            have h1 := congrArg ZMod.val hncEq.symm
            rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt (by decide)), ZMod.val_one] at h1
            exact h1
          omega
        obtain ⟨cm', b', i', hrec', hb', hi', hinfo'⟩ :=
          hindRec ap ptr h h' cs a nl ty (.field p) (.field 0) (.field 1) u blk (.field i)
            ev hn good ha hld
        have hbEq' : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
        have hiEq' : i' = i := Aiur.Value.field.inj hi'.symm
        subst hbEq' hiEq'
        change Ix.Cert.recordAt cS.E (ixAddr a) = some cm' at hrec'
        rw [haEq, hrec] at hrec'
        obtain rfl := Option.some.inj hrec'
        rw [hcmInfo] at hinfo'
        have hp := Ixon.ConstantInfo.iPrj.inj hinfo'
        have hbx : ixAddr b' = ixAddr b₀ := (congrArg Ixon.InductiveProj.block hp).symm
        have hi64 : ZMod.val i' < UInt64.size := Nat.lt_trans (ZMod.val_lt i') (by decide)
        have hij : ZMod.val i' = j := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hp).symm
          rw [nat_toUInt64_toNat hi64, nat_toUInt64_toNat hj64] at h1
          exact h1
        have hcName := hctorAddr j (hcvLen ▸ hj) 0 hctPos
        have hnone := hfreshC (p₁.members[j]'(hcvLen ▸ hj))
          (List.getElem_mem (hcvLen ▸ hj)) _ (List.getElem_mem hctPos)
        rw [hcName, ← hbx, ← hij] at hnone
        rw [hκ, henv₁, hnone] at hfC
        cases hfC
      · exact (noCtor _ _ _ hCnew).elim
    unitLikeRaw := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb hfT hTnew hfew hz hnrec
      have hn : ∃ cn ∈ added₀, cn.name = keyOf cS.t (ixAddr a) := by
        have hname : cvT.name = keyOf cS.t (ixAddr a) := by
          unfold Env.find? at hfT
          rw [hκ] at hfT
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfT
        exact ⟨.indInfo cvT caps, hTnew, hname⟩
      obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
      have hfindJ := hfindInd j hj
      rw [hκ, haEq, hfindJ] at hfT
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT.symm)
      obtain ⟨cm, hrec, hcmInfo⟩ := hprojInd j hj
      obtain ⟨hcbRec, hcbInfo, hxsMem⟩ := hblkRec
      obtain ⟨ind, hxsj, hnpInd, hniInd, hctSz⟩ := hxsMem j hj
      have hj64 : j < UInt64.size := Nat.lt_trans hj hmemLt
      have hrecA : Ix.Cert.recordAt cS.E (ixAddr a) = some cm := by rw [haEq]; exact hrec
      have hxsP : xs[j.toUInt64.toNat]? = some (.indc ind) := by
        rw [nat_toUInt64_toNat hj64]; exact hxsj
      obtain ⟨_, _, _, _, _, hld', _⟩ :=
        hlf.indRecord ap ptr h h' cs a cm cb ⟨j.toUInt64, ixAddr b₀⟩ xs ind
          ev good ha hrecA hcmInfo hcbRec hcbInfo hxsP
      rw [hld] at hld'
      have hargs := Aiur.Value.construct.inj (Except.ok.inj hld')
      have hfields := hargs.2.2
      simp only [List.cons.injEq] at hfields
      have hnpEq : p = (ind.params.toNat : F) := Aiur.Value.field.inj hfields.2.2.1
      have hniEq : (0 : F) = (ind.indices.toNat : F) := Aiur.Value.field.inj hfields.2.2.2.1
      have hncEq : (1 : F) = (ind.ctors.size : F) := Aiur.Value.field.inj hfields.2.2.2.2.1
      have hjM : j < p₁.members.length := hcvLen ▸ hj
      have hni0 : (p₁.members[j]'hjM).nIdx = 0 := by
        have hlt := hnIdxLt _ (List.getElem_mem hjM)
        rw [← hniInd] at hlt ⊢
        have h1 := congrArg ZMod.val hniEq.symm
        rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt (by decide)), ZMod.val_zero] at h1
        exact h1
      have hnc1 : (p₁.members[j]'hjM).ctors.length = 1 := by
        have hlt := hnCtorLt _ (List.getElem_mem hjM)
        rw [← hctSz] at hlt ⊢
        have h1 := congrArg ZMod.val hncEq.symm
        rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt (by decide)), ZMod.val_one] at h1
        exact h1
      have hnpVal : p₁.nP = ZMod.val p := by
        rw [hnpEq, hnpInd, ZMod.val_natCast_of_lt (Nat.lt_trans hnPLt (by decide))]
      obtain ⟨c, hcEq⟩ : ∃ c, (p₁.members[j]'hjM).ctors = [c] := by
        cases hcs : (p₁.members[j]'hjM).ctors with
        | nil => rw [hcs] at hnc1; cases hnc1
        | cons x xs' =>
          cases xs' with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => rw [hcs] at hnc1; cases hnc1
      obtain ⟨cm', b', i', hrec', hb', hi', hinfo'⟩ :=
        hindRec ap ptr h h' cs a nl ty (.field p) (.field 0) (.field 1) u blk (.field i)
          ev hn good ha hld
      have hbEq' : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
      have hiEq' : i' = i := Aiur.Value.field.inj hi'.symm
      subst hbEq' hiEq'
      change Ix.Cert.recordAt cS.E (ixAddr a) = some cm' at hrec'
      rw [haEq, hrec] at hrec'
      obtain rfl := Option.some.inj hrec'
      rw [hcmInfo] at hinfo'
      have hp := Ixon.ConstantInfo.iPrj.inj hinfo'
      have hbx : ixAddr b' = ixAddr b₀ := (congrArg Ixon.InductiveProj.block hp).symm
      have hi64 : ZMod.val i' < UInt64.size := Nat.lt_trans (ZMod.val_lt i') (by decide)
      have hij : ZMod.val i' = j := by
        have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hp).symm
        rw [nat_toUInt64_toNat hi64, nat_toUInt64_toNat hj64] at h1
        exact h1
      have hc2 : c.2 = 0 := hzeroField b' i' (hij.symm ▸ hjM) c hbx (by simpa [hij] using hcEq)
        (hcS₁_eq ▸ hz)
      have hisRecF : isRec = false :=
        hnonRec a j hj c haEq (hbx ▸ (hcS₁_eq ▸ hfew)) hni0 hcEq hc2 (hcS₁_eq ▸ hnrec)
      have hmsEq : p₁.members.getD j default = p₁.members[j]'hjM := by
        simp [List.getD, List.getElem?_eq_getElem hjM]
      refine ⟨?_, ?_, Or.inl ?_⟩
      · unfold blockCapsAt
        rw [hmsEq, hcEq, hni0]
        dsimp only
        rw [hc2, hisRecF]
        rfl
      · unfold blockCapsAt
        rw [hmsEq, hcEq]
        exact hnpVal
      · rw [hκ, haEq, ← hmemAddr j hj]
        exact hresM _ (List.getElem_mem hj)
    eta := by
      intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
        _ _ _ ev good hb _ hfT hmod _ _ _ _ hm
      rcases hm with hCnew | hTnew
      · exact (noCtor _ _ _ hCnew).elim
      · have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
        have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
        obtain ⟨hbEq, _⟩ := hfamIdx hbh hi64 (Or.inl ⟨cvT, caps, hfT, hTnew⟩)
        obtain ⟨bq, h3, h4, cs3, evM, goodM, hbM⟩ := hmod
        exact (hmodeled bq h3 h4 cs3 b evM (hcS₁_eq ▸ goodM) hbM hbEq).elim
    etaIota := by
      intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb
        hfT hfC _ _ _ _ hm
      rcases hm with hTnew | hCnew
      · have hn : ∃ cn ∈ added₀, cn.name = keyOf cS.t (ixAddr pa) := by
          have hname : cvT.name = keyOf cS.t (ixAddr pa) := by
            unfold Env.find? at hfT
            rw [hκ] at hfT
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfT
          exact ⟨.indInfo cvT caps, hTnew, hname⟩
        obtain ⟨j, hj, haEq⟩ := hidxOfMem hn
        obtain ⟨cm, hrec, hcmInfo⟩ := hprojInd j hj
        obtain ⟨hcbRec, hcbInfo, hxsMem⟩ := hblkRec
        obtain ⟨ind, hxsj, _, _, hctSz⟩ := hxsMem j hj
        have hj64 : j < UInt64.size := Nat.lt_trans hj hmemLt
        have hrecA : Ix.Cert.recordAt cS.E (ixAddr pa) = some cm := by rw [haEq]; exact hrec
        have hxsP : xs[j.toUInt64.toNat]? = some (.indc ind) := by
          rw [nat_toUInt64_toNat hj64]; exact hxsj
        obtain ⟨_, _, _, _, _, hld', _⟩ :=
          hlf.indRecord pp ptr h1 h2 cs1 pa cm cb ⟨j.toUInt64, ixAddr b₀⟩ xs ind
            ev good hpa hrecA hcmInfo hcbRec hcbInfo hxsP
        rw [hld] at hld'
        have hargs := Aiur.Value.construct.inj (Except.ok.inj hld')
        have hncEq : (1 : F) = (ind.ctors.size : F) := by
          have := hargs.2.2
          simp only [List.cons.injEq] at this
          exact Aiur.Value.field.inj this.2.2.2.2.1
        have hctPos : 0 < (p₁.members[j]'(hcvLen ▸ hj)).ctors.length := by
          have hlt := hnCtorLt _ (List.getElem_mem (hcvLen ▸ hj))
          rw [← hctSz] at hlt ⊢
          have hv : ind.ctors.size = 1 := by
            have h1 := congrArg ZMod.val hncEq.symm
            rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt (by decide)), ZMod.val_one] at h1
            exact h1
          omega
        obtain ⟨cm', b', i', hrec', hb', hi', hinfo'⟩ :=
          hindRec pp ptr h1 h2 cs1 pa nl ty (.field m) (.field 0) (.field 1) u blk (.field i)
            ev hn good hpa hld
        have hbEq' : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
        have hiEq' : i' = i := Aiur.Value.field.inj hi'.symm
        subst hbEq' hiEq'
        change Ix.Cert.recordAt cS.E (ixAddr pa) = some cm' at hrec'
        rw [haEq, hrec] at hrec'
        obtain rfl := Option.some.inj hrec'
        rw [hcmInfo] at hinfo'
        have hp := Ixon.ConstantInfo.iPrj.inj hinfo'
        have hbx : ixAddr b' = ixAddr b₀ := (congrArg Ixon.InductiveProj.block hp).symm
        have hi64 : ZMod.val i' < UInt64.size := Nat.lt_trans (ZMod.val_lt i') (by decide)
        have hij : ZMod.val i' = j := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hp).symm
          rw [nat_toUInt64_toNat hi64, nat_toUInt64_toNat hj64] at h1
          exact h1
        have hcName := hctorAddr j (hcvLen ▸ hj) 0 hctPos
        have hnone := hfreshC (p₁.members[j]'(hcvLen ▸ hj))
          (List.getElem_mem (hcvLen ▸ hj)) _ (List.getElem_mem hctPos)
        rw [hcName, ← hbx, ← hij] at hnone
        rw [hκ, henv₁, hnone] at hfC
        cases hfC
      · exact (noCtor _ _ _ hCnew).elim
    inductBlock := hindBlk
    projCtorTele := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      rcases hm with h1 | h2
      · exact (noCtor _ _ _ h1).elim
      · exact (noProj _ h2).elim
    projFire := by intro _ _ hm; exact (noProj _ hm).elim
    ctorIndRes := by intro _ _ _ _ _ _ _ _ hm; exact (noCtor _ _ _ hm).elim }

/-- **Stage 1 `NewLoads` constructor (`env` → `consBlockInds p₁ isRec cvTas 0 env`)**:
wrapper around `newLoads_consBlockInds_narrow` for callers with a context-independent `hnonRec`. -/
theorem newLoads_consBlockInds {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ : Bytes.Address}
    {p₁ : BlockShape .anon} {isRec : Bool} {cvTas : List (ConstantVal .anon)}
    {cb : Ixon.Constant} {xs : Array Ixon.MutConst}
    (htwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hstore : LoadedReads.RunStore calls cS.E)
    (hnd : (cvTas.map (·.name)).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hmemLt : cvTas.length < UInt64.size)
    (hnPLt : p₁.nP < 72057594037927936)
    (hnIdxLt : ∀ ms ∈ p₁.members, ms.nIdx < 72057594037927936)
    (hnCtorLt : ∀ ms ∈ p₁.members, ms.ctors.length < 72057594037927936)
    (hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = keyOf cS.t (iprjAddr (ixAddr b₀) j))
    (hprojInd : ∀ j < cvTas.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩)
    (hheld : ∀ (b : _root_.Address), Core.HashedBlockAt cS.E b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt cS.E (iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩)
    (hblkRec : Ix.Cert.recordAt cS.E (ixAddr b₀) = some cb ∧ cb.info = .muts xs ∧
      ∀ j (hj : j < cvTas.length), ∃ ind : Ixon.Inductive,
        xs[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ind.indices.toNat = (p₁.members[j]'(hcvLen ▸ hj)).nIdx ∧
        ind.ctors.size = (p₁.members[j]'(hcvLen ▸ hj)).ctors.length)
    (hfreshC : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors,
      (consBlockInds p₁ isRec cvTas 0 cS.env).find? c.1.name = none)
    (hctorAddr : ∀ j (hj : j < p₁.members.length), ∀ k (hk : k < (p₁.members[j]'hj).ctors.length),
      ((p₁.members[j]'hj).ctors[k]'hk).1.name = keyOf cS.t (cprjAddr (ixAddr b₀) j k))
    (hresM : ∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false)
    (hmodeled : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False)
    (hnoProjAllowed : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length → False)
    (hnonRec : ∀ (a : Bytes.Address) (j : Nat), j < cvTas.length →
      ixAddr a = iprjAddr (ixAddr b₀) j →
      NonrecursiveLoad (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) a → isRec = false)
    (hzeroField : ∀ (b : Bytes.Address) (i : F) (hj : ZMod.val i < p₁.members.length)
      (c : ConstantVal .anon × Nat),
      ixAddr b = ixAddr b₀ →
      (p₁.members[ZMod.val i]'hj).ctors = [c] →
      ZeroFieldCtorLoad (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)) b i → c.2 = 0)
    (hreloadCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      ixAddr a = iprjAddr (ixAddr b₀) j →
      CIPtrRep (keyOf cS.t) h' ptr (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec)))
    (hreloadIprj : ∀ (bp ptr : SourceValue F) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hj : ZMod.val i < cvTas.length),
      ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ →
      CIPtrRep (keyOf cS.t) h' ptr (.indInfo (cvTas[ZMod.val i]'hj) (blockCapsAt p₁ (ZMod.val i) isRec)))
    (hreloadCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Good (liftScopedCtx cS (consBlockInds p₁ isRec cvTas 0 cS.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length →
      ∃ ci₀, CIPtrRep (keyOf cS.t) h' ptr ci₀) :
    ∀ added : List (ConstantInfo .anon),
      consBlockInds p₁ isRec cvTas 0 cS.env = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added :=
  newLoads_consBlockInds_narrow htwf hlf hstore hnd hcvLen hmemLt hnPLt hnIdxLt hnCtorLt
    hmemAddr hprojInd hheld hblkRec hfreshC hctorAddr hresM hmodeled hnoProjAllowed
    (fun a j hj _ ha _ _ _ _ hnrec => hnonRec a j hj ha hnrec)
    hzeroField hreloadCI hreloadIprj hreloadCprj

/-! ## Section 3: Stage 2 (`consBlockCtors`) well-formedness and `NewLoads` -/

/-- Constructor freshness (`hlift₂.3`) discharged from `BlockCtorsRunJ`. -/
theorem ctorsFresh_of_blockCtorsRunJ
    {J : Judgements .anon} {env env₁ : Env .anon} {p₁ : BlockShape .anon}
    {pairs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (hCtors : BlockCtorsRunJ J env env₁ p₁ pairs ctorsAs sortsss) :
    ∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none := by
  intro cs hcs x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
  have hiP : i < pairs.length := hCtors.1 ▸ hi
  obtain ⟨ctorsA, sortss, hctA, _, hdecl⟩ := hCtors.2.2 i (pairs[i]'hiP) (List.getElem?_eq_getElem hiP)
  have hcsEq : ctorsAs[i]'hi = ctorsA := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hctA)
  rw [hcsEq] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjC : j < (pairs[i]'hiP).1.ctors.length := hdecl.1 ▸ hj
  obtain ⟨_, _, _, hrun⟩ := hdecl.2.2 j _ (ctorsA[j]'hj)
    (List.getElem?_eq_getElem hjC) (List.getElem?_eq_getElem hj)
  obtain ⟨hfr, hname, _, _, _, _, _, _, _⟩ := constantValCheckJ_props hrun.1
  rw [hname]
  exact hfr

/-- Constructor well-formedness (`hlift₂.5`) discharged from `BlockCtorsRunJ`. -/
theorem ctorsWf_of_blockCtorsRunJ
    {env env₁ : Env .anon} {p₁ : BlockShape .anon}
    {pairs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (hCtors : BlockCtorsRunJ rulesJ env env₁ p₁ pairs ctorsAs sortsss) :
    ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
      x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve env₁ = true ∧
      x.1.type.looseBVarsBounded 0 = true := by
  intro cs hcs x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
  have hiP : i < pairs.length := hCtors.1 ▸ hi
  obtain ⟨ctorsA, sortss, hctA, _, hdecl⟩ := hCtors.2.2 i (pairs[i]'hiP) (List.getElem?_eq_getElem hiP)
  have hcsEq : ctorsAs[i]'hi = ctorsA := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hctA)
  rw [hcsEq] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjC : j < (pairs[i]'hiP).1.ctors.length := hdecl.1 ▸ hj
  obtain ⟨_, _, _, hrun⟩ := hdecl.2.2 j _ (ctorsA[j]'hj)
    (List.getElem?_eq_getElem hjC) (List.getElem?_eq_getElem hj)
  obtain ⟨_, _, _, _, hfv, hlbb, hlps, hres, hannJ⟩ := constantValCheckJ_props hrun.1
  exact ⟨annot_hasFvar_false hannJ hfv, hlps, hres, annot_looseBVarsBounded hannJ hlbb⟩

/-- Constructor telescope validity (`Expr.ctorTeleOk`, used by `NewLoads.projCtorTele`)
discharged from `BlockCtorsRunJ`. -/
theorem ctorsTeleOk_of_blockCtorsRunJ
    {J : Judgements .anon} {env env₁ : Env .anon} {p₁ : BlockShape .anon}
    {pairs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (hCtors : BlockCtorsRunJ J env env₁ p₁ pairs ctorsAs sortsss) :
    ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Expr.ctorTeleOk x.1.type (p₁.nP + x.2) = true := by
  intro cs hcs x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
  have hiP : i < pairs.length := hCtors.1 ▸ hi
  obtain ⟨ctorsA, sortss, hctA, _, hdecl⟩ := hCtors.2.2 i (pairs[i]'hiP) (List.getElem?_eq_getElem hiP)
  have hcsEq : ctorsAs[i]'hi = ctorsA := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hctA)
  rw [hcsEq] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjC : j < (pairs[i]'hiP).1.ctors.length := hdecl.1 ▸ hj
  obtain ⟨hnF, _, _, hrun⟩ := hdecl.2.2 j _ (ctorsA[j]'hj)
    (List.getElem?_eq_getElem hjC) (List.getElem?_eq_getElem hj)
  obtain ⟨cbs, cbody, hstrip, hresid⟩ := hrun.2.1
  unfold structCtorResidOk at hresid
  simp only [Bool.and_eq_true, beq_iff_eq] at hresid
  unfold Expr.ctorTeleOk
  rw [hnF, hstrip]
  dsimp only
  rw [hresid.1.1]

/-- **Stage 2 `NewLoads` constructor (`env₁` → `consBlockCtors p₁.nP ctorsAs env₁`)**:
discharges `getIprj` (from `hlf₁.getIprj`), `inductRecord` & `inductBlock` (from `getCI` since
every added entry is `.ctorInfo`), `projCtorTele` (from `BlockCtorsRunJ`), `ctorIndRes` (from
`TableKeyed`), `unitLikeRaw` & `projFire` (vacuous), `eta` (from `hmodeled`), and
`projTables` & `projTablesAt` (from `hnoProjAllowed`). -/
theorem newLoads_consBlockCtors {cS₁ : Core.ScopedCtx} [cS₁.TableKeyed]
    {b₀ : Bytes.Address} {env : Env .anon}
    {J : Judgements .anon}
    {p₁ : BlockShape .anon} {pairs : List (MemberShape .anon × ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    (htwf : cS₁.t.wf = true)
    (hlf₁ : Core.ScopedLoadFacts cS₁)
    (hallow : ∀ cl, cS₁.allowed cl)
    (hext₂ : EnvExt cS₁.env (consBlockCtors p₁.nP ctorsAs cS₁.env))
    (hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hCtors : BlockCtorsRunJ J env cS₁.env p₁ pairs ctorsAs sortsss)
    (hmemLt : ctorsAs.length < UInt64.size)
    (hctorLt : ∀ cs ∈ ctorsAs, cs.length < UInt64.size)
    (hctorAddr : ∀ i (hi : i < ctorsAs.length), ∀ j (hj : j < (ctorsAs[i]'hi).length),
      ((ctorsAs[i]'hi)[j]'hj).1.name = keyOf cS₁.t (cprjAddr (ixAddr b₀) i j))
    (hprojCtor : ∀ i (hi : i < ctorsAs.length), ∀ j, j < (ctorsAs[i]'hi).length →
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS₁.E (cprjAddr (ixAddr b₀) i j) = some cm ∧
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, ixAddr b₀⟩)
    (hheldC : ∀ (b : _root_.Address), Core.HashedBlockAt cS₁.E b →
      ∀ (i j : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt cS₁.E (cprjAddr b i j) = some cm →
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, b⟩)
    (hmemInd : ∀ i < ctorsAs.length, ∃ cv caps,
      cS₁.env.find? (keyOf cS₁.t (iprjAddr (ixAddr b₀) i)) = some (.indInfo cv caps))
    (hmodeled : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False)
    (hnoProjAllowed : ∀ (bp : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).allowedTop
        "KernelModeled::proj_allowed_at" [bp, .field i] h →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → ZMod.val i < ctorsAs.length → False)
    (hunitLike : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
      ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a ap →
      loadValue h' ptr = .ok (.construct kciEnum "Induct"
        [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h' b blk →
      (consBlockCtors p₁.nP ctorsAs cS₁.env).find? (keyOf cS₁.t (ixAddr a)) = some (.indInfo cvT caps) →
      FewInductives (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx (ixAddr b) →
      (consBlockCtors p₁.nP ctorsAs cS₁.env).find? (keyOf cS₁.t (cprjAddr (ixAddr b) (ZMod.val i) 0)) =
        some (.ctorInfo cvC nPc 0) →
      (∃ cs ∈ ctorsAs, (cvC, 0) ∈ cs) →
      caps.unitlike = true ∧ caps.unitParams = ZMod.val p ∧
        (reservedBasisNames.contains (keyOf cS₁.t (ixAddr a)) = false ∨
          (ZMod.val p = 0 ∧ ∀ us,
            isUnitLikeTy (consBlockCtors p₁.nP ctorsAs cS₁.env)
              (.const (keyOf cS₁.t (ixAddr a)) us) = true)))
    (hetaIota : ∀ (pp ptr nl ty u blk : SourceValue F) (h1 h2 : Heap F) (cs1 : List (Call F))
      (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
      (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
      ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs1 →
      Bytes.RepAddressRef addrTy h1 pa pp →
      loadValue h2 ptr = .ok (.construct kciEnum "Induct"
        [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
      Bytes.RepAddressRef addrTy h2 b blk →
      (consBlockCtors p₁.nP ctorsAs cS₁.env).find? (keyOf cS₁.t (ixAddr pa)) = some (.indInfo cvT caps) →
      (consBlockCtors p₁.nP ctorsAs cS₁.env).find? (keyOf cS₁.t (cprjAddr (ixAddr b) (ZMod.val i) 0)) =
        some (.ctorInfo cvc cnP cnF) →
      (∃ (bq : SourceValue F) (h3 h4 : Heap F) (cs3 : List (Call F)),
        ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧
        Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs3 ∧
        Bytes.RepAddressRef addrTy h3 b bq) →
      (∃ (sp v : SourceValue F) (h5 h6 : Heap F) (cs5 : List (Call F)),
        ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧
        Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs5 ∧
        Bytes.RepAddressRef addrTy h5 pa sp) →
      piSortAt (ZMod.val m) (posOf cvT.levelParams cvT.type) = some l →
      (Level.subst (List.range us.length) us l).isNeverZero = true →
      (∃ cs ∈ ctorsAs, (cvc, cnF) ∈ cs) →
      (caps.eta = true ∧
        caps.etaCtor = some (keyOf cS₁.t (cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧
        caps.etaFields = cnF ∧ caps.etaParams = cnP ∧ cnP = ZMod.val m ∧
        cvc.levelParams = cvT.levelParams) ∧
        EtaUseFacts (consBlockCtors p₁.nP ctorsAs cS₁.env) (keyOf cS₁.t (ixAddr pa))
          (keyOf cS₁.t (cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF)
    (hreloadCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (i : Nat) (hi : i < ctorsAs.length) (j : Nat) (hj : j < (ctorsAs[i]'hi).length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      ixAddr a = cprjAddr (ixAddr b₀) i j →
      CIPtrRep (keyOf cS₁.t) h' ptr (.ctorInfo ((ctorsAs[i]'hi)[j]'hj).1 p₁.nP ((ctorsAs[i]'hi)[j]'hj).2))
    (hreloadCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hiLt : ZMod.val i < ctorsAs.length),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Good (liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ →
      (∃ ci₀, CIPtrRep (keyOf cS₁.t) h' ptr ci₀) ∧
      ∀ (hj : ZMod.val j < (ctorsAs[ZMod.val i]'hiLt).length),
        CIPtrRep (keyOf cS₁.t) h' ptr
          (.ctorInfo ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1 p₁.nP
            ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).2)) :
    ∀ added : List (ConstantInfo .anon),
      consBlockCtors p₁.nP ctorsAs cS₁.env = ⟨added ++ cS₁.env.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p₁.nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩) added := by
  intro added heq hmem
  let cS₂ := liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩
  have hκ : ∀ x, cS₂.κ x = keyOf cS₁.t x := fun x => congrFun cS₂.κ_eq x
  have hκ₁ : ∀ x, cS₁.κ x = keyOf cS₁.t x := fun x => congrFun cS₁.κ_eq x
  have henv₂ : cS₂.env = consBlockCtors p₁.nP ctorsAs cS₁.env := heq.symm
  have hcS₂_eq : cS₂ = liftScopedCtx cS₁ (consBlockCtors p₁.nP ctorsAs cS₁.env) := by
    simp [cS₂, liftScopedCtx, heq]
  have noInd : ∀ cv caps, ConstantInfo.indInfo cv caps ∉ added := by
    intro cv caps hm; obtain ⟨_, _, _, _, he⟩ := hmem _ hm; cases he
  have noProj : ∀ tbl, ConstantInfo.projInfo tbl ∉ added := by
    intro tbl hm; obtain ⟨_, _, _, _, he⟩ := hmem _ hm; cases he
  have hidxOfMem : ∀ {a : _root_.Address}, (∃ cn ∈ added, cn.name = keyOf cS₁.t a) →
      ∃ i, ∃ hi : i < ctorsAs.length, ∃ j, ∃ hj : j < (ctorsAs[i]'hi).length,
        a = cprjAddr (ixAddr b₀) i j := by
    intro a ⟨cn, hcn, hname⟩
    obtain ⟨cs, hcs, x, hx, rfl⟩ := hmem cn hcn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 : keyOf cS₁.t (cprjAddr (ixAddr b₀) i j) = keyOf cS₁.t a :=
      (hctorAddr i hi j hj).symm.trans hname
    exact ⟨i, hi, j, hj, (Core.keyOf_inj htwf h1).symm⟩
  have hfamIdx : ∀ {b : _root_.Address} {i : Nat},
      Core.HashedBlockAt cS₁.E b → i < UInt64.size → FamNew cS₂ added b i →
      b = ixAddr b₀ ∧ i < ctorsAs.length := by
    intro b i hbh hi64 hfam
    rcases hfam with ⟨cv, caps, _, hm⟩ | ⟨j, cv, nP, nF, hf, hm⟩
    · exact (noInd cv caps hm).elim
    · obtain ⟨cs, hcs, x, hx, hciEq⟩ := hmem _ hm
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hcs
      obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hx
      have hname : ((ctorsAs[i']'hi')[j']'hj').1.name = cS₂.κ (cprjAddr b i j) := by
        unfold Env.find? at hf
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf
      rw [hκ, hctorAddr i' hi' j' hj'] at hname
      have hcpEq : cprjAddr (ixAddr b₀) i' j' = cprjAddr b i j := Core.keyOf_inj htwf hname
      obtain ⟨cm, hrec, hinfo⟩ := hprojCtor i' hi' j' hj'
      have hrec' : Ix.Cert.recordAt cS₁.E (cprjAddr b i j) = some cm := by
        rw [← hcpEq]; exact hrec
      have hinfo' := hheldC b hbh i j cm hrec'
      rw [hinfo] at hinfo'
      have hp := Ixon.ConstantInfo.cPrj.inj hinfo'
      have hbEq : ixAddr b₀ = b := congrArg Ixon.ConstructorProj.block hp
      have hiEq64 : i'.toUInt64 = i.toUInt64 := congrArg Ixon.ConstructorProj.idx hp
      have hi'64 : i' < UInt64.size := Nat.lt_trans hi' hmemLt
      have hiEq : i' = i := by
        have h1 := congrArg UInt64.toNat hiEq64
        rw [nat_toUInt64_toNat hi'64, nat_toUInt64_toNat hi64] at h1
        exact h1
      exact ⟨hbEq.symm, hiEq ▸ hi'⟩
  have hgetCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Good cS₂.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr → (∃ cn ∈ added, cn.name = keyOf cS₁.t (ixAddr a)) →
      ∃ ci, cS₂.env.find? (cS₂.κ (ixAddr a)) = some ci ∧ CIPtrRep cS₂.κ h' ptr ci := by
    intro addr ptr h h' cs a ev good ha hn
    obtain ⟨i, hi, j, hj, haEq⟩ := hidxOfMem hn
    refine ⟨.ctorInfo ((ctorsAs[i]'hi)[j]'hj).1 p₁.nP ((ctorsAs[i]'hi)[j]'hj).2, ?_, ?_⟩
    · rw [hκ, henv₂, haEq, ← hctorAddr i hi j hj]
      exact consBlockCtors_find?_mem hndC _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    · have hκeq : cS₂.κ = keyOf cS₁.t := funext hκ
      rw [hκeq]
      exact hreloadCI addr ptr h h' cs a i hi j hj ev (hcS₂_eq ▸ good) ha haEq
  have hnotInduct : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added, cn.name = keyOf cS₁.t (ixAddr a)) → Good cS₂.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
      False := by
    intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld
    obtain ⟨i, hi, j, hj, haEq⟩ := hidxOfMem hn
    have hrep := hreloadCI addr ptr h h' cs a i hi j hj ev (hcS₂_eq ▸ good) ha haEq
    obtain ⟨v, hv, hci⟩ := hrep
    rw [hld] at hv
    have hvEq := Except.ok.inj hv
    subst hvEq
    obtain ⟨_, _, _, _, _, he, _⟩ := Core.WhnfAux.ind_inv hci
    cases he
  refine {
    getCI := hgetCI
    getCprj := by
      intro bp ptr i j h h' cs b ev hfam good hb
      have hbh := Ingress.hashedBlockAt_of_get_ci_cprj good hb ev
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      have hκeq : cS₂.κ = keyOf cS₁.t := funext hκ
      obtain ⟨h0, hspec⟩ := hreloadCprj bp ptr i j h h' cs b hiLt ev (hcS₂_eq ▸ good) hb hbEq
      refine ⟨by rw [hκeq]; exact h0, ?_⟩
      intro cv nP nF hf
      rw [hκ, henv₂, heq] at hf
      rcases find?_append_cases_inst hf with hnew | hold
      · obtain ⟨cs', hcs', x, hx, hciEq⟩ := hmem _ hnew
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
        obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hcs'
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hx
        have hname : ((ctorsAs[i']'hi')[j']'hj').1.name =
            keyOf cS₁.t (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) := by
          unfold Env.find? at hf
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf
        rw [hctorAddr i' hi' j' hj'] at hname
        have hcpEq := Core.keyOf_inj htwf hname
        obtain ⟨cm, hrec, hinfo⟩ := hprojCtor i' hi' j' hj'
        have hrec' : Ix.Cert.recordAt cS₁.E (cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) = some cm := by
          rw [← hcpEq]; exact hrec
        have hinfo' := hheldC (ixAddr b) hbh (ZMod.val i) (ZMod.val j) cm hrec'
        rw [hinfo] at hinfo'
        have hp := Ixon.ConstantInfo.cPrj.inj hinfo'
        have hi'64 : i' < UInt64.size := Nat.lt_trans hi' hmemLt
        have hj'64 : j' < UInt64.size := Nat.lt_trans hj' (hctorLt _ (List.getElem_mem hi'))
        have hj64 : ZMod.val j < UInt64.size := Nat.lt_trans (ZMod.val_lt j) (by decide)
        have hiEq : i' = ZMod.val i := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.ConstructorProj.idx hp)
          rw [nat_toUInt64_toNat hi'64, nat_toUInt64_toNat hi64] at h1
          exact h1
        have hjEq : j' = ZMod.val j := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.ConstructorProj.cidx hp)
          rw [nat_toUInt64_toNat hj'64, nat_toUInt64_toNat hj64] at h1
          exact h1
        subst hiEq hjEq
        rw [hκeq]
        exact hspec hj'
      · have hfam₁ : cS₁.FamAt (ixAddr b) (ZMod.val i) := by
          obtain ⟨cvT, capsT, hfT⟩ := hmemInd (ZMod.val i) hiLt
          exact Or.inl ⟨cvT, capsT, by rw [hκ₁, hbEq]; exact hfT⟩
        have good₁ : Core.CoreGood cS₁ cs := ⟨good.1, good.2, fun cl _ => hallow cl⟩
        have hrep := (hlf₁.getCprj bp ptr i j h h' cs b ev (hallow _) hfam₁ good₁ hb).2 cv nP nF
          (by rw [hκ₁]; exact hold)
        have hκeq' : cS₂.κ = cS₁.κ := funext fun x => (hκ x).trans (hκ₁ x).symm
        rw [hκeq']
        exact hrep
    getIprj := by
      intro bp ptr i h h' cs b ev hfam good hb
      have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      have hfam₁ : cS₁.FamAt (ixAddr b) (ZMod.val i) := by
        obtain ⟨cvT, capsT, hfT⟩ := hmemInd (ZMod.val i) hiLt
        exact Or.inl ⟨cvT, capsT, by rw [hκ₁, hbEq]; exact hfT⟩
      have good₁ : Core.CoreGood cS₁ cs := ⟨good.1, good.2, fun cl _ => hallow cl⟩
      obtain ⟨ci, hf, hrep⟩ := hlf₁.getIprj bp ptr i h h' cs b ev (hallow _) hfam₁ good₁ hb
      have hκeq' : cS₂.κ = cS₁.κ := funext fun x => (hκ x).trans (hκ₁ x).symm
      refine ⟨ci, ?_, by rw [hκeq']; exact hrep⟩
      rw [hκeq', henv₂]
      exact hext₂.find hf
    inductRecord := fun addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld =>
      (hnotInduct addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld).elim
    projTables := by
      intro bp ip ptr h h' cs b i ev good hb hip hfam _
      subst hip
      have hbh := Ingress.hashedBlockAt_of_proj_ctor good ev hb rfl
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 hfam
      obtain ⟨v_a, m_a, cs_a, _, ev_a, heq_a, _, hc_a⟩ := Obs.«KernelModeled::proj_ctor».obs ev
      rw [heq_a] at ev_a
      have good_a : Good cS₂.toCtx cs_a := good.sub (fun cl hcl => by simp [hc_a, hcl])
      exact (hnoProjAllowed bp h m_a cs_a b i ev_a
        (hallow ⟨"KernelModeled::proj_allowed_at", [bp, .field i], h⟩)
        (hcS₂_eq ▸ good_a) hb hbEq hiLt).elim
    projTablesAt := by
      intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hallM hgM hb evG hgG hs hld hblk
        j cvC nP nF hf hm _
      have hbh := Ingress.hashedBlockAt_of_get_ci_induct hgG evG hs hld hblk
      have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
      obtain ⟨hbEq, hiLt⟩ := hfamIdx hbh hi64 (Or.inr ⟨j, cvC, nP, nF, hf, hm⟩)
      exact (hnoProjAllowed bp h h' cs b i evM (hcS₂_eq ▸ hallM) (hcS₂_eq ▸ hgM) hb hbEq hiLt).elim
    unitLike := by
      intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC hm
      rcases hm with hTnew | hCnew
      · exact (noInd _ _ hTnew).elim
      · obtain ⟨cs', hcs', x, hx, hciEq⟩ := hmem _ hCnew
        obtain ⟨rfl, rfl, h0x⟩ := ConstantInfo.ctorInfo.inj hciEq
        have hx0 : (x.1, 0) ∈ cs' := by
          cases x with | mk a' b' => dsimp only at h0x ⊢; subst h0x; exact hx
        have hκ' : (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩).κ = keyOf cS₁.t := funext hκ
        have henv' : (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩).env =
            consBlockCtors p₁.nP ctorsAs cS₁.env := henv₂
        rw [hκ', henv'] at hfT hfC ⊢
        exact hunitLike ap ptr h h' cs a nl ty u blk p i b cvT caps x.1 p₁.nP ev
          (hcS₂_eq ▸ good) ha hld hb hfT (hcS₂_eq ▸ hfew) hfC ⟨cs', hcs', hx0⟩
    unitLikeRaw := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm => (noInd _ _ hm).elim
    eta := by
      intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
        hfC hnm _ ev good hb _ _ hmod _ _ _ _ hm
      rcases hm with hCnew | hTnew
      · have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
        have hi64 : ZMod.val i < UInt64.size := Nat.lt_trans (ZMod.val_lt i) (by decide)
        have hnameC : cvc.name = cS₂.κ (ixAddr ac) := by
          unfold Env.find? at hfC
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfC
        have hfC' : cS₂.env.find? (cS₂.κ (cprjAddr (ixAddr b) (ZMod.val i) j)) =
            some (.ctorInfo cvc cnP cnF) := by
          rw [← hnm, hnameC]; exact hfC
        obtain ⟨hbEq, _⟩ := hfamIdx hbh hi64 (Or.inr ⟨j, cvc, cnP, cnF, hfC', hCnew⟩)
        obtain ⟨bq, h3, h4, cs3, evM, goodM, hbM⟩ := hmod
        exact (hmodeled bq h3 h4 cs3 b evM (hcS₂_eq ▸ goodM) hbM hbEq).elim
      · exact (noInd _ _ hTnew).elim
    etaIota := by
      intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb
        hfT hfC hmul hrec hsort hnz hm
      rcases hm with hTnew | hCnew
      · exact (noInd _ _ hTnew).elim
      · obtain ⟨cs', hcs', x, hx, hciEq⟩ := hmem _ hCnew
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
        have hκ' : (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩).κ = keyOf cS₁.t := funext hκ
        have henv' : (liftScopedCtx cS₁ ⟨added ++ cS₁.env.consts⟩).env =
            consBlockCtors p₁.nP ctorsAs cS₁.env := henv₂
        rw [hκ', henv'] at hfT hfC ⊢
        exact hetaIota pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT x.1 caps p₁.nP x.2 us l ev
          (hcS₂_eq ▸ good) hpa hld hb hfT hfC
          (by obtain ⟨bq, h3, h4, cs3, evM, gM, hbM⟩ := hmul
              exact ⟨bq, h3, h4, cs3, evM, hcS₂_eq ▸ gM, hbM⟩)
          (by obtain ⟨sp, v, h5, h6, cs5, evR, hne, gR, hpR⟩ := hrec
              exact ⟨sp, v, h5, h6, cs5, evR, hne, hcS₂_eq ▸ gR, hpR⟩)
          hsort hnz ⟨cs', hcs', hx⟩
    inductBlock := fun addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld _ =>
      (hnotInduct addr ptr h h' cs a nl ty np ni nc u blk (.field i) ev hn good ha hld).elim
    projCtorTele := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
      rcases hm with hCnew | hPnew
      · obtain ⟨cs', hcs', x, hx, hciEq⟩ := hmem _ hCnew
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
        exact ctorsTeleOk_of_blockCtorsRunJ hCtors cs' hcs' x hx
      · exact (noProj _ hPnew).elim
    projFire := fun _ _ hm => (noProj _ hm).elim
    ctorIndRes := fun _ _ _ _ _ _ _ _ _ => by rw [hκ]; exact Core.Resolved.ne }

/-! ## Section 4: Stage 3 (`consBlockRecsT`) `NewRecEnvFacts` and `NewRecLoads` -/

private theorem consBlockRecsT_added_idx
    (f : Key .anon → Option (ConstantInfo .anon)) (res : Expr .anon → Bool)
    (p : BlockShape .anon) :
    ∀ (m : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockRecsT f res p m out env = ⟨added ++ env.consts⟩) ∧
        (∀ ci ∈ added, ∃ j, ∃ hj : j < out.length,
          let o := out[j]'hj
          ci = .recInfo o.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (tgtStoredRules f res o.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j)) o.2.1 o.2.2))
  | _, [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | m, (cv, M, rhss) :: rest => by
    obtain ⟨added', heq', hmem'⟩ := consBlockRecsT_added_idx f res p (m + 1) rest
    refine ⟨added' ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules f res cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)],
      fun env => ?_, fun ci hci => ?_⟩
    · simp only [consBlockRecsT, heq', List.append_assoc, List.singleton_append]
    · rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨j, hj, hciEq⟩ := hmem' ci h1
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        simpa [Nat.add_comm, Nat.add_left_comm] using hciEq
      · simp only [List.mem_singleton] at h2
        exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩

private theorem consBlockRecsT_find?_mem
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon} :
    ∀ {m : Nat} {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
      {env : Env .anon},
      (out.map (·.1.name)).Nodup →
      ∀ j (hj : j < out.length),
        let o := out[j]'hj
        (consBlockRecsT f res p m out env).find? o.1.name =
          some (.recInfo o.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            (tgtStoredRules f res o.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j)) o.2.1 o.2.2)) := by
  have hkeep : ∀ {m : Nat} {os : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
      {env : Env .anon} {k : Key .anon},
      k ∉ os.map (·.1.name) →
      (consBlockRecsT f res p m os env).find? k = env.find? k := by
    intro m os
    induction os generalizing m with
    | nil => intro _ _ _; rfl
    | cons o rest ih =>
      intro env k hnk
      simp only [List.map_cons, List.mem_cons, not_or] at hnk
      unfold consBlockRecsT
      rw [ih hnk.2, Env.find?_cons]
      have hne : o.1.name ≠ k := Ne.symm hnk.1
      simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]
  intro m out
  induction out generalizing m with
  | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons o rest ih =>
    intro env hnd j hj
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      unfold consBlockRecsT
      rw [hkeep hnd.1, Env.find?_cons]
      simp [ConstantInfo.name, ConstantInfo.toConstantVal]
    | succ j' =>
      unfold consBlockRecsT
      have hih := ih (m := m + 1)
        (env := ⟨.recInfo o.1 (p.majorIdxAt m) (p.rulePrefixAt m)
          (tgtStoredRules f res o.1 (p.majorIdxAt m) (p.rulePrefixAt m) o.2.1 o.2.2) :: env.consts⟩)
        hnd.2 j' (Nat.lt_of_succ_lt_succ hj)
      simpa [Nat.add_comm, Nat.add_left_comm] using hih

private theorem sumRules_map_ctor (f : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (nP mI rP : Nat) (recTy : Expr .anon) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (rhss : List (Expr .anon)),
      (sumRules f recName nP mI rP recTy cs rhss).map (·.ctor) =
        (cs.take rhss.length).map (·.1.name)
  | [], _ => by simp [sumRules]
  | _ :: _, [] => by simp [sumRules]
  | c :: cs, _ :: rhss => by
    simp only [sumRules, List.map_cons, recRuleBits_ctor, List.length_cons, List.take_succ_cons]
    exact congrArg (c.1.name :: ·) (sumRules_map_ctor f recName nP mI rP recTy cs rhss)

private theorem tgtStoredRules_map_ctor (f : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (cv : ConstantVal .anon) (mI rP : Nat)
    (M : TargetMajor .anon) (rhss : List (Expr .anon)) :
    (tgtStoredRules f res cv mI rP M rhss).map (·.ctor) =
      (M.ctors.take rhss.length).map (·.1.name) := by
  unfold tgtStoredRules
  cases M.member with
  | none =>
    simp only [List.map_map]
    exact sumRules_map_ctor f cv.name M.nPc mI rP cv.type M.ctors rhss
  | some _ =>
    exact sumRules_map_ctor f cv.name M.nPc mI rP cv.type M.ctors rhss

private theorem sumRules_mem_eta (f : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (nP mI rP : Nat) (recTy : Expr .anon) :
    ∀ {cs : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)} {rl : RecRule .anon},
      rl ∈ sumRules f recName nP mI rP recTy cs rhss →
      rl.eta = Ix.Kernel.recRuleEtaOf f recName rl.ctor
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | c :: cs, rhs :: rhss, rl, h => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | hmem
    · rfl
    · exact sumRules_mem_eta f recName nP mI rP recTy hmem

private theorem tgtStoredRules_mem_eta (f : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (cv : ConstantVal .anon) (mI rP : Nat)
    (M : TargetMajor .anon) (rhss : List (Expr .anon)) {rl : RecRule .anon}
    (h : rl ∈ tgtStoredRules f res cv mI rP M rhss) :
    rl.eta = Ix.Kernel.recRuleEtaOf f cv.name rl.ctor := by
  unfold tgtStoredRules at h
  cases hmem : M.member with
  | none =>
    rw [hmem] at h
    obtain ⟨rl₀, hrl₀, rfl⟩ := List.mem_map.mp h
    dsimp only
    exact sumRules_mem_eta f cv.name M.nPc mI rP cv.type hrl₀
  | some _ =>
    rw [hmem] at h
    exact sumRules_mem_eta f cv.name M.nPc mI rP cv.type h

private theorem recRuleEtaOf_consBlockRecsT {env : Env .anon}
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hext : EnvExt env (consBlockRecsT f res p 0 out env))
    (k ctor : Key .anon) :
    Ix.Kernel.recRuleEtaOf env.find? k ctor =
      Ix.Kernel.recRuleEtaOf (consBlockRecsT f res p 0 out env).find? k ctor := by
  obtain ⟨added, heq, hmem⟩ := consBlockRecsT_added f res p 0 out
  have hfindC : ∀ (x : Key .anon) (cv : ConstantVal .anon) (nP nF : Nat),
      (consBlockRecsT f res p 0 out env).find? x = some (.ctorInfo cv nP nF) →
      env.find? x = some (.ctorInfo cv nP nF) := by
    intro x cv nP nF hf
    rw [heq] at hf
    rcases find?_append_cases_inst hf with hnew | hold
    · obtain ⟨_, _, _, _, _, he⟩ := hmem _ hnew; cases he
    · exact hold
  have hfindI : ∀ (x : Key .anon) (cv : ConstantVal .anon) (caps : IndCaps .anon),
      (consBlockRecsT f res p 0 out env).find? x = some (.indInfo cv caps) →
      env.find? x = some (.indInfo cv caps) := by
    intro x cv caps hf
    rw [heq] at hf
    rcases find?_append_cases_inst hf with hnew | hold
    · obtain ⟨_, _, _, _, _, he⟩ := hmem _ hnew; cases he
    · exact hold
  unfold Ix.Kernel.recRuleEtaOf
  cases hc : env.find? ctor with
  | none =>
    cases hc' : (consBlockRecsT f res p 0 out env).find? ctor with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo cv nP nF =>
        have := hfindC ctor cv nP nF hc'
        rw [hc] at this; cases this
      | _ => rfl
  | some ci =>
    rw [hext.find hc]
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases hfn : (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        cases hT : env.find? T with
        | none =>
          cases hT' : (consBlockRecsT f res p 0 out env).find? T with
          | none => rfl
          | some ciT =>
            cases ciT with
            | indInfo cvT caps =>
              have := hfindI T cvT caps hT'
              rw [hT] at this; cases this
            | _ => rfl
        | some ciT =>
          rw [hext.find hT]
      | _ => rfl
    | _ => rfl

private theorem sumRules_plain_mem (f : Key .anon → Option (ConstantInfo .anon))
    (recName : Key .anon) (nP mI rP : Nat) (recTy : Expr .anon) :
    ∀ {cs : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)} {rl : RecRule .anon},
      rl ∈ sumRules f recName nP mI rP recTy cs rhss →
      rl.fire = .plain →
      ∃ c ∈ cs, c.1.name = rl.ctor ∧ Expr.recRulePlain recTy mI rP nP c.1.levelParams = true
  | [], _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | c :: cs, _ :: rhss, rl, h, hpl => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | hmem
    · refine ⟨c, List.mem_cons_self, rfl, ?_⟩
      simp only [recRuleBits] at hpl
      cases hok : Expr.recRulePlain recTy mI rP nP c.1.levelParams with
      | true => rfl
      | false => rw [hok] at hpl; cases hpl
    · obtain ⟨c', hc', hnm, hok⟩ := sumRules_plain_mem f recName nP mI rP recTy hmem hpl
      exact ⟨c', List.mem_cons_of_mem _ hc', hnm, hok⟩

private theorem tgtStoredRules_plain_mem (f : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (cv : ConstantVal .anon) (mI rP : Nat)
    (M : TargetMajor .anon) (rhss : List (Expr .anon)) {rl : RecRule .anon}
    (h : rl ∈ tgtStoredRules f res cv mI rP M rhss) (hpl : rl.fire = .plain) :
    M.member.isSome = true ∧
    ∃ c ∈ M.ctors, c.1.name = rl.ctor ∧
      Expr.recRulePlain cv.type mI rP M.nPc c.1.levelParams = true := by
  unfold tgtStoredRules at h
  cases hm : M.member with
  | none =>
    rw [hm] at h
    obtain ⟨rl₀, _, rfl⟩ := List.mem_map.mp h
    dsimp only at hpl
    unfold auxRuleFireR at hpl
    split at hpl <;> cases hpl
  | some m =>
    rw [hm] at h
    exact ⟨rfl, sumRules_plain_mem f cv.name M.nPc mI rP cv.type h hpl⟩

private theorem piDomAt_of_stripPis :
    ∀ {n : Nat} {e : Expr .anon} {pre : List (Expr .anon × BinderMeta)}
      {D rest : Expr .anon} {bm : BinderMeta},
      e.stripPis n = some (pre, .forallE D rest bm) → piDomAt n e = some D
  | 0, .forallE D rest bm, _, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h2⟩ := h
    obtain ⟨rfl, _, _⟩ := Expr.forallE.inj h2
    rfl
  | 0, .bvar _, _, _, _, _, h | 0, .fvar _ _, _, _, _, _, h | 0, .sort _, _, _, _, _, h
  | 0, .const _ _, _, _, _, _, h | 0, .app _ _, _, _, _, _, h | 0, .lam _ _ _, _, _, _, _, h
  | 0, .letE _ _ _ _, _, _, _, _, h | 0, .lit _, _, _, _, _, h | 0, .proj _ _ _, _, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases h.2
  | n + 1, .forallE _ body _, _, _, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨pre', b'⟩, hst', he⟩ := h
    obtain ⟨_, rfl⟩ := Prod.mk.inj he
    simp only [piDomAt]
    exact piDomAt_of_stripPis hst'
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

/-- **Stage 3 `NewRecEnvFacts` constructor (`env_ctors` → `consBlockRecsT ... env_ctors`)**:
discharges `recEta` unconditionally (from `tgtStoredRules` + `EnvExt`), `recRules` nodup &
firing/ctor-stored (from `StoreInv env_recs` + nodup of `M.ctors`), and the `piDomAt` / `getAppFn` /
`take nP` parts of `recPlain` (from `tgtStoredRules` + `Expr.recRulePlain`). -/
theorem newRecEnvFacts_consBlockRecsT {cS₂ : Core.ScopedCtx} [cS₂.TableKeyed]
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hext₃ : EnvExt cS₂.env
      (consBlockRecsT cS₂.env.find? (·.constsResolve cS₂.env) p 0 out cS₂.env))
    (hstoreRecs : Ix.Kernel.Open.StoreInv
      (consBlockRecsT cS₂.env.find? (·.constsResolve cS₂.env) p 0 out cS₂.env))
    (hndOut : (out.map (·.1.name)).Nodup)
    (hndCtors : ∀ o ∈ out, (o.2.1.ctors.map (·.1.name)).Nodup)
    (hctorsStored : ∀ o ∈ out, ∀ c ∈ o.2.1.ctors,
      cS₂.env.find? c.1.name = some (.ctorInfo c.1 o.2.1.nPc c.2))
    (hmajorProj : ∀ (j : Nat) (o : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some o →
      ∀ (p' : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
        (piDomAt (p.majorIdxAt j) o.1.type).map (·.getAppFn) = some (.const (cS₂.toCtx.κ p') us) →
        Ix.Cert.recordAt cS₂.E p' = some cm → cm.info = .iPrj ip →
        ∀ k (c : ConstantVal .anon × Nat), o.2.1.ctors[k]? = some c →
          c.1.name = cS₂.toCtx.κ (cprjAddr ip.block ip.idx.toNat k))
    (hplainDrop : ∀ (j : Nat) (o : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some o → o.2.1.member.isSome = true →
      ∀ D, piDomAt (p.majorIdxAt j) o.1.type = some D →
        D.getAppArgs.drop o.2.1.nPc =
          (List.range (p.majorIdxAt j - p.rulePrefixAt j)).map
            fun i => .bvar (p.majorIdxAt j - p.rulePrefixAt j - 1 - i))
    (hmajorRecord : ∀ (j : Nat) (o : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some o →
      o.2.1.ctors ≠ [] → o.2.2 ≠ [] →
      ∀ (p' : _root_.Address) (us : List KLevel),
        (piDomAt (p.majorIdxAt j) o.1.type).map (·.getAppFn) = some (.const (cS₂.toCtx.κ p') us) →
        ∃ cm, Ix.Cert.recordAt cS₂.E p' = some cm)
    (hctorHead : ∀ (j : Nat) (o : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some o →
      (∀ (c : ConstantVal .anon × Nat) (T : KKey) (us : List KLevel),
        c ∈ o.2.1.ctors →
        (piDomAt (p.majorIdxAt j) o.1.type).map (·.getAppFn) = some (.const T us) →
        ∃ tus, (Ix.Kernel.Expr.piResult c.1.type).getAppFn = .const T tus) ∨
      RecNotKAt cS₂.E o.1.name) :
    NewRecEnvFacts cS₂.toCtx
      (consBlockRecsT cS₂.env.find? (·.constsResolve cS₂.env) p 0 out cS₂.env) out := by
  let env_recs := consBlockRecsT cS₂.env.find? (·.constsResolve cS₂.env) p 0 out cS₂.env
  have hrecOfFind : ∀ {k cv mI rP rls},
      (∃ o ∈ out, o.1 = cv) → env_recs.find? k = some (.recInfo cv mI rP rls) →
      ∃ j, ∃ hj : j < out.length,
        let o := out[j]'hj
        k = o.1.name ∧ cv = o.1 ∧ mI = p.majorIdxAt j ∧ rP = p.rulePrefixAt j ∧
        rls = tgtStoredRules cS₂.env.find? (·.constsResolve cS₂.env) o.1
          (p.majorIdxAt j) (p.rulePrefixAt j) o.2.1 o.2.2 := by
    intro k cv mI rP rls ⟨o, ho, hcvEq⟩ hfind
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    have hkName : cv.name = k := by
      unfold Env.find? at hfind
      simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfind
    have hk : k = (out[j]'hj).1.name := hkName.symm.trans (congrArg ConstantVal.name hcvEq.symm)
    have hfJ := consBlockRecsT_find?_mem (f := cS₂.env.find?) (res := (·.constsResolve cS₂.env))
      (p := p) (m := 0) (env := cS₂.env) hndOut j hj
    dsimp only at hfJ
    simp only [Nat.zero_add] at hfJ
    rw [← hk] at hfJ
    have hciEq := ConstantInfo.recInfo.inj (Option.some.inj (hfind.symm.trans hfJ))
    exact ⟨j, hj, hk, hciEq.1, hciEq.2.1, hciEq.2.2.1, hciEq.2.2.2⟩
  refine {
    recRules := by
      intro k cv mI rP rls ho hfind
      obtain ⟨j, hj, _, rfl, rfl, rfl, rfl⟩ := hrecOfFind ho hfind
      refine ⟨?_, ?_, ?_⟩
      · rw [tgtStoredRules_map_ctor]
        have hsub : ((out[j]'hj).2.1.ctors.take (out[j]'hj).2.2.length).map (·.1.name) =
            ((out[j]'hj).2.1.ctors.map (·.1.name)).take (out[j]'hj).2.2.length := by
          rw [List.map_take]
        rw [hsub]
        exact (hndCtors _ (List.getElem_mem hj)).sublist (List.take_sublist _ _)
      · intro rl hrl
        exact hstoreRecs.recRules_fire hfind hrl
      · intro p' cm ip us hdom hrec hinfo k' rl hrl
        have hmap := tgtStoredRules_map_ctor cS₂.env.find? (·.constsResolve cS₂.env)
          (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j) (out[j]'hj).2.1 (out[j]'hj).2.2
        have hgetMap : ((tgtStoredRules cS₂.env.find? (·.constsResolve cS₂.env)
            (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j) (out[j]'hj).2.1 (out[j]'hj).2.2).map
            (·.ctor))[k']? = some rl.ctor := by
          rw [List.getElem?_map, hrl]; rfl
        rw [hmap, List.getElem?_map, List.getElem?_take] at hgetMap
        split at hgetMap
        · cases hct : (out[j]'hj).2.1.ctors[k']? with
          | none => rw [hct] at hgetMap; cases hgetMap
          | some c =>
            rw [hct] at hgetMap
            have hctorEq : c.1.name = rl.ctor := Option.some.inj hgetMap
            rw [← hctorEq]
            exact hmajorProj j (out[j]'hj) (List.getElem?_eq_getElem hj) p' cm ip us
              hdom hrec hinfo k' c hct
        · cases hgetMap
    recPlain := by
      intro k cv mI rP rls rl cvj nP nF ho hfind hrl hpl hctor
      obtain ⟨j, hj, _, rfl, rfl, rfl, rfl⟩ := hrecOfFind ho hfind
      obtain ⟨hmemSome, c, hcMem, hcName, hok⟩ :=
        tgtStoredRules_plain_mem cS₂.env.find? (·.constsResolve cS₂.env)
          (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j) (out[j]'hj).2.1 (out[j]'hj).2.2 hrl hpl
      have hstored := hext₃.find (hctorsStored _ (List.getElem_mem hj) c hcMem)
      rw [hcName, hctor] at hstored
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hstored)
      unfold Expr.recRulePlain at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, _⟩, hmatch⟩ := hok
      cases hst : (out[j]'hj).1.type.stripPis (p.majorIdxAt j) with
      | none => rw [hst] at hmatch; cases hmatch
      | some pair =>
        rcases pair with ⟨pre, body⟩
        rw [hst] at hmatch
        cases body with
        | forallE D rest bm =>
          dsimp only at hmatch
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨hfnOk, htakeOk⟩ := hmatch
          cases hfn : D.getAppFn with
          | const T ls =>
            rw [hfn] at hfnOk
            simp only [decide_eq_true_eq] at hfnOk
            have hpiDom : piDomAt (p.majorIdxAt j) (out[j]'hj).1.type = some D :=
              piDomAt_of_stripPis hst
            refine ⟨D, T, hpiDom, by rw [hfn, hfnOk], htakeOk, ?_⟩
            exact hplainDrop j (out[j]'hj) (List.getElem?_eq_getElem hj) hmemSome D hpiDom
          | _ => rw [hfn] at hfnOk; cases hfnOk
        | _ => cases hmatch
    recMajorRecord := by
      intro k cv mI rP rls p' us ho hfind hne hdom
      obtain ⟨j, hj, _, rfl, rfl, rfl, rfl⟩ := hrecOfFind ho hfind
      have hctNe : (out[j]'hj).2.1.ctors ≠ [] := by
        intro h0
        apply hne
        have hlen := congrArg List.length (tgtStoredRules_map_ctor cS₂.env.find?
          (·.constsResolve cS₂.env) (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j)
          (out[j]'hj).2.1 (out[j]'hj).2.2)
        simp [h0] at hlen
        exact hlen
      have hrhNe : (out[j]'hj).2.2 ≠ [] := by
        intro h0
        apply hne
        have hlen := congrArg List.length (tgtStoredRules_map_ctor cS₂.env.find?
          (·.constsResolve cS₂.env) (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j)
          (out[j]'hj).2.1 (out[j]'hj).2.2)
        rw [h0] at hlen ⊢
        simp at hlen
        exact hlen
      exact hmajorRecord j (out[j]'hj) (List.getElem?_eq_getElem hj) hctNe hrhNe p' us hdom
    ruleCtorHead := by
      intro k cv mI rP rls ho hfind
      obtain ⟨j, hj, rfl, rfl, rfl, rfl, rfl⟩ := hrecOfFind ho hfind
      rcases hctorHead j (out[j]'hj) (List.getElem?_eq_getElem hj) with hhead | hnotK
      · left
        intro rl cvj nP nF T us hrl hctor hdom
        have hmemCtor : rl.ctor ∈ (tgtStoredRules cS₂.env.find? (·.constsResolve cS₂.env)
            (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j) (out[j]'hj).2.1 (out[j]'hj).2.2).map
            (·.ctor) := List.mem_map_of_mem hrl
        rw [tgtStoredRules_map_ctor] at hmemCtor
        obtain ⟨c, hcTake, hcName⟩ := List.mem_map.mp hmemCtor
        have hcMem : c ∈ (out[j]'hj).2.1.ctors := List.mem_of_mem_take hcTake
        have hstored := hext₃.find (hctorsStored _ (List.getElem_mem hj) c hcMem)
        rw [hcName, hctor] at hstored
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hstored)
        exact hhead c T us hcMem hdom
      · right; exact hnotK
    recEta := by
      intro k cv mI rP rl ho hfind
      obtain ⟨j, hj, rfl, rfl, rfl, rfl, hrls⟩ := hrecOfFind ho hfind
      have hrlMem : rl ∈ tgtStoredRules cS₂.env.find? (·.constsResolve cS₂.env)
          (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j) (out[j]'hj).2.1 (out[j]'hj).2.2 := by
        rw [← hrls]; exact List.mem_cons_self
      exact (tgtStoredRules_mem_eta _ _ _ _ _ _ _ hrlMem).trans
        (recRuleEtaOf_consBlockRecsT hext₃ (out[j]'hj).1.name rl.ctor) }

/-- **Stage 3 `NewRecLoads` constructor (`env_ctors` → `consBlockRecsT ... env_ctors`)**:
discharges `inductRecord` and `inductBlock` automatically from `getCI` (every added constant is
`.recInfo`, whose `"Rec"` tag contradicts `"Induct"`). -/
theorem newRecLoads_consBlockRecsT {cS₂ : Core.ScopedCtx} [cS₂.TableKeyed]
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hndOut : (out.map (·.1.name)).Nodup)
    (hreloadCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (j : Nat) (hj : j < out.length),
      let o := out[j]'hj
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Good (liftScopedCtx cS₂ (consBlockRecsT f res p 0 out cS₂.env)).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      o.1.name = keyOf cS₂.t (ixAddr a) →
      CIPtrRep (keyOf cS₂.t) h' ptr (.recInfo o.1 (p.majorIdxAt j) (p.rulePrefixAt j)
        (tgtStoredRules f res o.1 (p.majorIdxAt j) (p.rulePrefixAt j) o.2.1 o.2.2))) :
    ∀ added : List (ConstantInfo .anon),
      consBlockRecsT f res p 0 out cS₂.env = ⟨added ++ cS₂.env.consts⟩ →
      (∀ ci ∈ added, ∃ o ∈ out, ∃ mI rP rules, ci = .recInfo o.1 mI rP rules) →
      NewRecLoads (liftScopedCtx cS₂ ⟨added ++ cS₂.env.consts⟩) added := by
  intro added heq _
  obtain ⟨added₀, heq₀, hmem₀⟩ := consBlockRecsT_added_idx f res p 0 out
  have haddedEq : added₀ = added := by
    have h1 : added₀ ++ cS₂.env.consts = added ++ cS₂.env.consts :=
      congrArg Env.consts ((heq₀ cS₂.env).symm.trans heq)
    exact list_append_cancel_right h1
  subst haddedEq
  let cS₃ := liftScopedCtx cS₂ ⟨added₀ ++ cS₂.env.consts⟩
  have hκ : ∀ x, cS₃.κ x = keyOf cS₂.t x := fun x => congrFun cS₃.κ_eq x
  have henv₃ : cS₃.env = consBlockRecsT f res p 0 out cS₂.env := (heq₀ cS₂.env).symm
  have hcS₃_eq : cS₃ = liftScopedCtx cS₂ (consBlockRecsT f res p 0 out cS₂.env) := by
    simp [cS₃, liftScopedCtx, heq₀]
  have hnotInduct : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      (∃ cn ∈ added₀, cn.name = keyOf cS₂.t (ixAddr a)) → Good cS₃.toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      loadValue h' ptr = .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
      False := by
    intro addr ptr h h' cs a nl ty np ni nc u blk idx ev ⟨cn, hcn, hname⟩ good ha hld
    obtain ⟨j, hj, hciEq⟩ := hmem₀ cn hcn
    subst hciEq
    have hname' : (out[j]'hj).1.name = keyOf cS₂.t (ixAddr a) := hname
    have hrep := hreloadCI addr ptr h h' cs a j hj ev (hcS₃_eq ▸ good) ha hname'
    obtain ⟨v, hv, hci⟩ := hrep
    rw [hld] at hv
    have hvEq := Except.ok.inj hv
    subst hvEq
    obtain ⟨_, _, _, _, _, he, _⟩ := Core.WhnfAux.ind_inv hci
    cases he
  refine {
    getCI := by
      intro addr ptr h h' cs a ev good ha ⟨cn, hcn, hname⟩
      obtain ⟨j, hj, hciEq⟩ := hmem₀ cn hcn
      subst hciEq
      have hname' : (out[j]'hj).1.name = keyOf cS₂.t (ixAddr a) := hname
      refine ⟨.recInfo (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j)
        (tgtStoredRules f res (out[j]'hj).1 (p.majorIdxAt j) (p.rulePrefixAt j)
          (out[j]'hj).2.1 (out[j]'hj).2.2), ?_, ?_⟩
      · rw [hκ, henv₃, ← hname']
        simpa using consBlockRecsT_find?_mem (f := f) (res := res) (p := p) (m := 0) hndOut j hj
      · have hκeq : cS₃.κ = keyOf cS₂.t := funext hκ
        rw [hκeq]
        exact hreloadCI addr ptr h h' cs a j hj ev (hcS₃_eq ▸ good) ha hname'
    inductRecord := fun addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld =>
      (hnotInduct addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld).elim
    inductBlock := fun addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld _ =>
      (hnotInduct addr ptr h h' cs a nl ty np ni nc u blk (.field i) ev hn good ha hld).elim }

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.etaStable_of_etaShape
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.etaStable_of_uniformInv
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.etaStable_consBlockInds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.etaStable_consBlockCtors_of_etaFamiliesClosed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.etaStable_consBlockCtors_of_etaCtorStored
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.etaStable_consBlockRecsT
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.annot_hasFvar_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.annot_looseBVarsBounded
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formerWf_of_formerCore
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formerWf_of_formerOk
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.newLoads_consBlockInds_narrow
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.newLoads_consBlockInds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorsFresh_of_blockCtorsRunJ
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorsWf_of_blockCtorsRunJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorsTeleOk_of_blockCtorsRunJ
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.newLoads_consBlockCtors
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.newRecEnvFacts_consBlockRecsT
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.newRecLoads_consBlockRecsT
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
