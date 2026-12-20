import IxVM_A_Refinement.Decl.UniformFold
import IxVM_A_Refinement.Decl.UniformTwin
import IxVM_A_Refinement.Ordinary.UniformEtaExtra
import IxVM_A_Refinement.Ordinary.UniformStoreAr
import IxCK.Kernel.Model.Inductives.NativeCover
import IxCK.Kernel.Model.Inductives.NativeAtRecLate
import IxCK.Kernel.Model.StoreArNative
import IxCK.Kernel.Audit.Axioms

/-! # Uniform invariant preservation across direct native inductives and standalone late recursors

Wraps `IxCK.Kernel.Model.Inductives.NativeCover` (zero `HasModel`, zero `RecK`, zero channel-7)
to prove full preservation of `UniformStoreInv`, `InvReg`, `Clean`, `nodup`, `UniformEtaExtra`,
`AuxRootSynced`, and `ThmLevels ∧ StoreArR` across all three direct native routes:

1. **1-member telescope-former native inductive (`DeclNativeBlockNoRecRunJ rulesJ`)**:
   uses `nativeBlockCapsAt` and registers `⟨p, cvTa, cvTa, ctorsA⟩` in `Reg`.
2. **1-member alias-former native inductive (`DeclNativeNoRecRunJ rulesJ` with `¬ HasInstSort`)**:
   uses `nativeCapsAt` and registers `⟨p, cvS, cvTa, ctorsA⟩` in `Reg` with `NativeFamStored`.
3. **Standalone late recursor (`DeclNativeRecLateRunJ rulesJ` with `hfam : Reg fam`)**:
   keeps `Reg`, `UniformStoreInv`, `InvReg`, `UniformEtaExtra`, `AuxRootSynced`, and
   `ThmLevels ∧ StoreArR`.

Also defines `NativeCapsRegComplete`, `UniformEnvInvReg`, and `UniformEnvInv` (in
`IxVM_A.Ordinary`) together with their preservation across plain steps, definition folds,
uniform block routes, twin recursor blocks, and all three native routes.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

namespace IxVM.Refinement.Decl.Uniform

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxVM.Consistency (isModelAux claimedEnv)
open IxVM_A.Ordinary (UniformEtaExtra)

universe u

/-! ## Section 0: Shared native route helpers -/

private theorem clean_of_nonAux_nat {ci : ConstantInfo .anon} (hn : NonAuxKey ci.name) :
    isModelAux ci = false := by
  unfold isModelAux
  cases eq : ci.name with
  | aux base slot => exact absurd eq (hn base slot)
  | _ => rfl

private theorem find?_none_of_append_none_nat {added : List (ConstantInfo .anon)} {env : Env .anon}
    {k : Key .anon} (h : (⟨added ++ env.consts⟩ : Env .anon).find? k = none) :
    (∀ ci ∈ added, ci.name ≠ k) ∧ env.find? k = none := by
  unfold Env.find? at h
  rw [List.find?_append] at h
  cases ha : added.find? (·.name == k) with
  | some ci => rw [ha] at h; exact nomatch h
  | none =>
    rw [ha] at h
    refine ⟨?_, h⟩
    intro ci hci heq
    have := List.find?_eq_none.mp ha ci hci
    exact this (beq_iff_eq.mpr heq)

private theorem nodup_append_fresh_nat {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hndNew : (new.map (·.name)).Nodup)
    (hndEnv : (env.consts.map (·.name)).Nodup)
    (hfresh : ∀ ci ∈ new, env.find? ci.name = none) :
    ((new ++ env.consts).map (·.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hndNew, hndEnv, ?_⟩
  intro k hkNew k' hkEnv hEq
  subst hEq
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hkNew
  obtain ⟨ci', hci', hname'⟩ := List.mem_map.mp hkEnv
  have hsome : (env.find? ci.name).isSome = true := by
    unfold Env.find?
    exact List.find?_isSome.mpr ⟨ci', hci', by simpa using hname'⟩
  rw [hfresh ci hci] at hsome
  cases hsome

private theorem nodup_append_disj_nat {l₁ l₂ : List (ConstantInfo .anon)}
    (h1 : (l₁.map (·.name)).Nodup) (h2 : (l₂.map (·.name)).Nodup)
    (hdisj : ∀ ci ∈ l₁, ∀ cj ∈ l₂, ci.name ≠ cj.name) :
    ((l₁ ++ l₂).map (·.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h1, h2, fun k hk1 k' hk2 heq => ?_⟩
  subst heq
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hk1
  obtain ⟨cj, hcj, hEq⟩ := List.mem_map.mp hk2
  exact hdisj ci hci cj hcj hEq.symm

private theorem nodup_of_levelParam_nodup_nat :
    ∀ {l : List LevelParam}, LevelParam.nodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_levelParam_nodup_nat h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at hc
    exact nomatch hc

private theorem sumCtorsRunJ_names_eq_nat {J : Judgements .anon}
    {env₀ env : Env .anon} {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal .anon}
    {ctors : List (ConstantVal .anon × Nat)} {ctorsA : List (ConstantVal .anon × Nat)}
    {sortss : List (List Level)}
    (h : SumCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa ctors ctorsA sortss) :
    ctorsA.map (·.1.name) = ctors.map (·.1.name) := by
  obtain ⟨hlen, -, hall⟩ := h
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < ctors.length := by simpa using h2
    obtain ⟨-, _, -, hrun⟩ := hall i ctors[i] ctorsA[i]
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
    exact hrun.names.1

private theorem consSumCtors_added_nat (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consSumCtors nP cs env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = (cs.map (·.1.name)).reverse ∧
        ∀ ci ∈ added, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [] => ⟨[], fun _ => rfl, rfl, fun _ h => nomatch h⟩
  | c :: rest => by
    obtain ⟨added, heq, hnames, hmem⟩ := consSumCtors_added_nat nP rest
    refine ⟨added ++ [.ctorInfo c.1 nP c.2], fun env => ?_, ?_, ?_⟩
    · simp only [consSumCtors, heq, List.append_assoc, List.singleton_append]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hnames]; rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := hmem ci h1
        exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
      · rw [List.mem_singleton] at h2
        exact ⟨c, List.mem_cons_self, h2⟩

private theorem checkNativeTable_env_cases_nat {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)} {X env₂ : Env .anon}
    (hTbl : Ix.Kernel.checkNativeTable (m := CheckM .anon) p ctorsA sortss X = .ok env₂) :
    env₂ = X ∨
      ∃ tbl : ProjTable .anon,
        tbl.structName = p.cvT.name ∧
        X.find? (projTableName p.cvT.name) = none ∧
        env₂ = ⟨.projInfo tbl :: X.consts⟩ := by
  unfold Ix.Kernel.checkNativeTable at hTbl
  cases ctorsA with
  | nil =>
    simp only at hTbl; injection hTbl with heq; exact Or.inl heq.symm
  | cons cA cs =>
    cases cs with
    | cons _ _ =>
      simp only at hTbl; injection hTbl with heq; exact Or.inl heq.symm
    | nil =>
      cases sortss with
      | nil =>
        simp only at hTbl; injection hTbl with heq; exact Or.inl heq.symm
      | cons sorts srest =>
        cases srest with
        | cons _ _ =>
          simp only at hTbl; injection hTbl with heq; exact Or.inl heq.symm
        | nil =>
          simp only at hTbl
          split at hTbl
          · obtain ⟨bodies, -, -, -, hfr, rfl⟩ := checkStructProjTable_inv hTbl
            exact Or.inr ⟨⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
              bodies, structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩, rfl, hfr, rfl⟩
          · injection hTbl with heq; exact Or.inl heq.symm

/-- Extract `NonAuxKey` for the former and every constructor of a block accepted by
`nativePartsAt?`. -/
theorem nativePartsAt?_nonAux {nP nIdx : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : NativeParts .anon}
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name) :
    NonAuxKey p₀.cvT.name ∧ ∀ c ∈ p₀.ctors, NonAuxKey c.1.name := by
  unfold nativePartsAt? at hdp
  cases block with
  | nil => exact nomatch hdp
  | cons hd rest =>
    cases hd with
    | indInfo cvT caps =>
      dsimp only at hdp
      split at hdp
      · obtain ⟨caps₀, cs, mI₀, rP₀, rules₀, hblk, hctors⟩ := Decl.nativeParts?_block_eq hdp
        have hhd := List.cons.inj hblk
        obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj hhd.1
        have hrestEq : rest ++ [nativeRecStubAt p₀.cvT nP nIdx rest.length] =
            cs.map (fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2) ++
              [.recInfo p₀.cvR mI₀ rP₀ rules₀] := hhd.2
        have hcsRest : cs.map (fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2) = rest := by
          have h1 := List.append_inj_left' hrestEq (by simp)
          exact h1.symm
        refine ⟨hnames _ List.mem_cons_self, fun c hc => ?_⟩
        rw [hctors] at hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        have hmem : ConstantInfo.ctorInfo c'.1 c'.2.1 c'.2.2 ∈ rest := by
          rw [← hcsRest]; exact List.mem_map.mpr ⟨c', hc', rfl⟩
        exact hnames _ (List.mem_cons_of_mem _ hmem)
      · exact nomatch hdp
    | _ => exact nomatch hdp

private theorem auxRootSynced_of_base_prepend_nat {env : Env .anon}
    {new : List (ConstantInfo .anon)}
    (haux : Decl.AuxRootSynced env)
    (hbase : ∀ ci ∈ new, Decl.isBaseKey ci.name = true) :
    Decl.AuxRootSynced ⟨new ++ env.consts⟩ :=
  haux.of_prepend fun ci hci => by
    rw [Decl.base_of_isBaseKey (hbase ci hci)]
    exact Decl.env_find?_isSome_of_mem_prefix hci

private theorem sumCtorRunJ_lpsNodup {J : Judgements .anon} {env₀ env : Env .anon}
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal .anon} {nF : Nat}
    {cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    (h : SumCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    cvCa.levelParams.Nodup := by
  obtain ⟨_, hck⟩ := h.check
  obtain ⟨_, _, _, hnd, _⟩ := hck.inv
  rw [hck.levelParams_eq]
  exact nodup_of_levelParam_nodup_nat hnd

private theorem sumCtorRunJ_zeroIdx_shape {J : Judgements .anon} {env₀ env : Env .anon}
    {T : Key .anon} {lps : List LevelParam} {nP : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal .anon} {nF : Nat}
    {cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    (hlpsEq : cvC.levelParams = lps)
    (h : SumCtorRunJ J env₀ env T lps nP 0 resSort isProp large cvC nF cvTa cvCa sorts) :
    ∃ cbs, cvCa.type.stripPis (nP + nF) = some (cbs,
      Expr.mkAppN (.const T (cvCa.levelParams.map .param)) (Ix.Kernel.structPsAt nF nP)) := by
  have hlpsCa : cvCa.levelParams = lps := h.names.2.1.trans hlpsEq
  obtain ⟨_, ⟨cbs, es, hstrip, hes⟩, _⟩ := h
  have hesNil : es = [] := List.eq_nil_of_length_eq_zero hes
  subst hesNil
  rw [List.append_nil, ← hlpsCa] at hstrip
  exact ⟨cbs, hstrip⟩

/-! ## Section 1: Route 1 — 1-member telescope-former native inductive (`DeclNativeBlockNoRecRunJ`) -/

section NativeBlockNoRec

variable {V : Type u} [SetTheory V] {env env₂ : Env .anon}
  {block : List (ConstantInfo .anon)} {nP nIdx : Nat} {p₀ : NativeParts .anon}

/-- List-append decomposition of `DeclNativeBlockNoRecRunJ`. -/
theorem nativeBlockNoRec_decomp
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    ∃ new : List (ConstantInfo .anon),
      env₂ = ⟨new ++ env.consts⟩ ∧
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ ci ∈ new, ci.name = p₀.cvT.name ∨ ci.name ∈ p₀.ctors.map (·.1.name) ∨
        ∃ tbl : ProjTable .anon, ci = .projInfo tbl ∧ tbl.structName = p₀.cvT.name) := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁S, -⟩, -, -⟩ := hInd.shape
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁S.symm.trans henv₁))).1).1
  cases hcvSTa
  have hTname : cvTa.name = p₀.cvT.name := hccvT.name_eq.trans hTname₀
  have hTfresh : env.find? cvTa.name = none := by rw [hccvT.name_eq]; exact hccvT.fresh
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsNames]; exact hnd₀
  have hfreshC_env₁ : ∀ c ∈ ctorsA, env₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] c (List.getElem?_eq_getElem hjl) hj
    rw [hrunC.names.1]; exact hrunC.names.2.2.1
  obtain ⟨AC, hAC, hACn, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  have hACnd : (AC.map (·.name)).Nodup := by rw [hACn, List.nodup_reverse]; exact hndA
  have hACfr_env₁ : ∀ ci ∈ AC, env₁.find? ci.name = none := by
    intro ci hci
    obtain ⟨c, hc, rfl⟩ := hACm ci hci
    exact hfreshC_env₁ c hc
  let indCI : ConstantInfo .anon := .indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)
  have hACind_nd : ((AC ++ [indCI]).map (·.name)).Nodup := by
    refine nodup_append_disj_nat hACnd (List.nodup_singleton _) fun ci hci cj hcj heq => ?_
    obtain rfl := List.mem_singleton.mp hcj
    have hfr := hACfr_env₁ ci hci
    rw [henv₁, heq] at hfr
    have hs := Ix.Kernel.Env.find?_cons_self indCI env
    rw [hs] at hfr
    exact nomatch hfr
  have hACind_fr : ∀ ci ∈ AC ++ [indCI], env.find? ci.name = none := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · have hfr := hACfr_env₁ ci h1
      rw [henv₁] at hfr
      exact (find?_none_of_append_none_nat (added := [indCI]) (env := env) hfr).2
    · obtain rfl := List.mem_singleton.mp h2
      exact hTfresh
  have hACind_names : ∀ ci ∈ AC ++ [indCI],
      ci.name = p₀.cvT.name ∨ ci.name ∈ p₀.ctors.map (·.1.name) ∨
        ∃ tbl : ProjTable .anon, ci = .projInfo tbl ∧ tbl.structName = p₀.cvT.name := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := hACm ci h1
      exact Or.inr (Or.inl (by rw [← hctorsNames]; exact List.mem_map_of_mem hc))
    · obtain rfl := List.mem_singleton.mp h2
      exact Or.inl hTname
  have hXeq : consSumCtors p.nP ctorsA env₁ = ⟨(AC ++ [indCI]) ++ env.consts⟩ := by
    rw [hAC env₁, henv₁, List.append_assoc]; rfl
  rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, hfrTbl, rfl⟩
  · exact ⟨AC ++ [indCI], hXeq, hACind_nd, hACind_fr, hACind_names⟩
  · rw [hXeq] at hfrTbl ⊢
    refine ⟨.projInfo tbl :: (AC ++ [indCI]), rfl, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hACind_nd⟩
      obtain ⟨ci, hci, hnm⟩ := List.mem_map.mp hmem
      have hne := (find?_none_of_append_none_nat hfrTbl).1 ci hci
      have htblName : (ConstantInfo.projInfo tbl).name = projTableName p.cvT.name := by
        show projTableName tbl.structName = projTableName p.cvT.name
        rw [hsn]
      exact hne (hnm.trans htblName)
    · intro ci hci
      rcases List.mem_cons.mp hci with rfl | hrest
      · show env.find? (projTableName tbl.structName) = none
        rw [hsn]
        exact (find?_none_of_append_none_nat hfrTbl).2
      · exact hACind_fr ci hrest
    · intro ci hci
      rcases List.mem_cons.mp hci with rfl | hrest
      · exact Or.inr (Or.inr ⟨tbl, rfl, hsn.trans (congrArg ConstantVal.name hpT)⟩)
      · exact hACind_names ci hrest

/-- `Clean` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem Clean.nativeBlockNoRec (h : Clean env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : Clean env₂ := by
  obtain ⟨hTna, hCna⟩ := nativePartsAt?_nonAux hdp hnames
  obtain ⟨new, rfl, -, -, hmem⟩ := nativeBlockNoRec_decomp hrun
  intro ci hci
  rcases List.mem_append.mp hci with hnew | hold
  · rcases hmem ci hnew with hT | hC | ⟨tbl, rfl, -⟩
    · exact clean_of_nonAux_nat (hT ▸ hTna)
    · obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hC
      exact clean_of_nonAux_nat (hcn ▸ hCna c hc)
    · exact IxVM.Consistency.isModelAux_projInfo tbl
  · exact h ci hold

/-- `UniformStoreInv` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem UniformStoreInv.nativeBlockNoRec (h : UniformStoreInv env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : UniformStoreInv env₂ := by
  obtain ⟨hS, hT, hKU, hKCap, hE, hB, hR⟩ :=
    declNativeBlockNoRecJ_storeFacts hdp hrun h.store h.thmTyped h.recK h.kCap
      h.etaTowers h.tables h.recShape
  exact ⟨hS, hT, hKU, hKCap, hE, hB, hR, h.clean.nativeBlockNoRec hdp hnames hrun⟩

/-- `Nodup` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem nodup_nativeBlockNoRec (hnd : (env.consts.map (·.name)).Nodup)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    (env₂.consts.map (·.name)).Nodup := by
  obtain ⟨new, rfl, hndNew, hfrNew, -⟩ := nativeBlockNoRec_decomp hrun
  exact nodup_append_fresh_nat hndNew hnd hfrNew

/-- `EnvModelUTReg` preservation for `DeclNativeBlockNoRecRunJ`, extending `Reg` with
`⟨p, cvTa, cvTa, ctorsA⟩`. -/
theorem envModelUTReg_nativeBlockNoRec_witness {Reg : NativeFam .anon → Prop}
    (h : EnvModelUTReg V env Reg)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    {isRec : Bool} {env₁ : Env .anon} {cvTa : ConstantVal .anon} {p₁ : InductiveShape .anon}
    {p : NativeParts .anon} {ctorsA : List (ConstantVal .anon × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr .anon)} {trest : Expr .anon} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec)
      env₁ cvTa p₁)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
      p.isProp p.large cvTa p.ctors ctorsA sortss)
    (hK : classifyFixKinds (m := CheckM .anon) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : nativeBlockCaps p = nativeBlockCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds = true)
    (hTbl : checkNativeTable (m := CheckM .anon) p ctorsA sortss
      (consSumCtors p.nP ctorsA env₁) = .ok env₂) :
    EnvModelUTReg V env₂ (fun f => Reg f ∨ f = ⟨p, cvTa, cvTa, ctorsA⟩) := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  obtain ⟨mp₂, hT₂, hcov₂, -, hfamKeep, hfamNew, hE₂⟩ :=
    declNativeBlockNoRecJ_cover_empty_reg mp hT hcov hE hdp hnd₀ hInd henv₁ hp hCtors hK hcaps
      hopT2 hsorts hFOk hTbl
  refine ⟨⟨mp₂, hT₂, hcov₂, fun f hf => ?_⟩, hE₂⟩
  rcases hf with hf | rfl
  · exact hfamKeep f (hReg f hf)
  · exact hfamNew

/-- `InvReg` preservation for `DeclNativeBlockNoRecRunJ` (explicit witnesses). -/
theorem InvReg.nativeBlockNoRec_witness {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    {isRec : Bool} {env₁ : Env .anon} {cvTa : ConstantVal .anon} {p₁ : InductiveShape .anon}
    {p : NativeParts .anon} {ctorsA : List (ConstantVal .anon × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr .anon)} {trest : Expr .anon} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec)
      env₁ cvTa p₁)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
      p.isProp p.large cvTa p.ctors ctorsA sortss)
    (hK : classifyFixKinds (m := CheckM .anon) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : nativeBlockCaps p = nativeBlockCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds = true)
    (hTbl : checkNativeTable (m := CheckM .anon) p ctorsA sortss
      (consSumCtors p.nP ctorsA env₁) = .ok env₂) :
    InvReg V (fun f => Reg f ∨ f = ⟨p, cvTa, cvTa, ctorsA⟩) env₂ :=
  ⟨envModelUTReg_nativeBlockNoRec_witness h.model hdp hnd₀ hInd henv₁ hp hCtors hK hcaps
      hopT2 hsorts hFOk hTbl,
    h.storeInv.nativeBlockNoRec hdp hnames
      ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
        hInd, henv₁, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl⟩⟩

/-- Bundled `InvReg` preservation across all set theories `V : Type u` for
`DeclNativeBlockNoRecRunJ`: chooses the newly registered family `fam` once, independent of `V`. -/
theorem nativeBlockNoRec_reg_exists {Reg : NativeFam .anon → Prop}
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    ∃ fam : NativeFam .anon,
      fam.p.cvT.name = p₀.cvT.name ∧
      fam.cvTa = fam.cvS ∧
      ∀ (W : Type u) [SetTheory W],
        InvReg W Reg env → InvReg W (fun f => Reg f ∨ f = fam) env₂ := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, henv₁, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl⟩ := hrun
  have hpName : p.cvT.name = p₀.cvT.name := by
    rw [hp]; obtain ⟨_, s, -, -, -, rfl, -, -, -⟩ := hInd.shape
    simp [NativeParts.withKinds]
  exact ⟨⟨p, cvTa, cvTa, ctorsA⟩, hpName, rfl, fun W _ h =>
    h.nativeBlockNoRec_witness hdp hnames hnd₀ hInd henv₁ hp hCtors hK hcaps hopT2 hsorts hFOk hTbl⟩

/-- `UniformEtaExtra` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem uniformEtaExtra_of_nativeBlockNoRec (hex : UniformEtaExtra env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : UniformEtaExtra env₂ := by
  have hExtEnv := declNativeBlockNoRecRunJ_envExt hrun
  obtain ⟨hClps₀, -⟩ := nativeRecog_at hdp
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨cvT, s, hTname₀, hTlps₀, hccvT, rfl, ⟨cvS, henv₁S, -⟩, -, -⟩ := hInd.shape
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁S.symm.trans henv₁))).1).1
  cases hcvSTa
  have hTname : cvTa.name = p₀.cvT.name := hccvT.name_eq.trans hTname₀
  have hTfresh : env.find? cvTa.name = none := by rw [hccvT.name_eq]; exact hccvT.fresh
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hpP : p.nP = p₀.nP := by rw [hp]; simp [NativeParts.withKinds]
  have hpI : p.nIdx = p₀.nIdx := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsNames]; exact hnd₀
  obtain ⟨AC, hAC, hACn, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  have hfreshC_env₁ : ∀ c ∈ ctorsA, env₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] c (List.getElem?_eq_getElem hjl) hj
    rw [hrunC.names.1]; exact hrunC.names.2.2.1
  have hXeq : consSumCtors p.nP ctorsA env₁ = ⟨(AC ++ [.indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)]) ++ env.consts⟩ := by
    rw [hAC env₁, henv₁, List.append_assoc]; rfl
  have hCtorInv : ∀ kc cvc nPc nFc, env₂.find? kc = some (.ctorInfo cvc nPc nFc) →
      env.find? kc = some (.ctorInfo cvc nPc nFc) ∨
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat),
          ctorsA[j]? = some cA ∧ cA.1 = cvc ∧ p.nP = nPc ∧ cA.2 = nFc ∧ cA.1.name = kc := by
    intro kc cvc nPc nFc hf
    have hfX : (consSumCtors p.nP ctorsA env₁).find? kc = some (.ctorInfo cvc nPc nFc) := by
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, _, _, rfl⟩
      · exact hf
      · rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch (Option.some.inj hf)
        · exact hf
    rw [hAC env₁] at hfX
    unfold Env.find? at hfX
    rw [List.find?_append] at hfX
    cases ha : AC.find? (·.name == kc) with
    | some x =>
      rw [ha] at hfX
      obtain rfl := Option.some.inj hfX
      obtain ⟨cA, hcA, hEq⟩ := hACm _ (List.mem_of_find?_eq_some ha)
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      have hnm : cA.1.name = kc := by
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some ha
      exact Or.inr ⟨j, cA, hj, rfl, rfl, rfl, hnm⟩
    | none =>
      rw [ha] at hfX
      change env₁.find? kc = some (.ctorInfo cvc nPc nFc) at hfX
      rw [henv₁, Ix.Kernel.Env.find?_cons] at hfX
      split at hfX
      · exact nomatch (Option.some.inj hfX)
      · exact Or.inl hfX
  have hIndInv : ∀ T cvT caps, env₂.find? T = some (.indInfo cvT caps) →
      env.find? T = some (.indInfo cvT caps) ∨
        (T = p₀.cvT.name ∧ cvT = cvTa ∧ caps = nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec) := by
    intro T cvT caps hf
    have hfX : (consSumCtors p.nP ctorsA env₁).find? T = some (.indInfo cvT caps) := by
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, _, _, rfl⟩
      · exact hf
      · rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch (Option.some.inj hf)
        · exact hf
    rw [hAC env₁] at hfX
    unfold Env.find? at hfX
    rw [List.find?_append] at hfX
    cases ha : AC.find? (·.name == T) with
    | some x =>
      rw [ha] at hfX
      obtain rfl := Option.some.inj hfX
      obtain ⟨_, _, hEq⟩ := hACm _ (List.mem_of_find?_eq_some ha)
      exact nomatch hEq
    | none =>
      rw [ha] at hfX
      change env₁.find? T = some (.indInfo cvT caps) at hfX
      rw [henv₁, Ix.Kernel.Env.find?_cons] at hfX
      split at hfX
      · next hnm =>
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfX)
        exact Or.inr ⟨hnm.symm.trans hTname, rfl, rfl⟩
      · exact Or.inl hfX
  refine ⟨?_, ?_, ?_⟩
  · -- ctorLpsNodup
    intro kc cvc nPc nFc hf
    rcases hCtorInv kc cvc nPc nFc hf with hold | ⟨j, cA, hj, rfl, -, -, -⟩
    · exact hex.ctorLpsNodup kc cvc nPc nFc hold
    · have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
      exact sumCtorRunJ_lpsNodup hrunC
  · -- etaClosed
    intro T kc cvT caps hT heta hctor
    rcases hIndInv T cvT caps hT with hold | ⟨rfl, rfl, rfl⟩
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hold heta hctor)
      rw [hExtEnv.find hci]; rfl
    · obtain ⟨c, hc, -, -⟩ := nativeCapsAt_eta heta
      have hc₀ : p₀.ctors = [c] := hc
      have hkcEq : kc = c.1.name := by
        simp only [nativeBlockCapsAt_etaCtor, Ix.Kernel.nativeCapsAt, hc] at hctor
        exact (Option.some.inj hctor).symm
      have hlen1 : ctorsA.length = 1 := by rw [hCtors.1, hpC, hc₀]; rfl
      obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp hlen1
      have hpc : p.ctors = [c] := by rw [hpC]; exact hc₀
      obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 0 c cA (by rw [hpc]; rfl) (by rw [hA]; rfl)
      have hcAName : cA.1.name = kc := hrunC.names.1.trans hkcEq.symm
      have hfC : (consSumCtors p.nP ctorsA env₁).find? kc = some (.ctorInfo cA.1 p.nP cA.2) := by
        rw [← hcAName]
        exact consSumCtors_find?_ctor hndA cA (by rw [hA]; exact List.mem_cons_self)
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, hfrTbl, rfl⟩
      · rw [hfC]; rfl
      · rw [Ix.Kernel.Env.find?_cons]
        split
        · rfl
        · rw [hfC]; rfl
  · -- etaCtorShape
    intro T kc cvT cvc caps nPc nFc hT heta hctor hkc
    rcases hIndInv T cvT caps hT with holdT | ⟨rfl, hcvEq, rfl⟩
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps holdT heta hctor)
      rcases hCtorInv kc cvc nPc nFc hkc with holdC | ⟨j, cA, hj, rfl, -, -, hnm⟩
      · exact hex.etaCtorShape T kc cvT cvc caps nPc nFc holdT heta hctor holdC
      · have hfr1 := hfreshC_env₁ cA (List.mem_of_getElem? hj)
        rw [henv₁, hnm] at hfr1
        have hfr0 := (find?_none_of_append_none_nat (added := [.indInfo cvTa _]) (env := env) hfr1).2
        rw [hci] at hfr0; exact nomatch hfr0
    · obtain ⟨c, hc, hI0, -⟩ := nativeCapsAt_eta heta
      have hc₀ : p₀.ctors = [c] := hc
      have hkcEq : kc = c.1.name := by
        simp only [nativeBlockCapsAt_etaCtor, Ix.Kernel.nativeCapsAt, hc] at hctor
        exact (Option.some.inj hctor).symm
      have hlen1 : ctorsA.length = 1 := by rw [hCtors.1, hpC, hc₀]; rfl
      obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp hlen1
      have hpc : p.ctors = [c] := by rw [hpC]; exact hc₀
      obtain ⟨hnF, _, -, hrunC⟩ := hCtors.2.2 0 c cA (by rw [hpc]; rfl) (by rw [hA]; rfl)
      have hcAName : cA.1.name = kc := hrunC.names.1.trans hkcEq.symm
      rcases hCtorInv kc cvc nPc nFc hkc with holdC | ⟨j, cA', hj', rfl, rfl, rfl, -⟩
      · have hfr1 := hfreshC_env₁ cA (by rw [hA]; exact List.mem_cons_self)
        rw [henv₁, hcAName] at hfr1
        have hfr0 := (find?_none_of_append_none_nat (added := [.indInfo cvTa _]) (env := env) hfr1).2
        rw [holdC] at hfr0; exact nomatch hfr0
      · have hjeq : cA' = cA := by
          have hm : cA' ∈ ctorsA := List.mem_of_getElem? hj'
          rw [hA, List.mem_singleton] at hm
          exact hm
        subst hjeq
        have hpI0 : p.nIdx = 0 := hpI.trans hI0
        have hlpsC : c.1.levelParams = p.cvT.levelParams := by
          rw [hpT]
          exact (hClps₀ c (by rw [hc₀]; exact List.mem_cons_self)).1
        have hrunC0 : SumCtorRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP 0
            p.resSort p.isProp p.large c.1 c.2 cvTa cA'.1 _ := hpI0 ▸ hrunC
        have hshape := sumCtorRunJ_zeroIdx_shape hlpsC hrunC0
        rw [hnF, ← hpT]
        exact hshape

/-- `Decl.AuxRootSynced` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem auxRootSynced_of_nativeBlockNoRec (haux : Decl.AuxRootSynced env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : Decl.AuxRootSynced env₂ := by
  obtain ⟨hTna, hCna⟩ := nativePartsAt?_nonAux hdp hnames
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁S, -⟩, -, -⟩ := hInd.shape
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁S.symm.trans henv₁))).1).1
  cases hcvSTa
  have hTname : cvTa.name = p₀.cvT.name := hccvT.name_eq.trans hTname₀
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  obtain ⟨AC, hAC, -, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  let indCI : ConstantInfo .anon := .indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)
  let coreNew : List (ConstantInfo .anon) := AC ++ [indCI]
  have hXeq : consSumCtors p.nP ctorsA env₁ = ⟨coreNew ++ env.consts⟩ := by
    rw [hAC env₁, henv₁, List.append_assoc]; rfl
  have hcoreBase : ∀ ci ∈ coreNew, Decl.isBaseKey ci.name = true := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := hACm ci h1
      have hm : c.1.name ∈ p₀.ctors.map (·.1.name) := by
        rw [← hctorsNames]; exact List.mem_map_of_mem hc
      obtain ⟨c₀, hc₀, hcn⟩ := List.mem_map.mp hm
      exact Decl.isBaseKey_of_nonAuxKey (show NonAuxKey c.1.name by rw [← hcn]; exact hCna c₀ hc₀)
    · obtain rfl := List.mem_singleton.mp h2
      exact Decl.isBaseKey_of_nonAuxKey (show NonAuxKey cvTa.name by rw [hTname]; exact hTna)
  have hauxX : Decl.AuxRootSynced ⟨coreNew ++ env.consts⟩ :=
    auxRootSynced_of_base_prepend_nat haux hcoreBase
  rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, -, rfl⟩
  · rw [hXeq]; exact hauxX
  · rw [hXeq] at *
    refine hauxX.cons_of_root_stored (Or.inr ?_)
    have hbT : Decl.isBaseKey p₀.cvT.name = true := Decl.isBaseKey_of_nonAuxKey hTna
    have hbaseTbl : (ConstantInfo.projInfo tbl).name.base = cvTa.name := by
      show (projTableName tbl.structName).base = cvTa.name
      rw [hsn, hpT, hTname]
      exact Decl.base_of_isBaseKey hbT
    rw [hbaseTbl]
    have hindMem : indCI ∈ coreNew := List.mem_append_right _ List.mem_cons_self
    exact Decl.env_find?_isSome_of_mem_prefix hindMem

/-- `ThmLevels` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem thmLevels_nativeBlockNoRec (h : ThmLevels env)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : ThmLevels env₂ :=
  ThmLevels.step_noThm h
    (nativeBlockNoRec_newSat (fun _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ _ heq => nomatch heq) hrun)

/-- `StoreArR` preservation for `DeclNativeBlockNoRecRunJ` (mirrors `storeArR_nativeNoRec`
for `nativeBlockCapsAt`). -/
theorem storeArR_nativeBlockNoRec (h : StoreArR env)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : StoreArR env₂ := by
  obtain ⟨hnd₀, isRec, envF, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henvF, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨cvTa₀, s, bs, cvS, hck₀, hck, -, hSt, hp₁, henvF'⟩ := hInd
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henvF'.symm.trans henvF))).1).1
  cases hcvSTa
  have hSn : cvTa.name = p₀.toInductiveShape.cvT.name := by
    rcases hSt with _ | ⟨rfl, -, -⟩
    · rcases hck with rfl | ⟨ty, hck'⟩
      · exact hck₀.name_eq
      · exact hck'.name_eq
    · exact hck₀.name_eq
  have hSa : ArRes env cvTa.type := by
    rcases hSt with _ | ⟨rfl, -, -⟩
    · rcases hck with rfl | ⟨ty, hck'⟩
      · exact arRes_of_cvCheck hck₀
      · exact arRes_of_cvCheck hck'
    · exact arRes_of_cvCheck hck₀
  have hSf : env.find? cvTa.name = none := by rw [hSn]; exact hck₀.fresh
  have hF : StoreArR envF := by
    subst henvF
    exact storeArR_cons h hSf (ConstArR.of_ind (hSa.mono (find?_cons_fresh_ext hSf)))
      (fun ⟨_, _, _, he⟩ => nomatch he)
  have hpC : p.ctors = p₀.ctors := by subst hp hp₁; rfl
  have hlen : ctorsA.length = p.ctors.length := hCtors.1
  have hcf : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), ctorsA[j]? = some cA →
      ∃ c : ConstantVal .anon × Nat, p.ctors[j]? = some c ∧
        ∃ sorts, SumCtorRunJ rulesJ envF envF p.cvT.name p.cvT.levelParams p.nP p.nIdx
          p.resSort p.isProp p.large c.1 c.2 cvTa cA.1 sorts := by
    intro j cA hj
    have hj' : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨-, sorts, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] cA (List.getElem?_eq_getElem hj') hj
    exact ⟨_, List.getElem?_eq_getElem hj', sorts, hrunC⟩
  have hndA : (ctorsA.map (·.1.name)).Nodup := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]; exact hnd₀
  have hfreshC : ∀ c ∈ ctorsA, envF.find? c.1.name = none ∧ c.1.name.isProjFnShape = false := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨_, -, _, hrunC⟩ := hcf j c hj
    obtain ⟨hCn, -, hfC, hshC⟩ := hrunC.names
    rw [hCn]; exact ⟨hfC, hshC⟩
  have hCa : ∀ cA ∈ ctorsA, ArRes envF cA.1.type := by
    intro cA hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨c, -, sorts, hrunC⟩ := hcf j cA hj
    obtain ⟨⟨cvCa₀, hck0, hor⟩, -⟩ := hrunC
    rcases hor with heq | ⟨ty', hck'⟩
    · rw [heq]; exact arRes_of_cvCheck hck0
    · exact arRes_of_cvCheck hck'
  have hC : StoreArR (consSumCtors p.nP ctorsA envF) :=
    storeArR_consSumCtors hF (fun c hc => (hfreshC c hc).1) hndA hCa
  have hextC : EnvExt envF (consSumCtors p.nP ctorsA envF) :=
    EnvExt.consSumCtors_over (EnvExt.refl envF)
      (fun c hc => (hfreshC c hc).1) hndA (fun c hc => (hfreshC c hc).2)
  exact storeArR_nativeTable hC (fun c hc => ((hCa c hc).mono hextC.find).ar) hTbl

/-- `ThmLevels ∧ StoreArR` preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem lvClauses_nativeBlockNoRec (h : ThmLevels env ∧ StoreArR env)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    ThmLevels env₂ ∧ StoreArR env₂ :=
  ⟨thmLevels_nativeBlockNoRec h.1 hrun, storeArR_nativeBlockNoRec h.2 hrun⟩

end NativeBlockNoRec

/-! ## Section 2: Route 2 — 1-member alias-former native inductive (`DeclNativeNoRecRunJ`) -/

section NativeNoRecAlias

variable {V : Type u} [SetTheory V] {env env₂ : Env .anon}
  {block : List (ConstantInfo .anon)} {nP nIdx : Nat} {p₀ : NativeParts .anon}

/-- List-append decomposition of `DeclNativeNoRecRunJ`. -/
theorem nativeNoRec_decomp
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    ∃ new : List (ConstantInfo .anon),
      env₂ = ⟨new ++ env.consts⟩ ∧
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ ci ∈ new, ci.name = p₀.cvT.name ∨ ci.name ∈ p₀.ctors.map (·.1.name) ∨
        ∃ tbl : ProjTable .anon, ci = .projInfo tbl ∧ tbl.structName = p₀.cvT.name) := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, hp, hCtors,
    -, -, -, -, -, hTbl, -⟩ := hrun
  obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁, hSt⟩, -, -⟩ := hInd.shape
  have hSname : cvS.name = p₀.cvT.name := by
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hccvT.name_eq.trans hTname₀
    · exact hcS.name_eq
  have hSfresh : env.find? cvS.name = none := by rw [hSname, ← hTname₀]; exact hccvT.fresh
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsNames]; exact hnd₀
  have hfreshC_env₁ : ∀ c ∈ ctorsA, env₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] c (List.getElem?_eq_getElem hjl) hj
    rw [hrunC.names.1]; exact hrunC.names.2.2.1
  obtain ⟨AC, hAC, hACn, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  have hACnd : (AC.map (·.name)).Nodup := by rw [hACn, List.nodup_reverse]; exact hndA
  have hACfr_env₁ : ∀ ci ∈ AC, env₁.find? ci.name = none := by
    intro ci hci
    obtain ⟨c, hc, rfl⟩ := hACm ci hci
    exact hfreshC_env₁ c hc
  let indCI : ConstantInfo .anon := .indInfo cvS (Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec)
  have hACind_nd : ((AC ++ [indCI]).map (·.name)).Nodup := by
    refine nodup_append_disj_nat hACnd (List.nodup_singleton _) fun ci hci cj hcj heq => ?_
    obtain rfl := List.mem_singleton.mp hcj
    have hfr := hACfr_env₁ ci hci
    rw [henv₁, heq] at hfr
    have hs := Ix.Kernel.Env.find?_cons_self indCI env
    rw [hs] at hfr
    exact nomatch hfr
  have hACind_fr : ∀ ci ∈ AC ++ [indCI], env.find? ci.name = none := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · have hfr := hACfr_env₁ ci h1
      rw [henv₁] at hfr
      exact (find?_none_of_append_none_nat (added := [indCI]) (env := env) hfr).2
    · obtain rfl := List.mem_singleton.mp h2
      exact hSfresh
  have hACind_names : ∀ ci ∈ AC ++ [indCI],
      ci.name = p₀.cvT.name ∨ ci.name ∈ p₀.ctors.map (·.1.name) ∨
        ∃ tbl : ProjTable .anon, ci = .projInfo tbl ∧ tbl.structName = p₀.cvT.name := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := hACm ci h1
      exact Or.inr (Or.inl (by rw [← hctorsNames]; exact List.mem_map_of_mem hc))
    · obtain rfl := List.mem_singleton.mp h2
      exact Or.inl hSname
  have hXeq : consSumCtors p.nP ctorsA env₁ = ⟨(AC ++ [indCI]) ++ env.consts⟩ := by
    rw [hAC env₁, henv₁, List.append_assoc]; rfl
  rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, hfrTbl, rfl⟩
  · exact ⟨AC ++ [indCI], hXeq, hACind_nd, hACind_fr, hACind_names⟩
  · rw [hXeq] at hfrTbl ⊢
    refine ⟨.projInfo tbl :: (AC ++ [indCI]), rfl, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hACind_nd⟩
      obtain ⟨ci, hci, hnm⟩ := List.mem_map.mp hmem
      have hne := (find?_none_of_append_none_nat hfrTbl).1 ci hci
      have htblName : (ConstantInfo.projInfo tbl).name = projTableName p.cvT.name := by
        show projTableName tbl.structName = projTableName p.cvT.name
        rw [hsn]
      exact hne (hnm.trans htblName)
    · intro ci hci
      rcases List.mem_cons.mp hci with rfl | hrest
      · show env.find? (projTableName tbl.structName) = none
        rw [hsn]
        exact (find?_none_of_append_none_nat hfrTbl).2
      · exact hACind_fr ci hrest
    · intro ci hci
      rcases List.mem_cons.mp hci with rfl | hrest
      · exact Or.inr (Or.inr ⟨tbl, rfl, hsn.trans (congrArg ConstantVal.name hpT)⟩)
      · exact hACind_names ci hrest

/-- `Clean` preservation for `DeclNativeNoRecRunJ`. -/
theorem Clean.nativeNoRec (h : Clean env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) : Clean env₂ := by
  obtain ⟨hTna, hCna⟩ := nativePartsAt?_nonAux hdp hnames
  obtain ⟨new, rfl, -, -, hmem⟩ := nativeNoRec_decomp hrun
  intro ci hci
  rcases List.mem_append.mp hci with hnew | hold
  · rcases hmem ci hnew with hT | hC | ⟨tbl, rfl, -⟩
    · exact clean_of_nonAux_nat (hT ▸ hTna)
    · obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hC
      exact clean_of_nonAux_nat (hcn ▸ hCna c hc)
    · exact IxVM.Consistency.isModelAux_projInfo tbl
  · exact h ci hold

/-- `UniformStoreInv` preservation for `DeclNativeNoRecRunJ`. -/
theorem UniformStoreInv.nativeNoRec (h : UniformStoreInv env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) : UniformStoreInv env₂ := by
  have hext := declNativeNoRecRunJ_envExt hrun
  have hS₂ : StoreInv env₂ :=
    storeInv_nativeAtRunJ judgeFrames_rulesJ h.store ⟨nIdx, p₀, hdp, hrun⟩
  have hT₂ : ThmTyped env₂ :=
    thmTyped_step_noThm hext h.thmTyped
      (nativeNoRec_newSat (fun _ _ _ _ heq => nomatch heq)
        (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ _ heq => nomatch heq) hrun)
  obtain ⟨hKU₂, hKCap₂⟩ := declNativeNoRecJ_recKU_kCap hrun h.recK h.kCap
  have hE₂ : EtaTowers env₂ := by
    refine etaTowers_step hext h.etaTowers ?_
    obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, hp, hCtors, -,
      -, -, -, -, hTbl, -⟩ := hrun
    exact nativeFormer_towers hInd hp hCtors
      (consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)) hTbl
  have hB₂ : TableBodies env₂ := by
    refine tableBodies_step hext.find h.tables ?_
    obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, hp, hCtors,
      -, -, -, -, -, hTbl, -⟩ := hrun
    have hF := nativeFront judgeFrames_rulesJ h.store (nativeRecog_at hdp) hnd hInd hp hCtors
    obtain ⟨_, _, _, _, _, _, ⟨_, henv₁, _⟩, _, _⟩ := hInd.shape
    have hXno : NewSat env (consSumCtors p.nP ctorsA env₁) NotProj := by
      subst henv₁
      exact (NewSat.cons (fun _ heq => nomatch heq)).trans
        (consSumCtors_newSat (fun _ _ _ _ heq => nomatch heq))
    exact nativeTable_bodies hCtors (fun j cA hj => (hF.ctor j cA hj).1) hXno hTbl
  have hR₂ : RecShape env₂ :=
    recShape_step_noRec h.store h.recShape hext.find
      (nativeNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
        (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun)
  exact ⟨hS₂, hT₂, hKU₂, hKCap₂, hE₂, hB₂, hR₂, h.clean.nativeNoRec hdp hnames hrun⟩

/-- `Nodup` preservation for `DeclNativeNoRecRunJ`. -/
theorem nodup_nativeNoRec (hnd : (env.consts.map (·.name)).Nodup)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    (env₂.consts.map (·.name)).Nodup := by
  obtain ⟨new, rfl, hndNew, hfrNew, -⟩ := nativeNoRec_decomp hrun
  exact nodup_append_fresh_nat hndNew hnd hfrNew

/-- `EnvModelUTReg` preservation for alias-former `DeclNativeNoRecRunJ` (`¬ cvS.HasInstSort`),
extending `Reg` with `⟨p, cvS, cvTa, ctorsA⟩`. -/
theorem envModelUTReg_nativeNoRecAlias_witness {Reg : NativeFam .anon → Prop}
    (h : EnvModelUTReg V env Reg)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    {isRec : Bool} {cvS cvTa : ConstantVal .anon} {caps : IndCaps .anon} {p₁ : InductiveShape .anon}
    {p : NativeParts .anon} {ctorsA : List (ConstantVal .anon × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr .anon)} {trest : Expr .anon} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => Ix.Kernel.nativeCapsAt p₁ isRec)
      ⟨.indInfo cvS caps :: env.consts⟩ cvTa p₁)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩
      ⟨.indInfo cvS caps :: env.consts⟩
      p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large cvTa p.ctors ctorsA
      sortss)
    (hK : classifyFixKinds (m := CheckM .anon) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : Ix.Kernel.nativeCaps p = Ix.Kernel.nativeCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ true false p.resSort p.nP
      (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds = true)
    (hTbl : checkNativeTable (m := CheckM .anon) p ctorsA sortss
      (consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    (hFR : FormerReadJ ⟨.indInfo cvS caps :: env.consts⟩ p cvTa ctorsA)
    (hns : ¬ cvS.HasInstSort) :
    EnvModelUTReg V env₂ (fun f => Reg f ∨ f = ⟨p, cvS, cvTa, ctorsA⟩) := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  obtain ⟨mp₂, hT₂, hcov₂, -, hfamKeep, hfamNew, hE₂⟩ :=
    declNativeNoRecJ_alias_cover_empty_reg mp hT hcov hE hdp hnd₀ hInd hp hCtors hK hcaps
      hopT2 hsorts hFOk hTbl hFR hns
  refine ⟨⟨mp₂, hT₂, hcov₂, fun f hf => ?_⟩, hE₂⟩
  rcases hf with hf | rfl
  · exact hfamKeep f (hReg f hf)
  · exact hfamNew

/-- Bundled `InvReg` + `NativeFamStored` + `ArRes` preservation across all set theories
`V : Type u` for alias-former `DeclNativeNoRecRunJ` (`¬ HasInstSort`). -/
theorem nativeNoRecAlias_reg_exists {Reg : NativeFam .anon → Prop}
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂)
    (hns : ∀ cv caps, env₂.find? p₀.cvT.name = some (.indInfo cv caps) → ¬ cv.HasInstSort) :
    ∃ fam : NativeFam .anon,
      fam.p.cvT.name = p₀.cvT.name ∧
      NativeFamStored env₂ fam ∧
      ArRes env₂ fam.cvTa.type ∧
      fam.cvS.levelParams = fam.p.cvT.levelParams ∧
      ∀ (W : Type u) [SetTheory W],
        InvReg W Reg env → InvReg W (fun f => Reg f ∨ f = fam) env₂ := by
  obtain ⟨hClps₀, -⟩ := nativeRecog_at hdp
  have hExtEnv := declNativeNoRecRunJ_envExt hrun
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩ := hrun
  obtain ⟨hTn, -, -, hTsh⟩ := hInd.former
  obtain ⟨cvT, s, hTname₀, hTlps₀, hccvT, rfl, ⟨cvS, rfl, hSt⟩, -, -⟩ := hInd.shape
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hpK : p.kinds = kinds := by rw [hp]; simp [NativeParts.withKinds]
  have hcvSName : cvS.name = p₀.cvT.name := by
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hTn
    · exact hcS.name_eq
  have hcvSLps : cvS.levelParams = p.cvT.levelParams := by
    rw [hpT]
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hInd.former.2.1
    · exact hcS.levelParams_eq
  let caps := Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec
  have hf1 : (⟨.indInfo cvS caps :: env.consts⟩ : Env .anon).find? p₀.cvT.name =
      some (.indInfo cvS caps) := by
    rw [Ix.Kernel.Env.find?_cons]; exact ite_eq_left hcvSName
  have hndA : (ctorsA.map (·.1.name)).Nodup := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]; exact hnd₀
  have hfreshC : ∀ c ∈ ctorsA,
      (⟨.indInfo cvS caps :: env.consts⟩ : Env .anon).find? c.1.name = none ∧
      c.1.name.isProjFnShape = false := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] c (List.getElem?_eq_getElem hjl) hj
    obtain ⟨hCn, -, hfC, hshC⟩ := hrunC.names
    rw [hCn]; exact ⟨hfC, hshC⟩
  have hExtC : EnvExt ⟨.indInfo cvS caps :: env.consts⟩
      (consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) :=
    EnvExt.consSumCtors_over (EnvExt.refl _) (fun c hc => (hfreshC c hc).1) hndA
      (fun c hc => (hfreshC c hc).2)
  have hf2 : (consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find? p₀.cvT.name =
      some (.indInfo cvS caps) := hExtC.find hf1
  have hExtTbl : ∀ {k : Key .anon} {x : ConstantInfo .anon},
      (consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find? k = some x →
      env₂.find? k = some x := by
    intro k x hx
    rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, hfrTbl, rfl⟩
    · exact hx
    · refine Ix.Kernel.Env.find?_cons_of_fresh ?_ hx
      change (consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find?
        (projTableName tbl.structName) = none
      rw [hsn]; exact hfrTbl
  have hfS : env₂.find? p₀.cvT.name = some (.indInfo cvS caps) := hExtTbl hf2
  have hnsS : ¬ cvS.HasInstSort := hns cvS caps hfS
  have hStored : NativeFamStored env₂ ⟨p, cvS, cvTa, ctorsA⟩ := by
    refine ⟨?_, ?_, hCtors.1, by rw [hpK, (Ix.Kernel.classifyFixKinds_inv hK).2.2.2]⟩
    · rw [hpT, hcaps]; exact hfS
    · intro j cA hj
      have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨hnF, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
      have hmemC : p.ctors[j] ∈ p₀.ctors := by rw [← hpC]; exact List.getElem_mem hjl
      have hClp := hrunC.names.2.1
      obtain ⟨-, ⟨cbs, es, hstrip, hes⟩, -⟩ := hrunC
      refine ⟨hExtTbl (consSumCtors_find?_ctor hndA cA (List.mem_of_getElem? hj)),
        by rw [hClp, (hClps₀ _ hmemC).1, hpT], cbs, es, by rw [hnF]; exact hstrip, hes⟩
  have hArTa : ArRes env₂ cvTa.type := (arRes_of_cvCheck hccvT).mono hExtEnv.find
  have hFullRun : DeclNativeNoRecRunJ rulesJ env p₀ env₂ :=
    ⟨hnd₀, isRec, ⟨.indInfo cvS caps :: env.consts⟩, cvTa, p₀.toInductiveShape.withSort s, p, ctorsA,
      sortss, kinds, tfvs, trest, isorts, hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩
  refine ⟨⟨p, cvS, cvTa, ctorsA⟩, congrArg ConstantVal.name hpT, hStored, hArTa, hcvSLps,
    fun W _ h => ⟨envModelUTReg_nativeNoRecAlias_witness h.model hdp hnd₀ hInd hp hCtors hK hcaps
        hopT2 hsorts hFOk hTbl hFR hnsS,
      h.storeInv.nativeNoRec hdp hnames hFullRun⟩⟩

/-- `UniformEtaExtra` preservation for `DeclNativeNoRecRunJ`. -/
theorem uniformEtaExtra_of_nativeNoRec (hex : UniformEtaExtra env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) : UniformEtaExtra env₂ := by
  have hExtEnv := declNativeNoRecRunJ_envExt hrun
  obtain ⟨hClps₀, -⟩ := nativeRecog_at hdp
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, hp, hCtors,
    -, -, -, -, -, hTbl, -⟩ := hrun
  obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁, hSt⟩, -, -⟩ := hInd.shape
  have hSname : cvS.name = p₀.cvT.name := by
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hccvT.name_eq.trans hTname₀
    · exact hcS.name_eq
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hpI : p.nIdx = p₀.nIdx := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsNames]; exact hnd₀
  obtain ⟨AC, hAC, -, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  have hfreshC_env₁ : ∀ c ∈ ctorsA, env₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] c (List.getElem?_eq_getElem hjl) hj
    rw [hrunC.names.1]; exact hrunC.names.2.2.1
  have hCtorInv : ∀ kc cvc nPc nFc, env₂.find? kc = some (.ctorInfo cvc nPc nFc) →
      env.find? kc = some (.ctorInfo cvc nPc nFc) ∨
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat),
          ctorsA[j]? = some cA ∧ cA.1 = cvc ∧ p.nP = nPc ∧ cA.2 = nFc ∧ cA.1.name = kc := by
    intro kc cvc nPc nFc hf
    have hfX : (consSumCtors p.nP ctorsA env₁).find? kc = some (.ctorInfo cvc nPc nFc) := by
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, _, _, rfl⟩
      · exact hf
      · rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch (Option.some.inj hf)
        · exact hf
    rw [hAC env₁] at hfX
    unfold Env.find? at hfX
    rw [List.find?_append] at hfX
    cases ha : AC.find? (·.name == kc) with
    | some x =>
      rw [ha] at hfX
      obtain rfl := Option.some.inj hfX
      obtain ⟨cA, hcA, hEq⟩ := hACm _ (List.mem_of_find?_eq_some ha)
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      have hnm : cA.1.name = kc := by
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some ha
      exact Or.inr ⟨j, cA, hj, rfl, rfl, rfl, hnm⟩
    | none =>
      rw [ha] at hfX
      change env₁.find? kc = some (.ctorInfo cvc nPc nFc) at hfX
      rw [henv₁, Ix.Kernel.Env.find?_cons] at hfX
      split at hfX
      · exact nomatch (Option.some.inj hfX)
      · exact Or.inl hfX
  have hIndInv : ∀ T cvT caps, env₂.find? T = some (.indInfo cvT caps) →
      env.find? T = some (.indInfo cvT caps) ∨
        (T = p₀.cvT.name ∧ cvT = cvS ∧
          caps = Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) := by
    intro T cvT caps hf
    have hfX : (consSumCtors p.nP ctorsA env₁).find? T = some (.indInfo cvT caps) := by
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, _, _, rfl⟩
      · exact hf
      · rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch (Option.some.inj hf)
        · exact hf
    rw [hAC env₁] at hfX
    unfold Env.find? at hfX
    rw [List.find?_append] at hfX
    cases ha : AC.find? (·.name == T) with
    | some x =>
      rw [ha] at hfX
      obtain rfl := Option.some.inj hfX
      obtain ⟨_, _, hEq⟩ := hACm _ (List.mem_of_find?_eq_some ha)
      exact nomatch hEq
    | none =>
      rw [ha] at hfX
      change env₁.find? T = some (.indInfo cvT caps) at hfX
      rw [henv₁, Ix.Kernel.Env.find?_cons] at hfX
      split at hfX
      · next hnm =>
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfX)
        exact Or.inr ⟨hnm.symm.trans hSname, rfl, rfl⟩
      · exact Or.inl hfX
  refine ⟨?_, ?_, ?_⟩
  · intro kc cvc nPc nFc hf
    rcases hCtorInv kc cvc nPc nFc hf with hold | ⟨j, cA, hj, rfl, -, -, -⟩
    · exact hex.ctorLpsNodup kc cvc nPc nFc hold
    · have hjl : j < p.ctors.length := by rw [← hCtors.1]; exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 j p.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
      exact sumCtorRunJ_lpsNodup hrunC
  · intro T kc cvT caps hT heta hctor
    rcases hIndInv T cvT caps hT with hold | ⟨rfl, rfl, rfl⟩
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hold heta hctor)
      rw [hExtEnv.find hci]; rfl
    · obtain ⟨c, hc, -, -⟩ := nativeCapsAt_eta heta
      have hc₀ : p₀.ctors = [c] := hc
      have hkcEq : kc = c.1.name := by
        simp only [Ix.Kernel.nativeCapsAt, hc] at hctor
        exact (Option.some.inj hctor).symm
      have hlen1 : ctorsA.length = 1 := by rw [hCtors.1, hpC, hc₀]; rfl
      obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp hlen1
      have hpc : p.ctors = [c] := by rw [hpC]; exact hc₀
      obtain ⟨-, _, -, hrunC⟩ := hCtors.2.2 0 c cA (by rw [hpc]; rfl) (by rw [hA]; rfl)
      have hcAName : cA.1.name = kc := hrunC.names.1.trans hkcEq.symm
      have hfC : (consSumCtors p.nP ctorsA env₁).find? kc = some (.ctorInfo cA.1 p.nP cA.2) := by
        rw [← hcAName]
        exact consSumCtors_find?_ctor hndA cA (by rw [hA]; exact List.mem_cons_self)
      rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, _, _, rfl⟩
      · rw [hfC]; rfl
      · rw [Ix.Kernel.Env.find?_cons]
        split
        · rfl
        · rw [hfC]; rfl
  · intro T kc cvT cvc caps nPc nFc hT heta hctor hkc
    rcases hIndInv T cvT caps hT with holdT | ⟨rfl, hcvEq, rfl⟩
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps holdT heta hctor)
      rcases hCtorInv kc cvc nPc nFc hkc with holdC | ⟨j, cA, hj, rfl, -, -, hnm⟩
      · exact hex.etaCtorShape T kc cvT cvc caps nPc nFc holdT heta hctor holdC
      · have hfr1 := hfreshC_env₁ cA (List.mem_of_getElem? hj)
        rw [henv₁, hnm] at hfr1
        have hfr0 := (find?_none_of_append_none_nat (added := [.indInfo cvS _]) (env := env) hfr1).2
        rw [hci] at hfr0; exact nomatch hfr0
    · obtain ⟨c, hc, hI0, -⟩ := nativeCapsAt_eta heta
      have hc₀ : p₀.ctors = [c] := hc
      have hkcEq : kc = c.1.name := by
        simp only [Ix.Kernel.nativeCapsAt, hc] at hctor
        exact (Option.some.inj hctor).symm
      have hlen1 : ctorsA.length = 1 := by rw [hCtors.1, hpC, hc₀]; rfl
      obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp hlen1
      have hpc : p.ctors = [c] := by rw [hpC]; exact hc₀
      obtain ⟨hnF, _, -, hrunC⟩ := hCtors.2.2 0 c cA (by rw [hpc]; rfl) (by rw [hA]; rfl)
      have hcAName : cA.1.name = kc := hrunC.names.1.trans hkcEq.symm
      rcases hCtorInv kc cvc nPc nFc hkc with holdC | ⟨j, cA', hj', rfl, rfl, rfl, -⟩
      · have hfr1 := hfreshC_env₁ cA (by rw [hA]; exact List.mem_cons_self)
        rw [henv₁, hcAName] at hfr1
        have hfr0 := (find?_none_of_append_none_nat (added := [.indInfo cvS _]) (env := env) hfr1).2
        rw [holdC] at hfr0; exact nomatch hfr0
      · have hjeq : cA' = cA := by
          have hm : cA' ∈ ctorsA := List.mem_of_getElem? hj'
          rw [hA, List.mem_singleton] at hm
          exact hm
        subst hjeq
        have hpI0 : p.nIdx = 0 := hpI.trans hI0
        have hlpsC : c.1.levelParams = p.cvT.levelParams := by
          rw [hpT]
          exact (hClps₀ c (by rw [hc₀]; exact List.mem_cons_self)).1
        have hrunC0 : SumCtorRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP 0
            p.resSort p.isProp p.large c.1 c.2 cvTa cA'.1 _ := hpI0 ▸ hrunC
        have hshape := sumCtorRunJ_zeroIdx_shape hlpsC hrunC0
        rw [hnF, ← hpT]
        exact hshape

/-- `Decl.AuxRootSynced` preservation for `DeclNativeNoRecRunJ`. -/
theorem auxRootSynced_of_nativeNoRec (haux : Decl.AuxRootSynced env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) : Decl.AuxRootSynced env₂ := by
  obtain ⟨hTna, hCna⟩ := nativePartsAt?_nonAux hdp hnames
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, hp, hCtors,
    -, -, -, -, -, hTbl, -⟩ := hrun
  obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁, hSt⟩, -, -⟩ := hInd.shape
  have hSname : cvS.name = p₀.cvT.name := by
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hccvT.name_eq.trans hTname₀
    · exact hcS.name_eq
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [NativeParts.withKinds]
  have hctorsNames : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [sumCtorsRunJ_names_eq_nat hCtors, hpC]
  obtain ⟨AC, hAC, -, hACm⟩ := consSumCtors_added_nat p.nP ctorsA
  let indCI : ConstantInfo .anon := .indInfo cvS (Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec)
  let coreNew : List (ConstantInfo .anon) := AC ++ [indCI]
  have hXeq : consSumCtors p.nP ctorsA env₁ = ⟨coreNew ++ env.consts⟩ := by
    rw [hAC env₁, henv₁, List.append_assoc]; rfl
  have hcoreBase : ∀ ci ∈ coreNew, Decl.isBaseKey ci.name = true := by
    intro ci hci
    rcases List.mem_append.mp hci with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := hACm ci h1
      have hm : c.1.name ∈ p₀.ctors.map (·.1.name) := by
        rw [← hctorsNames]; exact List.mem_map_of_mem hc
      obtain ⟨c₀, hc₀, hcn⟩ := List.mem_map.mp hm
      exact Decl.isBaseKey_of_nonAuxKey (show NonAuxKey c.1.name by rw [← hcn]; exact hCna c₀ hc₀)
    · obtain rfl := List.mem_singleton.mp h2
      exact Decl.isBaseKey_of_nonAuxKey (show NonAuxKey cvS.name by rw [hSname]; exact hTna)
  have hauxX : Decl.AuxRootSynced ⟨coreNew ++ env.consts⟩ :=
    auxRootSynced_of_base_prepend_nat haux hcoreBase
  rcases checkNativeTable_env_cases_nat hTbl with rfl | ⟨tbl, hsn, -, rfl⟩
  · rw [hXeq]; exact hauxX
  · rw [hXeq] at *
    refine hauxX.cons_of_root_stored (Or.inr ?_)
    have hbT : Decl.isBaseKey p₀.cvT.name = true := Decl.isBaseKey_of_nonAuxKey hTna
    have hbaseTbl : (ConstantInfo.projInfo tbl).name.base = cvS.name := by
      show (projTableName tbl.structName).base = cvS.name
      rw [hsn, hpT, hSname]
      exact Decl.base_of_isBaseKey hbT
    rw [hbaseTbl]
    have hindMem : indCI ∈ coreNew := List.mem_append_right _ List.mem_cons_self
    exact Decl.env_find?_isSome_of_mem_prefix hindMem

/-- `ThmLevels` preservation for `DeclNativeNoRecRunJ`. -/
theorem thmLevels_nativeNoRec (h : ThmLevels env)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) : ThmLevels env₂ :=
  ThmLevels.step_noThm h
    (nativeNoRec_newSat (fun _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ _ heq => nomatch heq) hrun)

/-- `ThmLevels ∧ StoreArR` preservation for `DeclNativeNoRecRunJ`. -/
theorem lvClauses_nativeNoRec (h : ThmLevels env ∧ StoreArR env)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    ThmLevels env₂ ∧ StoreArR env₂ :=
  ⟨thmLevels_nativeNoRec h.1 hrun, storeArR_nativeNoRec h.2 hrun⟩

end NativeNoRecAlias

/-! ## Section 3: Route 3 — Standalone late recursor (`DeclNativeRecLateRunJ`) -/

section NativeRecLate

variable {V : Type u} [SetTheory V] {env env₂ : Env .anon}
  {fam : NativeFam .anon} {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}

/-- Exact cons decomposition of `DeclNativeRecLateRunJ`. -/
theorem nativeRecLate_decomp
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    ∃ (cvRa : ConstantVal .anon) (mI' rP' : Nat) (rls' : List (RecRule .anon)),
      env₂ = ⟨.recInfo cvRa mI' rP' rls' :: env.consts⟩ ∧
      cvRa.name = cvR.name ∧
      env.find? cvRa.name = none := by
  obtain ⟨_, _, pR, cvRa, rhss, hpR, -, -, -, -, -, -, -, hRec, rfl⟩ := hrun
  obtain ⟨hnR, -, hfR, -⟩ := hRec.recursor
  have hpRname : pR.cvR.name = cvR.name := by rw [hpR]; rfl
  exact ⟨cvRa, pR.majorIdx, pR.rulePrefix, _, rfl, hnR.trans hpRname, by rw [hnR]; exact hfR⟩

/-- `Clean` preservation for `DeclNativeRecLateRunJ`. -/
theorem Clean.nativeRecLate (h : Clean env) (hname : NonAuxKey cvR.name)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) : Clean env₂ := by
  obtain ⟨cvRa, mI', rP', rls', rfl, hnm, -⟩ := nativeRecLate_decomp hrun
  intro ci hci
  rcases List.mem_cons.mp hci with rfl | hold
  · exact clean_of_nonAux_nat (show NonAuxKey cvRa.name from hnm ▸ hname)
  · exact h ci hold

/-- `UniformStoreInv` preservation for `DeclNativeRecLateRunJ` (zero `RecK`). -/
theorem UniformStoreInv.nativeRecLate (h : UniformStoreInv env) (hname : NonAuxKey cvR.name)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) : UniformStoreInv env₂ := by
  have hext := declNativeRecLateRunJ_envExt hrun
  obtain ⟨hKU₂, hKCap₂⟩ := declRecLateJ_recKU_kCap hrun h.recK h.kCap
  exact ⟨
    storeInv_declNativeRecLateRunJ judgeFrames_rulesJ h.store hrun,
    thmTyped_step_noThm hext h.thmTyped
      (nativeRecLate_newSat (fun _ _ _ _ _ _ heq => nomatch heq) hrun),
    hKU₂, hKCap₂,
    etaTowers_step_noEta hext h.etaTowers
      (nativeRecLate_newSat (fun _ _ _ _ _ _ heq => nomatch heq) hrun),
    tableBodies_step_noProj hext.find h.tables
      (nativeRecLate_newSat (fun _ _ _ _ _ heq => nomatch heq) hrun),
    recShape_step h.store h.recShape hext.find
      (nativeRecLate_recShape_new judgeFrames_rulesJ h.store hrun),
    h.clean.nativeRecLate hname hrun⟩

/-- `Nodup` preservation for `DeclNativeRecLateRunJ`. -/
theorem nodup_nativeRecLate (hnd : (env.consts.map (·.name)).Nodup)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    (env₂.consts.map (·.name)).Nodup := by
  obtain ⟨cvRa, mI', rP', rls', rfl, -, hfr⟩ := nativeRecLate_decomp hrun
  exact nodup_append_fresh_nat (new := [.recInfo cvRa mI' rP' rls'])
    (List.nodup_singleton _) hnd
    (fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfr)

/-- `EnvModelUTReg` preservation for `DeclNativeRecLateRunJ` (keeps `Reg`). -/
theorem envModelUTReg_nativeRecLate {Reg : NativeFam .anon → Prop}
    (h : EnvModelUTReg V env Reg) (hfam : Reg fam)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    EnvModelUTReg V env₂ Reg := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  obtain ⟨mp₂, hT₂, hcov₂, -, hfamKeep, hE₂⟩ :=
    declRecLateJ_cover mp hT hcov hE (hReg fam hfam) hrun
  exact ⟨⟨mp₂, hT₂, hcov₂, fun f hf => hfamKeep f (hReg f hf)⟩, hE₂⟩

/-- `InvReg` preservation for `DeclNativeRecLateRunJ` (keeps `Reg`). -/
theorem InvReg.nativeRecLate {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    (hfam : Reg fam) (hname : NonAuxKey cvR.name)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    InvReg V Reg env₂ :=
  ⟨envModelUTReg_nativeRecLate h.model hfam hrun, h.storeInv.nativeRecLate hname hrun⟩

/-- `UniformEtaExtra` preservation for `DeclNativeRecLateRunJ`. -/
theorem uniformEtaExtra_of_nativeRecLate (hex : UniformEtaExtra env)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    UniformEtaExtra env₂ := by
  obtain ⟨cvRa, mI', rP', rls', rfl, -, hfr⟩ := nativeRecLate_decomp hrun
  exact hex.of_fresh_nonIndCtor (added := [.recInfo cvRa mI' rP' rls'])
    (fun ci hci => by rw [List.mem_singleton.mp hci]; exact hfr)
    (fun ci hci => by
      rw [List.mem_singleton.mp hci]
      exact ⟨(fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩)

/-- `Decl.AuxRootSynced` preservation for `DeclNativeRecLateRunJ`. -/
theorem auxRootSynced_of_nativeRecLate (haux : Decl.AuxRootSynced env)
    (hname : NonAuxKey cvR.name)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    Decl.AuxRootSynced env₂ := by
  obtain ⟨cvRa, mI', rP', rls', rfl, hnm, -⟩ := nativeRecLate_decomp hrun
  have hb : Decl.isBaseKey cvRa.name = true := Decl.isBaseKey_of_nonAuxKey (hnm ▸ hname)
  exact haux.cons_of_root_stored (Or.inl (Decl.base_of_isBaseKey hb))

/-- `ThmLevels` preservation for `DeclNativeRecLateRunJ`. -/
theorem thmLevels_nativeRecLate (h : ThmLevels env)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) : ThmLevels env₂ :=
  ThmLevels.step_noThm h (nativeRecLate_newSat (fun _ _ _ _ _ _ heq => nomatch heq) hrun)

/-- `ThmLevels ∧ StoreArR` preservation for `DeclNativeRecLateRunJ` (supports both telescope
and alias formers via `storeArR_nativeRecLateTa`). -/
theorem lvClauses_nativeRecLate (h : ThmLevels env ∧ StoreArR env)
    (htty : ArRes env fam.cvTa.type)
    (hlps : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    ThmLevels env₂ ∧ StoreArR env₂ :=
  ⟨thmLevels_nativeRecLate h.1 hrun, storeArR_nativeRecLateTa h.2 htty hlps hrun⟩

end NativeRecLate

end IxVM.Refinement.Decl.Uniform

/-! ## Section 4: `NativeCapsRegComplete`, `UniformEnvInvReg`, and `UniformEnvInv` -/

namespace IxVM_A.Ordinary

universe u

open IxVM.Consistency (isModelAux claimedEnv)
open IxVM.Refinement
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

/-- Completeness of a native-family registry `Reg` at `env`: every non-basis stored inductive
whose capability record carries empty block metadata (`caps.all = []`, i.e. installed by the
direct native route `DeclNativeNoRecRunJ`) has a registered `NativeFam` summary in `Reg` with
`NativeFamStored`, `ArRes`, and matching level parameters. -/
def NativeCapsRegComplete (env : Env .anon) (Reg : NativeFam .anon → Prop) : Prop :=
  ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
    reservedBasisNames.contains T = false →
    caps.all = [] →
    ∃ fam, Reg fam ∧ fam.p.cvT.name = T ∧
      NativeFamStored env fam ∧
      ArRes env fam.cvTa.type ∧
      fam.cvS.levelParams = fam.p.cvT.levelParams

theorem NativeCapsRegComplete.empty : NativeCapsRegComplete Env.empty (fun _ => False) :=
  fun _ _ _ hf => nomatch hf

theorem NativeCapsRegComplete.of_no_nativeCaps {env : Env .anon} {Reg : NativeFam .anon → Prop}
    (h : ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
      reservedBasisNames.contains T = false → caps.all ≠ []) :
    NativeCapsRegComplete env Reg :=
  fun T cv caps hf hres hall => absurd hall (h T cv caps hf hres)

theorem NativeCapsRegComplete.step_noNewNativeCaps {env env₂ : Env .anon}
    {Reg : NativeFam .anon → Prop} (h : NativeCapsRegComplete env Reg)
    (hext : EnvExt env env₂)
    (hno : ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
      reservedBasisNames.contains T = false → caps.all ≠ []) :
    NativeCapsRegComplete env₂ Reg := by
  intro T cv caps hf hres hall
  cases hf0 : env.find? T with
  | none => exact absurd hall (hno T cv caps hf hf0 hres)
  | some ci =>
    have hf' := hext.find hf0
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨fam, hR, hnm, hst, har, hlps⟩ := h T cv caps hf0 hres hall
    exact ⟨fam, hR, hnm, hst.ext hext, har.mono hext.find, hlps⟩

private theorem basisDeclsA_ind_reserved_all (kind : BasisKind) :
    (kind.declsA (md := .anon)).all (fun ci => match ci with
      | .indInfo cv _ => reservedBasisNames.contains cv.name
      | _ => true) = true := by
  cases kind <;> decide

private theorem basisDeclsA_ind_reserved (kind : BasisKind) :
    ∀ ci ∈ (kind.declsA (md := .anon)), ∀ cv caps, ci = .indInfo cv caps →
      reservedBasisNames.contains cv.name = true := by
  intro ci hci cv caps rfl
  exact List.all_eq_true.mp (basisDeclsA_ind_reserved_all kind) _ hci

private theorem basisInstallRun_find_keep :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      BasisInstallRun env ds env₂ →
      ∀ {k : Key .anon} {ci : ConstantInfo .anon}, env.find? k = some ci → env₂.find? k = some ci
  | _, _, [], hrun, _, _, hf => by change _ = _ at hrun; subst hrun; exact hf
  | _, _, c :: rest, ⟨hfr, hrest⟩, _, _, hf =>
    basisInstallRun_find_keep hrest (Ix.Kernel.Env.find?_cons_of_fresh (Option.isNone_iff_eq_none.mp hfr) hf)

private theorem basisInstallRun_ind_reserved :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      (∀ ci ∈ ds, ∀ cv caps, ci = .indInfo cv caps → reservedBasisNames.contains cv.name = true) →
      BasisInstallRun env ds env₂ →
      ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
        reservedBasisNames.contains T = true
  | env, env₂, [], _, hrun, T, cv, caps, hf, hnone => by
    change env₂ = env at hrun; subst hrun; rw [hnone] at hf; exact nomatch hf
  | env, env₂, ci :: rest, hres, ⟨hfr, hrest⟩, T, cv, caps, hf, hnone => by
    have hprev := basisInstallRun_ind_reserved
      (fun x hx => hres x (List.mem_cons_of_mem _ hx)) hrest
    cases hmid : (⟨ci :: env.consts⟩ : Env .anon).find? T with
    | none => exact hprev T cv caps hf hmid
    | some ci' =>
      rw [Ix.Kernel.Env.find?_cons] at hmid
      split at hmid
      · next hnm =>
        obtain rfl := Option.some.inj hmid
        have hf2 := basisInstallRun_find_keep hrest (Ix.Kernel.Env.find?_cons_self ci env)
        rw [hnm, hf] at hf2
        obtain rfl := Option.some.inj hf2
        rw [← hnm]
        exact hres _ List.mem_cons_self cv caps rfl
      · rw [hnone] at hmid; exact nomatch hmid

theorem NativeCapsRegComplete.of_declBasisRun {env env₂ : Env .anon} {kind : BasisKind}
    {Reg : NativeFam .anon → Prop} (h : NativeCapsRegComplete env Reg)
    (hrun : DeclBasisRun env kind env₂) : NativeCapsRegComplete env₂ Reg :=
  h.step_noNewNativeCaps (basisRun_envExt hrun) fun T cv caps hf hnone hres => by
    have htr := basisInstallRun_ind_reserved (basisDeclsA_ind_reserved kind) hrun.2 T cv caps hf hnone
    rw [htr] at hres; exact nomatch hres

private theorem consBlockInds_new_all (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (E : Env .anon) (T : Key .anon)
      (cv : ConstantVal .anon) (caps : IndCaps .anon),
      (consBlockInds p₁ isRec cvTas i E).find? T = some (.indInfo cv caps) →
      E.find? T = none → caps.all = p₁.memberNames
  | [], _, E, T, cv, caps, hf, hnone => by
    simp only [consBlockInds] at hf; rw [hnone] at hf; exact nomatch hf
  | cv0 :: rest, i, E, T, cv, caps, hf, hnone => by
    simp only [consBlockInds] at hf
    cases hmid : (⟨.indInfo cv0 (blockCapsAt p₁ i isRec) :: E.consts⟩ : Env .anon).find? T with
    | none => exact consBlockInds_new_all p₁ isRec rest (i + 1) _ T cv caps hf hmid
    | some ci' =>
      rw [Ix.Kernel.Env.find?_cons] at hmid
      split at hmid
      · next hnm =>
        obtain rfl := Option.some.inj hmid
        obtain ⟨AI, hAI, _⟩ := consBlockInds_added p₁ isRec rest (i + 1)
        rw [hAI] at hf
        unfold Env.find? at hf
        rw [List.find?_append] at hf
        cases ha : AI.find? (·.name == T) with
        | some x =>
          rw [ha] at hf
          obtain rfl := Option.some.inj hf
          exact consBlockInds_new_all p₁ isRec rest (i + 1) E T cv caps
            (by rw [hAI]; unfold Env.find?; rw [List.find?_append, ha]; rfl) hnone
        | none =>
          rw [ha] at hf
          change (⟨.indInfo cv0 (blockCapsAt p₁ i isRec) :: E.consts⟩ : Env .anon).find? T =
            some (.indInfo cv caps) at hf
          rw [Ix.Kernel.Env.find?_cons, ite_eq_left hnm] at hf
          obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
          unfold blockCapsAt
          split <;> rfl
      · rw [hnone] at hmid; exact nomatch hmid

theorem NativeCapsRegComplete.of_blockRouteJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat} {Reg : NativeFam .anon → Prop}
    (h : NativeCapsRegComplete env Reg)
    (hroute : BlockRouteJ rulesJ env block nP env₂) : NativeCapsRegComplete env₂ Reg := by
  have hext : EnvExt env env₂ := blockRouteJ_envExt hroute
  refine h.step_noNewNativeCaps hext fun T cv caps hf hnone _ => ?_
  obtain ⟨p₀, hp, -, -, _, -, -, -, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, -, -, -, -,
    -, -, -, -, -, -, out', hInd, hpc, -, -, -, -, -, -, -, -, -, -, hTbl, -⟩ := hroute
  subst hpc
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, -, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨ms0, rest, -, -, -, hmemEq, -⟩ := hInd
  have hp₁Ne : p₁.memberNames ≠ [] := by
    rw [hp₁]
    simp [BlockShape.withSorts, BlockShape.memberNames, hmemEq]
  obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added (p₀.complete p₁).nP ctorsAs
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
    (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  have hnewInd : ∀ {X Y : Env .anon} {l},
      checkBlockTables (m := CheckM .anon) (p₀.complete p₁).toBlockShape l X = .ok Y →
      Y.find? T = some (.indInfo cv caps) → X.find? T = some (.indInfo cv caps) := by
    intro X Y l ht hfy
    induction l generalizing X with
    | nil =>
      simp only [checkBlockTables, pure, Except.pure, Except.ok.injEq] at ht
      exact ht ▸ hfy
    | cons e es ih =>
      unfold checkBlockTables at ht
      obtain ⟨X', hX', hrest⟩ := exceptBind_ok ht
      have hX'f := ih hrest
      split at hX'
      · split at hX'
        · obtain ⟨bodies, -, -, -, -, rfl⟩ := checkStructProjTable_inv hX'
          rw [Ix.Kernel.Env.find?_cons] at hX'f
          split at hX'f
          · exact nomatch (Option.some.inj hX'f)
          · exact hX'f
        · exact Except.ok.inj hX' ▸ hX'f
      · exact Except.ok.inj hX' ▸ hX'f
  have hfR := hnewInd hTbl hf
  rw [hAR] at hfR
  unfold Env.find? at hfR
  rw [List.find?_append] at hfR
  cases h1 : AR.find? (·.name == T) with
  | some x =>
    rw [h1] at hfR; obtain rfl := Option.some.inj hfR
    obtain ⟨_, _, _, _, _, hEq⟩ := hARm _ (List.mem_of_find?_eq_some h1)
    exact nomatch hEq
  | none =>
    rw [h1] at hfR
    change (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find? T =
      some (.indInfo cv caps) at hfR
    rw [hAC] at hfR
    unfold Env.find? at hfR
    rw [List.find?_append] at hfR
    cases h2 : AC.find? (·.name == T) with
    | some x =>
      rw [h2] at hfR; obtain rfl := Option.some.inj hfR
      obtain ⟨_, _, _, _, hEq⟩ := hACm _ (List.mem_of_find?_eq_some h2)
      exact nomatch hEq
    | none =>
      rw [h2] at hfR
      change (consBlockInds p₁ isRec cvTas 0 env).find? T = some (.indInfo cv caps) at hfR
      rw [consBlockInds_new_all p₁ isRec cvTas 0 env T cv caps hfR hnone]
      exact hp₁Ne

theorem NativeCapsRegComplete.of_declRunJ {env env₂ : Env .anon} {d : Declaration .anon}
    {Reg : NativeFam .anon → Prop} (h : NativeCapsRegComplete env Reg)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    NativeCapsRegComplete env₂ Reg := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    have hsh : cv.name.isProjFnShape = false := hcv.2.2.1
    refine h.step_noNewNativeCaps (EnvExt.cons hfr (fun _ => ne_projTableName_of_shape hsh _))
      fun T cv' caps hf hnone _ => ?_
    rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · exact nomatch (Option.some.inj hf)
    · rw [hnone] at hf; exact nomatch hf
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    have hsh : cv.name.isProjFnShape = false := hcv.2.2.1
    refine h.step_noNewNativeCaps (EnvExt.cons hfr (fun _ => ne_projTableName_of_shape hsh _))
      fun T cv' caps hf hnone _ => ?_
    rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · exact nomatch (Option.some.inj hf)
    · rw [hnone] at hf; exact nomatch hf
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    have hfr := Option.isNone_iff_eq_none.mp hcv.1
    have hsh : cv.name.isProjFnShape = false := hcv.2.2.1
    refine h.step_noNewNativeCaps (EnvExt.cons hfr (fun _ => ne_projTableName_of_shape hsh _))
      fun T cv' caps hf hnone _ => ?_
    rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · exact nomatch (Option.some.inj hf)
    · rw [hnone] at hf; exact nomatch hf
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · have hfr := Option.isNone_iff_eq_none.mp hcv.1
      have hsh : cv.name.isProjFnShape = false := hcv.2.2.1
      refine h.step_noNewNativeCaps (EnvExt.cons hfr (fun _ => ne_projTableName_of_shape hsh _))
        fun T cv' caps hf hnone _ => ?_
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · exact nomatch (Option.some.inj hf)
      · rw [hnone] at hf; exact nomatch hf
    · exact h
  | basisDecl kind => exact h.of_declBasisRun hrun
  | quotDecl k _ =>
    cases k with
    | type => exact h.of_declBasisRun hrun
    | ctor | lift | ind | sound => subst hrun; exact h
  | indDecl blk nP =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit blk with
    | some kind => rw [hpin] at hrun; exact h.of_declBasisRun hrun
    | none => rw [hpin] at hrun; exact h.of_blockRouteJ hrun

theorem NativeCapsRegComplete.of_declsRunJ {env env₂ : Env .anon} {ds : List (Declaration .anon)}
    {Reg : NativeFam .anon → Prop} (h : NativeCapsRegComplete env Reg)
    (hrun : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env₂) :
    NativeCapsRegComplete env₂ Reg := by
  induction hrun with
  | nil => exact h
  | cons hd _ ih => exact ih (h.of_declRunJ hd)

theorem NativeCapsRegComplete.of_declRecTwinRunJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {Reg : NativeFam .anon → Prop}
    (h : NativeCapsRegComplete env Reg)
    (hstep : DeclRecTwinRunJ rulesJ env block env₂) : NativeCapsRegComplete env₂ Reg :=
  h.step_noNewNativeCaps (declRecTwinRunJ_envExt hstep) fun T cv caps hf hnone _ => by
    have hno : NewSat env env₂ (fun x => ∀ cv caps, x ≠ .indInfo cv caps) :=
      twin_newSat (fun _ _ _ _ _ heq => nomatch heq)
        (fun _ _ _ _ _ _ heq => nomatch heq) hstep
    rcases hno T _ hf with hold | hne
    · rw [hnone] at hold; exact nomatch hold
    · exact absurd rfl (hne cv caps)

theorem NativeCapsRegComplete.of_nativeRecLate {env env₂ : Env .anon}
    {fam : NativeFam .anon} {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}
    {Reg : NativeFam .anon → Prop} (h : NativeCapsRegComplete env Reg)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    NativeCapsRegComplete env₂ Reg :=
  h.step_noNewNativeCaps (declNativeRecLateRunJ_envExt hrun) fun T cv caps hf hnone _ => by
    have hno : NewSat env env₂ (fun x => ∀ cv caps, x ≠ .indInfo cv caps) :=
      nativeRecLate_newSat (fun _ _ _ _ _ _ heq => nomatch heq) hrun
    rcases hno T _ hf with hold | hne
    · rw [hnone] at hold; exact nomatch hold
    · exact absurd rfl (hne cv caps)

theorem NativeCapsRegComplete.of_nativeBlockNoRec {env env₂ : Env .anon}
    {p₀ : NativeParts .anon} {Reg : NativeFam .anon → Prop} {fam : NativeFam .anon}
    (h : NativeCapsRegComplete env Reg)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    NativeCapsRegComplete env₂ (fun f => Reg f ∨ f = fam) := by
  have hext := declNativeBlockNoRecRunJ_envExt hrun
  intro T cv caps hf hres hall
  cases hf0 : env.find? T with
  | some ci =>
    have hf' := hext.find hf0
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨f, hR, hnm, hst, har, hlps⟩ := h T cv caps hf0 hres hall
    exact ⟨f, Or.inl hR, hnm, hst.ext hext, har.mono hext.find, hlps⟩
  | none =>
    obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, -, -, -, -, -,
      -, -, hTbl⟩ := hrun
    subst henv₁
    have hsat : NewSat env env₂ (fun x => ∀ cv caps, x = .indInfo cv caps → caps.all ≠ []) := by
      refine (NewSat.cons fun _ _ heq => ?_).trans
        ((consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)).trans
          (nativeTable_newSat (fun _ _ _ heq => nomatch heq) hTbl))
      obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj heq
      simp [nativeBlockCapsAt]
    rcases hsat T _ hf with hold | hne
    · rw [hf0] at hold; exact nomatch hold
    · exact absurd hall (hne cv caps rfl)

theorem NativeCapsRegComplete.of_nativeNoRec {env env₂ : Env .anon}
    {p₀ : NativeParts .anon} {Reg : NativeFam .anon → Prop} {fam : NativeFam .anon}
    (h : NativeCapsRegComplete env Reg)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂)
    (hname : fam.p.cvT.name = p₀.cvT.name)
    (hstored : NativeFamStored env₂ fam)
    (har : ArRes env₂ fam.cvTa.type)
    (hlps : fam.cvS.levelParams = fam.p.cvT.levelParams) :
    NativeCapsRegComplete env₂ (fun f => Reg f ∨ f = fam) := by
  have hext := declNativeNoRecRunJ_envExt hrun
  intro T cv caps hf hres hall
  cases hf0 : env.find? T with
  | some ci =>
    have hf' := hext.find hf0
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨f, hR, hnm, hst, har0, hlps0⟩ := h T cv caps hf0 hres hall
    exact ⟨f, Or.inl hR, hnm, hst.ext hext, har0.mono hext.find, hlps0⟩
  | none =>
    obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, -, -, -, -, -, -,
      -, hTbl, -⟩ := hrun
    obtain ⟨cvT, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁, hSt⟩, -, -⟩ := hInd.shape
    subst henv₁
    have hSnm : cvS.name = p₀.cvT.name := by
      rcases hSt with rfl | ⟨hcS, -⟩
      · exact hccvT.name_eq.trans hTname₀
      · exact hcS.name_eq
    have hsat : NewSat env env₂ (fun x => ∀ cv' caps', x = .indInfo cv' caps' → cv' = cvS) :=
      (NewSat.cons (fun _ _ heq => (ConstantInfo.indInfo.inj heq).1.symm)).trans
        ((consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)).trans
          (nativeTable_newSat (fun _ _ _ heq => nomatch heq) hTbl))
    rcases hsat T _ hf with hold | hcvEq
    · rw [hf0] at hold; exact nomatch hold
    · have hcv : cv = cvS := hcvEq cv caps rfl
      have hTnm : cv.name = T := Env.find?_name hf
      have hTeq : T = p₀.cvT.name := by rw [← hTnm, hcv, hSnm]
      exact ⟨fam, Or.inr rfl, hname.trans hTeq.symm, hstored, har, hlps⟩

/-- Registry-explicit model-free invariant on a kernel environment `env` for role table `t` and
native-family registry `Reg`: carries `Decl.Uniform.InvReg V Reg env` in every set theory `V`,
`UniformStoreInv`, `Clean`, distinct constant names, table well-formedness, `UniformEtaExtra`,
`AuxRootSynced`, and `ThmLevels ∧ StoreArR`. -/
structure UniformEnvInvReg (t : Ix.Kernel.RoleTable)
    (Reg : Ix.Kernel.Semantics.NativeFam .anon → Prop)
    (env : Ix.Kernel.Env .anon) : Prop where
  uniformReg : ∀ (V : Type u) [Ix.Kernel.SetTheory V], Decl.Uniform.InvReg V Reg env
  storeInv : Decl.Uniform.UniformStoreInv env
  clean : Decl.Uniform.Clean env
  nodup : (env.consts.map (·.name)).Nodup
  tableWf : t.wf = true
  etaExtra : UniformEtaExtra env
  auxSynced : Decl.AuxRootSynced env
  lvClauses : Ix.Kernel.ThmLevels env ∧ Ix.Kernel.Model.StoreArR env

/-- Model-free invariant on a kernel environment `env` for role table `t`: carries an existential
native-family registry `Reg` with `Decl.Uniform.InvReg V Reg env` in every set theory `V` and
`NativeCapsRegComplete env Reg`, together with `UniformStoreInv`, `Clean` (zero `.model`
companions), distinct constant names, table well-formedness, `UniformEtaExtra`, `AuxRootSynced`,
and `ThmLevels ∧ StoreArR`. -/
structure UniformEnvInv (t : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon) : Prop where
  reg : ∃ Reg : Ix.Kernel.Semantics.NativeFam .anon → Prop,
    (∀ (V : Type u) [Ix.Kernel.SetTheory V], Decl.Uniform.InvReg V Reg env) ∧
    NativeCapsRegComplete env Reg
  storeInv : Decl.Uniform.UniformStoreInv env
  clean : Decl.Uniform.Clean env
  nodup : (env.consts.map (·.name)).Nodup
  tableWf : t.wf = true
  etaExtra : UniformEtaExtra env
  auxSynced : Decl.AuxRootSynced env
  lvClauses : Ix.Kernel.ThmLevels env ∧ Ix.Kernel.Model.StoreArR env

theorem UniformEnvInv.uniform {t : Ix.Kernel.RoleTable} {env : Ix.Kernel.Env .anon}
    (h : UniformEnvInv.{u} t env) (V : Type u) [Ix.Kernel.SetTheory V] :
    Decl.Uniform.Inv V env :=
  let ⟨_, hR, _⟩ := h.reg
  (hR V).toInv

theorem UniformEnvInv.ofReg {t : Ix.Kernel.RoleTable}
    {Reg : Ix.Kernel.Semantics.NativeFam .anon → Prop} {env : Ix.Kernel.Env .anon}
    (h : UniformEnvInvReg.{u} t Reg env) (hcomp : NativeCapsRegComplete env Reg) :
    UniformEnvInv.{u} t env where
  reg := ⟨Reg, h.uniformReg, hcomp⟩
  storeInv := h.storeInv
  clean := h.clean
  nodup := h.nodup
  tableWf := h.tableWf
  etaExtra := h.etaExtra
  auxSynced := h.auxSynced
  lvClauses := h.lvClauses

theorem UniformEnvInv.empty {t : Ix.Kernel.RoleTable} (htwf : t.wf = true) :
    UniformEnvInv.{u} t Ix.Kernel.Env.empty where
  reg := ⟨fun _ => False, fun _ _ => Decl.Uniform.InvReg.empty, NativeCapsRegComplete.empty⟩
  storeInv := Decl.Uniform.UniformStoreInv.empty
  clean := fun _ h => nomatch h
  nodup := List.nodup_nil
  tableWf := htwf
  etaExtra := UniformEtaExtra.empty
  auxSynced := Decl.AuxRootSynced.empty
  lvClauses := ⟨(fun _ _ _ h => nomatch h), Ix.Kernel.Model.StoreArR.empty⟩

theorem UniformEnvInv.claimed {t : Ix.Kernel.RoleTable} {env : Ix.Kernel.Env .anon}
    (h : UniformEnvInv.{u} t env) : claimedEnv env = env :=
  h.clean.claimed

theorem UniformEnvInv.noModel {t : Ix.Kernel.RoleTable} {env : Ix.Kernel.Env .anon}
    (h : UniformEnvInv.{u} t env) (k : Key .anon) : ¬ HasModel env k :=
  h.clean.noModel k

theorem UniformEnvInv.model {t : Ix.Kernel.RoleTable} {env : Ix.Kernel.Env .anon}
    (h : UniformEnvInv.{u} t env) :
    ∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env)) := by
  intro W _
  have hinv := h.uniform W
  rw [hinv.clean.claimed]
  exact IxVM.Consistency.model_of_envModelOk hinv.strong.1

/-- Lifts Route 1 (`DeclNativeBlockNoRecRunJ rulesJ`) through `UniformEnvInv`. -/
theorem uniformEnvInv_of_nativeBlockNoRec {t : RoleTable} {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {nP nIdx : Nat} {p₀ : NativeParts .anon}
    (hinv : UniformEnvInv.{u} t env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    UniformEnvInv.{u} t env₂ := by
  obtain ⟨Reg, hReg, hComp⟩ := hinv.reg
  obtain ⟨fam, -, -, hFam⟩ := nativeBlockNoRec_reg_exists (Reg := Reg) hdp hnames hrun
  exact {
    reg := ⟨fun f => Reg f ∨ f = fam, fun W _ => hFam W (hReg W),
      hComp.of_nativeBlockNoRec hrun⟩
    storeInv := hinv.storeInv.nativeBlockNoRec hdp hnames hrun
    clean := hinv.clean.nativeBlockNoRec hdp hnames hrun
    nodup := nodup_nativeBlockNoRec hinv.nodup hrun
    tableWf := hinv.tableWf
    etaExtra := uniformEtaExtra_of_nativeBlockNoRec hinv.etaExtra hdp hrun
    auxSynced := auxRootSynced_of_nativeBlockNoRec hinv.auxSynced hdp hnames hrun
    lvClauses := lvClauses_nativeBlockNoRec hinv.lvClauses hrun }

/-- Lifts Route 2 (alias-former `DeclNativeNoRecRunJ rulesJ` with `¬ HasInstSort`) through
`UniformEnvInv`. -/
theorem uniformEnvInv_of_nativeNoRecAlias {t : RoleTable} {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {nP nIdx : Nat} {p₀ : NativeParts .anon}
    (hinv : UniformEnvInv.{u} t env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ env₂)
    (hns : ∀ cv caps, env₂.find? p₀.cvT.name = some (.indInfo cv caps) → ¬ cv.HasInstSort) :
    UniformEnvInv.{u} t env₂ := by
  obtain ⟨Reg, hReg, hComp⟩ := hinv.reg
  obtain ⟨fam, hnm, hst, har, hlps, hFam⟩ :=
    nativeNoRecAlias_reg_exists (Reg := Reg) hdp hnames hrun hns
  exact {
    reg := ⟨fun f => Reg f ∨ f = fam, fun W _ => hFam W (hReg W),
      hComp.of_nativeNoRec hrun hnm hst har hlps⟩
    storeInv := hinv.storeInv.nativeNoRec hdp hnames hrun
    clean := hinv.clean.nativeNoRec hdp hnames hrun
    nodup := nodup_nativeNoRec hinv.nodup hrun
    tableWf := hinv.tableWf
    etaExtra := uniformEtaExtra_of_nativeNoRec hinv.etaExtra hdp hrun
    auxSynced := auxRootSynced_of_nativeNoRec hinv.auxSynced hdp hnames hrun
    lvClauses := lvClauses_nativeNoRec hinv.lvClauses hrun }

/-- Lifts Route 3 (`DeclNativeRecLateRunJ rulesJ` with `Reg fam`) through `UniformEnvInvReg`. -/
theorem uniformEnvInvReg_of_nativeRecLate {t : RoleTable}
    {Reg : NativeFam .anon → Prop} {env env₂ : Env .anon}
    {fam : NativeFam .anon} {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}
    (hinv : UniformEnvInvReg.{u} t Reg env)
    (hfam : Reg fam)
    (htty : ArRes env fam.cvTa.type)
    (hlps : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hname : Decl.NonAuxKey cvR.name)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    UniformEnvInvReg.{u} t Reg env₂ where
  uniformReg := fun W _ => (hinv.uniformReg W).nativeRecLate hfam hname hrun
  storeInv := hinv.storeInv.nativeRecLate hname hrun
  clean := hinv.clean.nativeRecLate hname hrun
  nodup := nodup_nativeRecLate hinv.nodup hrun
  tableWf := hinv.tableWf
  etaExtra := uniformEtaExtra_of_nativeRecLate hinv.etaExtra hrun
  auxSynced := auxRootSynced_of_nativeRecLate hinv.auxSynced hname hrun
  lvClauses := lvClauses_nativeRecLate hinv.lvClauses htty hlps hrun

end IxVM_A.Ordinary

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.nativeBlockNoRec_reg_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.uniformEtaExtra_of_nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.auxRootSynced_of_nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.lvClauses_nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.nativeNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.nativeNoRecAlias_reg_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.uniformEtaExtra_of_nativeNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.auxRootSynced_of_nativeNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.lvClauses_nativeNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.UniformStoreInv.nativeRecLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.InvReg.nativeRecLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.uniformEtaExtra_of_nativeRecLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.auxRootSynced_of_nativeRecLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.lvClauses_nativeRecLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_nativeBlockNoRec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_nativeNoRecAlias [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInvReg_of_nativeRecLate [propext, Classical.choice, Quot.sound]
