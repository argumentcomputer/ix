import IxVM_A_Refinement.Ordinary.ScopedLiftInstances
import IxVM_A_Refinement.Ordinary.PosAugWhnf
import IxVM_A_Refinement.Ordinary.RecsGeneratorEq
import IxVM_A_Refinement.Ordinary.RecsBuilderEq
import IxVM_A_Refinement.Ordinary.Stage34Glue
import IxVM_A_Refinement.Ordinary.Stage3PosGlue
import IxVM_A_Refinement.Ordinary.OrdinaryGlueSmall
import IxVM_A_Refinement.Ordinary.OrdinaryGroupSteps

/-! # End-to-End Ordinary-Record Discharge (`OrdinaryEndToEnd`)

Mechanically wires all compiled `w9-ordinary-a` discharge modules together into:

1. **`ModeledBlockObs` / `extract_modeled_block_obs`**: direct collision-free extraction of
   `KernelModeled::family_locator`, `KernelModeled::check_originals`, `KernelModeled::peers_agree`,
   `KernelModeled::check_auxiliary_classes` (`AuxClassesTrace`), and
   `KernelModeled::check_generated_recs` from `KernelModeled::check_modeled_block`.
2. **`ordinaryFamilyStep_endToEnd`**: discharges all six stages (0–5) directly into
   `OrdinaryBlockStep.declBlockRunJ_of_stages` and `OrdinaryBlockStep.uniformInv_of_stages`,
   using:
   - `OrdinaryGlueSmall.etaStable_of_uniformInv_extra` + `mkCtorsOracle` / `mkPosOracle` /
     `mkRecsOracle` (oracle soundness, `hinfSort_env₁`, `hctorsAnnPinned`, disjointness),
   - `ScopedLiftInstances` (`formerWf_of_formerOk`, `newLoads_consBlockInds`,
     `etaStable_consBlockInds`, `ctorsFresh_of_blockCtorsRunJ`, `ctorsWf_of_blockCtorsRunJ`,
     `newLoads_consBlockCtors`, `etaStable_consBlockCtors_of_etaCtorStored`,
     `newRecEnvFacts_consBlockRecsT`, `newRecLoads_consBlockRecsT`),
   - `Stage3PosGlue` + `PosAugWhnf` (`blockPeerMeta_of_blockIndsRunJ`,
     `memberInertEnv_of_blockIndsRunJ`, `stage3_whnf_transport_of_hooks`,
     `fieldOrder_guard_false_of_fieldsPosOk`, `nestResHead_of_fieldsPosOk`,
     `classMajorOk_motiveKeys`, `outsideSeed_ok_of_auxCtors`),
   - `Stage34Glue` + `RecsGeneratorEq` + `RecsBuilderEq` (`classesNfs_of_nestState`,
     `checkStoredRecs_of_member_ruleK_false` — fixing the over-quantified `caps.ruleK = false`
     audit item — `letFree_classGenRecTy`, `letFree_classGenRule`,
     `zeroDepths_take_prefix_of_strip_eq`, `zeroDepthsBindersFuel_drop_closeLams_mkAppN`,
     `build_rec_type_struct_eq_classGen`, `classGenRule_resetMeta_of_build_rule_rhs`).
3. **`uniformFamilyStep_of_endToEnd` & `uniformFamilyStepBridge_of_residual`**: instantiates
   `UniformFamilyStep` (via `ordinaryFamilyStep_endToEnd`) and `UniformFamilyStepBridge` (from
   `OrdinaryTypingDischarge`) using `OrdinaryGlueSmall.blockRouteJ_family_decomp` +
   `OrdinaryGlueSmall.vacuous_family_new`.
4. **`ordinary_circuitComposed_endToEnd`**: specializes
   `OrdinaryGroupSteps.ordinary_circuitComposed_of_steps` + `OrdinaryTypingDischarge` so only
   the external `ix-kernel` plain/role/graph/twin obligations and the explicit residual hooks remain.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

/-! ## Section 1: Direct `KernelModeled::check_modeled_block` trace extraction -/

/-- Direct stage-observation bundle extracted from `KernelModeled::check_modeled_block`,
providing `family_locator`, `check_originals`, `peers_agree`, `AuxClassesTrace` (for Stage 3),
and `check_generated_recs` (for Stage 4) with call-list containment and heap extensions. -/
structure ModeledBlockObs (rc block : SV) (h h' : Heap F) (cs : List (Call F)) : Type where
  locator : SV
  clean : SV
  originals : SV
  np : SV
  bnl : SV
  off : SV
  lvl0 : SV
  flat : SV
  own : SV
  recs : SV
  n : SV
  params : SV
  blockLevel : SV
  classes : SV
  rOrig : SV
  rPeers : SV
  rAux : SV
  rGen : SV
  hLoc : Heap F
  hPeersStart : Heap F
  hPeersEnd : Heap F
  hOrigStart : Heap F
  hOrigEnd : Heap F
  hAuxStart : Heap F
  hAuxEnd : Heap F
  hGenStart : Heap F
  hGenEnd : Heap F
  csLoc : List (Call F)
  csPeers : List (Call F)
  csOrig : List (Call F)
  csAux : List (Call F)
  csGen : List (Call F)
  obsLocator : ObsFn W "KernelModeled::family_locator" [block] h locator hLoc csLoc
  obsPeers : ObsFn W "KernelModeled::peers_agree" [clean, originals, bnl, lvl0]
    hPeersStart rPeers hPeersEnd csPeers
  obsOriginals : ObsFn W "KernelModeled::check_originals"
    [clean, block, originals, np, bnl, .field 0] hOrigStart rOrig hOrigEnd csOrig
  obsAuxClasses : ObsFn W "KernelModeled::check_auxiliary_classes"
    [clean, block, params, blockLevel, classes] hAuxStart rAux hAuxEnd csAux
  auxClassesTrace : AuxClassesTrace clean block params blockLevel classes hAuxStart hAuxEnd
  obsGenRecs : ObsFn W "KernelModeled::check_generated_recs"
    [clean, block, locator, originals, flat, own, recs, recs, n, np, bnl, off, .field 0, .field 0]
    hGenStart rGen hGenEnd csGen
  subLoc : ∀ cl ∈ csLoc, cl ∈ cs
  subPeers : ∀ cl ∈ csPeers, cl ∈ cs
  subOrig : ∀ cl ∈ csOrig, cl ∈ cs
  subAux : ∀ cl ∈ csAux, cl ∈ cs
  subGen : ∀ cl ∈ csGen, cl ∈ cs
  extLoc : Heap.Extends h hLoc
  extToPeers : Heap.Extends h hPeersStart
  extToOrig : Heap.Extends h hOrigStart
  extToAux : Heap.Extends h hAuxStart
  extToGen : Heap.Extends h hGenStart
  extEnd : Heap.Extends hGenEnd h'

private theorem heap_extends_append_e2e {h h' : Heap F} {v : SourceValue F}
    (heq : h' = h ++ [v]) : Heap.Extends h h' := by
  subst heq
  exact ⟨[v], rfl⟩

/-- Extracts `ModeledBlockObs` from any observed `KernelModeled::check_modeled_block` call. -/
theorem extract_modeled_block_obs {rc block r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_modeled_block" [rc, block] h r h' cs) :
    Nonempty (ModeledBlockObs rc block h h' cs) := by
  match Obs.«KernelModeled::check_modeled_block».obs ev with
  | .run (ev_wnggyske := obsLoc) (ev55 := obsFam) (hc80 := hcsTop) .. =>
    match Obs.«KernelModeled::check_family».obs obsFam with
    | .run (ev_spdgszmw := obsClean) (ev_yqjbwijz := obsOrder) (ev_tffdhkaf := obsLoad)
        (ev601 := obsLenMembers) (ev634 := obsIndcCount) (ev664 := obsNparams)
        (ev_fhwfbkbu := obsOrigAddrs) (ev_srfmazjk := obsNoTypeRole)
        (ev_khhwlndz := obsBlockElim) (ev_gewhgzoi := obsOriginals)
        (ev_yqufphbw := obsFamilyRecs) (ev_sxtmabtd := obsFlatBlock)
        (ev_pwnldugi := obsNestedAux) (ev_wgrdxpxq := obsLenFlat)
        (ev_dowjzuoi := obsLt1) (ev_qpbvzkmv := obsLenRecs)
        (ev_ursqbimm := obsNoRole) (ev_dhyobyei := obsFirst)
        (hm_vjnynkbf := allocNilLvl) (ev_hfldupyl := obsBlockLevel)
        (hm_mpzffpar := allocNilParams) (ev_jklmnquz := obsPeelParams)
        (m_mcrdlbyg := hAuxStart) (sg_amvlpzzv := segClasses) (ev_vyyljjue := obsLenClasses)
        (ev_fjigjolm := obsAuxClasses) (ev_txlftlfq := obsFamilyRefs)
        (ev_mijgdqjt := obsOwnParams) (ev_eyycsyxm := obsGenRecs) (hc1474 := hcsFam) .. =>
      match Obs.«KernelModeled::block_elim».obs obsBlockElim with
      | .run (ev43 := obsCi) (hm159 := allocNil) (ev115 := obsLvl) (ev176 := obsPeers)
          (he213 := hrElim) (ev232 := obsNotZero) (he241 := hhElim) (hc242 := hcsElim) .. =>
        have hpair := Aiur.Value.tuple.inj hrElim
        simp only [List.cons.injEq, and_true] at hpair
        obtain ⟨hbnl, hoff⟩ := hpair
        subst hbnl hoff hhElim
        have hExtPre : Heap.Extends h _ :=
          obsLoc.heap_extends.trans <| obsClean.heap_extends.trans <| obsOrder.heap_extends.trans <|
          obsLoad.heap_extends.trans <| obsLenMembers.heap_extends.trans <|
          obsIndcCount.heap_extends.trans <| obsNparams.heap_extends.trans <|
          obsOrigAddrs.heap_extends.trans obsNoTypeRole.heap_extends
        have hExtToPeers : Heap.Extends h _ :=
          hExtPre.trans <| obsCi.heap_extends.trans <|
            (heap_extends_append_e2e allocNil).trans obsLvl.heap_extends
        have hExtToOrig : Heap.Extends h _ :=
          hExtPre.trans obsBlockElim.heap_extends
        have hExtMid : Heap.Extends _ _ :=
          obsOriginals.heap_extends.trans <| obsFamilyRecs.heap_extends.trans <|
          obsFlatBlock.heap_extends.trans <| obsNestedAux.heap_extends.trans <|
          obsLenFlat.heap_extends.trans <| obsLt1.heap_extends.trans <|
          obsLenRecs.heap_extends.trans <| obsNoRole.heap_extends.trans <|
          obsFirst.heap_extends.trans <| (heap_extends_append_e2e allocNilLvl).trans <|
          obsBlockLevel.heap_extends.trans <|
          (heap_extends_append_e2e allocNilParams).trans obsPeelParams.heap_extends
        have hExtToAux : Heap.Extends h hAuxStart := by
          match segClasses with
          | .n0 (he_mbothnfu := hh) .. =>
            rw [hh] at obsLenClasses
            exact hExtToOrig.trans <| hExtMid.trans obsLenClasses.heap_extends
          | .other (ev_dnmtlibl := evRec) .. =>
            exact hExtToOrig.trans <| hExtMid.trans <| evRec.heap_extends.trans obsLenClasses.heap_extends
        have hExtToGen : Heap.Extends h _ :=
          hExtToAux.trans <| obsAuxClasses.heap_extends.trans <|
            obsFamilyRefs.heap_extends.trans obsOwnParams.heap_extends
        exact ⟨
          { locator := _, clean := _, originals := _, np := _, bnl := _, off := _, lvl0 := _,
            flat := _, own := _, recs := _, n := _, params := _, blockLevel := _, classes := _,
            rOrig := _, rPeers := _, rAux := _, rGen := _,
            hLoc := _, hPeersStart := _, hPeersEnd := _, hOrigStart := _, hOrigEnd := _,
            hAuxStart := _, hAuxEnd := _, hGenStart := _, hGenEnd := _,
            csLoc := _, csPeers := _, csOrig := _, csAux := _, csGen := _,
            obsLocator := obsLoc
            obsPeers := obsPeers
            obsOriginals := obsOriginals
            obsAuxClasses := obsAuxClasses
            auxClassesTrace := extract_check_auxiliary_classes obsAuxClasses
            obsGenRecs := obsGenRecs
            subLoc := fun cl hcl => by rw [hcsTop]; simp [hcl]
            subPeers := fun cl hcl => by rw [hcsTop, hcsFam]; simp [hcsElim, hcl]
            subOrig := fun cl hcl => by rw [hcsTop, hcsFam]; simp [hcl]
            subAux := fun cl hcl => by rw [hcsTop, hcsFam]; simp [hcl]
            subGen := fun cl hcl => by rw [hcsTop, hcsFam]; simp [hcl]
            extLoc := obsLoc.heap_extends
            extToPeers := hExtToPeers
            extToOrig := hExtToOrig
            extToAux := hExtToAux
            extToGen := hExtToGen
            extEnd := Heap.Extends.refl _ }⟩

#guard_kernel_axioms IxVM_A.Ordinary.extract_modeled_block_obs [propext, Classical.choice, Quot.sound]

/-! ## Section 2: End-to-end family step (`ordinaryFamilyStep_endToEnd`) -/

private theorem zip_map_fst_e2e {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (x :: ·) (zip_map_fst_e2e (Nat.succ.inj h))

private theorem list_forall₂_of_getElem_e2e {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Forall₂.nil
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      refine List.Forall₂.cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) ?_
      exact ih (Nat.succ.inj hlen) fun i hx hy => h (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)

private theorem list_forall₂_getElem_e2e {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) :
    ∀ (k : Nat) (hx : k < xs.length) (hy : k < ys.length), R (xs[k]'hx) (ys[k]'hy) := by
  induction h with
  | nil => intro k hx _; exact absurd hx (Nat.not_lt_zero _)
  | cons ha _ ih =>
    intro k hx hy
    cases k with
    | zero => exact ha
    | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem consBlockInds_added_idx_e2e (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockInds p₁ isRec cvTas i env = ⟨added ++ env.consts⟩) ∧
        ∀ ci ∈ added, ∃ j, ∃ hj : j < cvTas.length,
          ci = .indInfo (cvTas[j]'hj) (blockCapsAt p₁ (i + j) isRec)
  | [], _ => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | cv :: rest, i => by
    obtain ⟨added, heq, hmem⟩ := consBlockInds_added_idx_e2e p₁ isRec rest (i + 1)
    refine ⟨added ++ [.indInfo cv (blockCapsAt p₁ i isRec)], fun env => ?_, fun ci hci => ?_⟩
    · simp only [consBlockInds, heq, List.append_assoc, List.singleton_append]
    · rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := hmem ci h1
        exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [Nat.add_assoc, Nat.add_comm 1 j]⟩
      · rw [List.mem_singleton] at h2
        exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩

private theorem consSumCtors_added_e2e (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consSumCtors nP cs env = ⟨added ++ env.consts⟩) ∧
        ∀ ci ∈ added, ∃ x ∈ cs, ci = .ctorInfo x.1 nP x.2
  | [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | x :: rest => by
    obtain ⟨added, heq, hmem⟩ := consSumCtors_added_e2e nP rest
    refine ⟨added ++ [.ctorInfo x.1 nP x.2], fun env => ?_, fun ci hci => ?_⟩
    · simp only [consSumCtors, heq, List.append_assoc, List.singleton_append]
    · rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := hmem ci h1
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
      · rw [List.mem_singleton] at h2
        exact ⟨x, List.mem_cons_self, h2⟩

private theorem consBlockCtors_added_e2e (nP : Nat) :
    ∀ (css : List (List (ConstantVal .anon × Nat))),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockCtors nP css env = ⟨added ++ env.consts⟩) ∧
        ∀ ci ∈ added, ∃ cs ∈ css, ∃ x ∈ cs, ci = .ctorInfo x.1 nP x.2
  | [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | cs :: rest => by
    obtain ⟨a1, heq1, hmem1⟩ := consSumCtors_added_e2e nP cs
    obtain ⟨a2, heq2, hmem2⟩ := consBlockCtors_added_e2e nP rest
    refine ⟨a2 ++ a1, fun env => ?_, fun ci hci => ?_⟩
    · simp only [consBlockCtors, heq1, heq2, List.append_assoc]
    · rcases List.mem_append.mp hci with h2 | h1
      · obtain ⟨cs', hcs', x, hx, rfl⟩ := hmem2 ci h2
        exact ⟨cs', List.mem_cons_of_mem _ hcs', x, hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hmem1 ci h1
        exact ⟨cs, List.mem_cons_self, x, hx, rfl⟩

private theorem find?_append_cases_e2e {added : List (ConstantInfo .anon)} {env : Env .anon}
    {k : Key .anon} {ci : ConstantInfo .anon}
    (h : (⟨added ++ env.consts⟩ : Env .anon).find? k = some ci) :
    ci ∈ added ∨ env.find? k = some ci := by
  unfold Env.find? at h
  rw [List.find?_append] at h
  cases h1 : added.find? (·.name == k) with
  | some x =>
    rw [h1] at h
    obtain rfl := Option.some.inj h
    exact Or.inl (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at h
    exact Or.inr h

private theorem constantValCheckJ_props_e2e {J : Judgements .anon}
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (h : ConstantValCheckJ J env cv cvA) :
    cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧ cvA.levelParams.Nodup := by
  obtain ⟨-, -, -, hnd, -, -, _, -, -, -, -, -, -, -, hcvEq⟩ := h.inv
  subst hcvEq
  refine ⟨rfl, rfl, ?_⟩
  have hnd' : ∀ {l : List LevelParam}, LevelParam.nodup l = true → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hl
      simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at hl
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hl.2⟩
      have hc := List.contains_iff_mem.mpr hm
      rw [hl.1] at hc
      exact nomatch hc
  exact hnd' hnd

private theorem constsResolve_of_envExt_e2e {e₁ e₂ : Env .anon} (hext : EnvExt e₁ e₂)
    (e : Expr .anon) (h : e.constsResolve e₁ = true) : e.constsResolve e₂ = true :=
  Ix.Kernel.Expr.constsResolve_le (fun _ hn => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hn
    simp [hext.find hc]) h

/-- Stage 2 `EtaStable` preservation (`env₁` → `consBlockCtors p₁.nP ctorsAs env₁`) for
`BlockCtorsRunJ rulesJ env₁ env₁` using `UniformEtaExtra.etaClosed`. -/
theorem etaStable_consBlockCtors_sameEnv {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (heta : EtaStable env)
    (hex : UniformEtaExtra env)
    (hext₁ : EnvExt env (consBlockInds p₁ isRec cvTas 0 env))
    (hext₂ : EnvExt (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (hfreshC : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, (consBlockInds p₁ isRec cvTas 0 env).find? x.1.name = none)
    (hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hcvLen : cvTas.length = p₁.members.length)
    (hcvNames : ∀ i (hi : i < p₁.members.length),
      (cvTas[i]'(hcvLen ▸ hi)).name = p₁.members[i].cvT.name)
    (hctorsLps : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₁.lps)
    (hCtors : BlockCtorsRunJ rulesJ (consBlockInds p₁ isRec cvTas 0 env)
      (consBlockInds p₁ isRec cvTas 0 env) p₁ (p₁.members.zip cvTas) ctorsAs sortsss) :
    EtaStable (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)) := by
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  obtain ⟨added₁, heq₁, hmem₁⟩ := consBlockInds_added_idx_e2e p₁ isRec cvTas 0
  obtain ⟨added₂, heq₂, hmem₂⟩ := consBlockCtors_added_e2e p₁.nP ctorsAs
  have heq₁' : env₁ = ⟨added₁ ++ env.consts⟩ := heq₁ env
  have heq₂' : consBlockCtors p₁.nP ctorsAs env₁ = ⟨added₂ ++ env₁.consts⟩ := heq₂ env₁
  have hfind_mem : ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
      (consBlockCtors p₁.nP ctorsAs env₁).find? x.1.name = some (.ctorInfo x.1 p₁.nP x.2) := by
    intro cs hcs x hx
    exact consBlockCtors_find?_ctor (by simpa [List.map_flatten] using hndC) hcs hx
  intro T kc cvT cvc caps nP nF hT hcap hctor hkc env' hext' d us args ty hlen hcl hinf
  have hT_env₁ : env₁.find? T = some (.indInfo cvT caps) := by
    rw [heq₂'] at hT
    rcases find?_append_cases_e2e hT with hnew | hold
    · obtain ⟨_, _, _, _, he⟩ := hmem₂ _ hnew; cases he
    · exact hold
  have hT_env₁' : (⟨added₁ ++ env.consts⟩ : Env .anon).find? T = some (.indInfo cvT caps) := by
    rwa [← heq₁']
  rcases find?_append_cases_e2e hT_env₁' with hTnew | hTold
  · obtain ⟨j, hj, hciEq⟩ := hmem₁ _ hTnew
    obtain ⟨hcvTEq, rfl⟩ := ConstantInfo.indInfo.inj hciEq
    simp only [Nat.zero_add] at hcap hctor
    have hjM : j < p₁.members.length := hcvLen ▸ hj
    have hgetD : p₁.members.getD j default = p₁.members[j]'hjM := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjM]
    unfold blockCapsAt at hcap hctor
    rw [hgetD] at hcap hctor
    cases hcs : (p₁.members[j]'hjM).ctors with
    | nil => rw [hcs] at hcap; simp at hcap
    | cons c rest =>
      cases rest with
      | cons _ _ => rw [hcs] at hcap; simp at hcap
      | nil =>
        rw [hcs] at hcap hctor
        dsimp only at hcap hctor
        have hnIdx0 : (p₁.members[j]'hjM).nIdx = 0 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcap
          exact hcap.1.1
        have hkcEq : c.1.name = kc := Option.some.inj hctor
        have hjZ : j < (p₁.members.zip cvTas).length := by
          rw [List.length_zip, hcvLen, Nat.min_self]; exact hjM
        have hpair : (p₁.members.zip cvTas)[j]? = some (p₁.members[j]'hjM, cvTas[j]'hj) := by
          rw [List.getElem?_eq_getElem hjZ]; simp
        obtain ⟨ctorsA, sortss, hctorsA, _, hdeclCtors⟩ := hCtors.2.2 j _ hpair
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
        obtain ⟨hnF_eq, _, _, hrun⟩ := hdeclCtors.2.2 0 c cA hc0 hcA0
        obtain ⟨hnameA, hlpsA, hndA⟩ := constantValCheckJ_props_e2e hrun.1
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
          exact hfind_mem ctorsA hctorsA_mem cA hcA_mem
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
  · rw [heq₂'] at hkc
    rcases find?_append_cases_e2e hkc with hCnew | hCold₁
    · obtain ⟨cs, hcs, x, hx, hciEq⟩ := hmem₂ _ hCnew
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
      have hnameC : x.1.name = kc := by
        unfold Env.find? at hkc
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hkc
      obtain ⟨ciOld, hciOld⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hTold hcap hctor)
      have hf1 := hext₁.find hciOld
      rw [← hnameC, hfreshC cs hcs x hx] at hf1
      exact nomatch hf1
    · have hCold : env.find? kc = some (.ctorInfo cvc nP nF) := by
        have hC' : (⟨added₁ ++ env.consts⟩ : Env .anon).find? kc = some (.ctorInfo cvc nP nF) := by
          rwa [← heq₁']
        rcases find?_append_cases_e2e hC' with hCnew₁ | hCold₀
        · obtain ⟨_, _, he⟩ := hmem₁ _ hCnew₁; cases he
        · exact hCold₀
      exact heta T kc cvT cvc caps nP nF hTold hcap hctor hCold env'
        (hext₁.trans (hext₂.trans hext')) d us args ty hlen hcl hinf

/-- Minimal end-to-end residual hypotheses for a modeled inductive family
`(b₀, bRec, m0 :: dataRest, es)` after ALL 8 discharge modules (`OrdinaryGlueSmall`,
`ScopedLiftInstances`, `PosAugWhnf`, `Stage3PosGlue`, `Stage34Glue`, `RecsGeneratorEq`,
`RecsBuilderEq`, and `ModeledBlockObs`) have closed their stages:
- `EtaStable cS.env` is discharged by `etaStable_of_uniformInv_extra` from `UniformEtaExtra cS.env`.
- `T_ctors`, `T_pos`, `T_recs` and their soundness / `hinfSort_env₁` / `hctorsAnnPinned` /
  `env₁ = env_ctors` disjointness are discharged by `OrdinaryGlueSmall.mkCtorsOracle`, `mkPosOracle`,
  and `mkRecsOracle`.
- `hwf₁`, `heta₁`, `hctorsAsFresh`, `hctorsAsWf`, `heta₂`, `NewLoads`, `NewRecEnvFacts`,
  `NewRecLoads` are discharged by `ScopedLiftInstances` + `etaStable_consBlockCtors_sameEnv`.
- `AuxClassesTrace`, `BlockPeerMeta`, `MemberInertEnv`, WHNF transport, `FieldsPosOk` guard &
  `nestResHead`, `ClassMajorOk`, and outside-seed `ContKeyOk` are discharged by `ModeledBlockObs` +
  `Stage3PosGlue` + `PosAugWhnf`.
- `classesNfs` and member-local `checkStoredRecs` (fixing the over-quantified `caps.ruleK = false`
  audit item!) are discharged by `Stage34Glue.classesNfs_of_nestState` and
  `Stage34Glue.checkStoredRecs_of_member_ruleK_false`. -/
structure OrdinaryEndToEndHyps (cS : ScopedCtx) [cS.TableKeyed]
    (calls : List (Call F)) (b₀ bRec : ByteAddr) (ptrBlk : SV)
    (m0 : Member) (dataRest : List Member) (es : List Eliminator)
    (delta : Nat)
    (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
    (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
    (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)) : Prop where
  -- Context & Stage 0
  ht : cS.t.check = .ok ()
  htwf : cS.t.wf = true
  hstore_run : LoadedReads.RunStore calls cS.E
  hstore_env : Ix.Kernel.Open.StoreInv cS.env
  hef : Core.CoreEnvFacts cS.toCtx
  hlf : Core.ScopedLoadFacts cS
  hgood : Core.CoreGood cS calls
  hall : ∀ cl, cS.allowed cl
  hauxSynced : Decl.AuxRootSynced cS.env
  hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk (m0 :: dataRest) es
  helim : DeclaredElimination (m0 :: dataRest) es
  hdelta : delta ≤ 1
  he0 : ∀ e0, es[0]? = some e0 →
    e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)
  hends : ∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u
  hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false
  hresC : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors, reservedBasisNames.contains c.key = false
  hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false
  hret : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors,
    Declared.Returns (m0.raw.params + c.raw.fields) c.raw.type m.key m0.raw.lvls
  hmemLt : (m0 :: dataRest).length < UInt64.size
  hctorLt : ∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size
  hrecLt : es.length < UInt64.size
  hprojInd : ∀ (j : Nat) (m : Member), (m0 :: dataRest)[j]? = some m →
    ∃ ind, recordOf cS.E (memberAddr (ixAddr b₀) j (.indc ind)) =
      some (memberProjection (ixAddr b₀) j (.indc ind))
  hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
    (m0 :: dataRest)[j]? = some m → m.ctors[k]? = some ct →
    recordOf cS.E (ctorAddr (ixAddr b₀) j k) =
      some (constructorProjection (ixAddr b₀) j k)
  hprojRec : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
    ∃ r, recordOf cS.E (memberAddr (ixAddr bRec) j (.recr r)) =
      some (memberProjection (ixAddr bRec) j (.recr r))
  -- Observed `check_modeled_block` trace
  hblockObs : ∃ (rcBlk rBlk : SV) (hBlkStart hBlkEnd : Heap F) (csBlk : List (Call F)),
    (∀ cl ∈ csBlk, cl ∈ calls) ∧
    ObsFn W "KernelModeled::check_modeled_block" [rcBlk, ptrBlk] hBlkStart rBlk hBlkEnd csBlk
  -- Classical oracle pin soundness (feeding `OrdinaryGlueSmall.mkCtorsOracle` / `mkPosOracle` / `mkRecsOracle`)
  hAnnPinC : ∀ env d e e', annPinC env d e = some e' → rulesJ.annot env d e e'
  hInfPinC : ∀ env d e ty, infPinC env d e = some ty → rulesJ.infer env d e ty
  hInfSortPinC : ∀ env d e ty, infPinC env d e = some ty → ∃ u, rulesJ.sort env d ty u
  hSrtPinC : ∀ env d t u, srtPinC env d t = some u → rulesJ.sort env d t u
  hAnnPinR : ∀ env d e e', annPinR env d e = some e' → rulesJ.annot env d e e'
  hctorsAnnotEx : ∀ (env₁ : Env .anon) (m : Member), m ∈ (m0 :: dataRest) →
    ∀ c ∈ m.shape.ctors, ∃ tyA, rulesJ.annot env₁ 0 c.1.type tyA
  -- Stage 1: Block decode / address-list representation for `check_originals` & `peers_agree` + `NewLoads` hook
  hstage1 : ∀ (p₀ : BlockParts .anon),
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    ∃ (csOrig csPeers : List (Call F)) (h₀ h₀' h₁ h₁' : Heap F)
      (rc₀ block originals np₀ nl₀ outOrig : SV)
      (rc₁ typeAddrs nl₁ lvl0 outPeers : SV) (ℓ0 : KLevel)
      (bytes : ByteArray) (src : Ixon.Constant) (ms : Array Ixon.MutConst)
      (inds : List Ixon.Inductive) (xs : List ByteAddr)
      (blob : _root_.Address → Option ByteArray),
      Core.RCRep cS.t cS.lim h₀ rc₀ ∧
      Core.RCRep cS.t cS.lim h₁ rc₁ ∧
      RepKLevel h₁ ℓ0 lvl0 ∧
      Bounded calls ∧
      ¬ HashConflict calls ∧
      BlobCoverage calls blob ∧
      Hashed calls bytes ∧
      _root_.Address.blake3Pure bytes = ixAddr b₀ ∧
      Ixon.deConstantExact bytes = .ok src ∧
      src.info = .muts ms ∧
      ms.size < 2 ^ 39 ∧
      ms.toList = inds.map .indc ∧
      (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m, #[], #[], #[], #[]⟩)) ∧
      AddressRef h₀ b₀ block ∧
      RepList addrListEnum AddressRef h₀ xs originals ∧
      RepList addrListEnum AddressRef h₁ xs typeAddrs ∧
      xs.length = ms.size ∧
      xs.map ixAddr = (ms.toList.mapIdx fun i m =>
        Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m)) ∧
      (∀ cl ∈ csOrig, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig ∧
      (∀ cl ∈ csPeers, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::peers_agree"
        [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers ∧
      (∀ j (hj : j < (m0 :: dataRest).length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
          (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
          (exprReader cS.t blob src id (blockSelf cS.t (ixAddr b₀) ms)).read ind.typ =
            .ok (m0 :: dataRest)[j].type) ∧
      (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none)
  hnewLoads₁ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    ∀ added : List (ConstantInfo .anon),
      env₁ = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added
  -- Stage 2: Per-member constructor checks & `NewLoads` hook
  hstage2 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    cvTas.length = p.members.length →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (ind_lvl : KLevel),
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u) ∧
      m0.raw.lvls < 4294967296 ∧
      p.nP < 72057594037927936 ∧
      Core.LvEq p.resSort ind_lvl ∧
      p.isProp = (Level.isEquiv p.resSort .zero == some true) ∧
      (∀ idx < p.members.length,
        ∃ (mem : Member) (cvTa : ConstantVal .anon)
          (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F)
          (csCtors : List (Call F))
          (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SV)
          (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
          (m0 :: dataRest)[idx]? = some mem ∧
          cvTas[idx]? = some cvTa ∧
          idx < 72057594037927936 ∧
          cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
          mem.shape.nIdx < 72057594037927936 ∧
          mem.shape.ctors.length < 72057594037927936 ∧
          (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
          (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
          (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
          Core.RCRep cS₁.t cS₁.lim startCtors rcCtors ∧
          Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
          (∀ cl ∈ csCtors, cl ∈ calls) ∧
          ObsFn W "KernelCheck::check_modeled_ctors"
            [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
              .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
            startCtors rCtors stopCtors csCtors ∧
          Core.RCRep cS₁.t cS₁.lim startGuards rcGuards ∧
          Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
          Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
          RepKLevel startGuards ind_lvl lvl0 ∧
          (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
          (∀ cl ∈ csGuards, cl ∈ calls) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
              membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
            startGuards rGuards stopGuards csGuards)
  hnewLoads₂ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level))) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∀ added : List (ConstantInfo .anon),
      env_ctors = ⟨added ++ env₁.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩) added
  -- Stage 3: Positivity, classes, `nestSeeds`, `memberFree`
  hstage3 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level))) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₁ := liftScopedCtx cS env₁
    let T := composeStageOracles cS.env env₁ env_ctors T_formers
      (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) mkPosOracle (mkRecsOracle annPinR)
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (rc block paramsV blockLevelV entries members nl np : SV)
      (hAux hAux' : Heap F)
      (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux' ∧
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
        p₁.memberNames[t]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
      (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
        e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
      -- `BlockPeerMeta` uniqueness hook (discharged by `Stage3PosGlue.blockPeerMeta_of_blockIndsRunJ`)
      (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
        m < p₁.memberNames.length →
        Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
        Ingress.ConstantTablesValid cm →
        cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
        ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
      (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
        (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
          rulesJ.whnf env₁ d_circ e_raw w_raw →
          exprMentionsAny ctx.names e_raw = false →
          PosRel ctx d_circ dep e_raw e_nest →
          ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
            PosRel ctx d_circ dep w_raw w_nest) ∧
        (∀ k ∈ motiveKeys,
          ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
        (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
          ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
        (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
            { classKeyCanon ctx.params k with ds := ds' }) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
            c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
            (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
            (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          LevelParam.nodup c.1.levelParams = true ∧
          ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
            ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
              (∀ h₀, Heap.Extends h h₀ →
                RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                v₂ ≠ .field 0 →
                NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.RCRep cS₁.t cS₁.lim h rc ∧
              Core.TypesRep cS₁.κ Γ h d_circ types ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis c.2 = some (bs, body) ∧
              (∃ h_fv ty_fv, body.getAppFn = .fvar h_fv ty_fv) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  c.2 0 crest ks nds cur →
                cur.looseBVarsBounded 0 = true ∧
                (∀ i < c.2, ks.getD i .ordinary ≠ .ordinary →
                  (∀ q ∈ nds.drop (i + 1), q.1.looseBVarsBounded 0 = true ∧
                    exprHasFVar (ctx.hiAt 0 + i) q.1 = false) ∧
                  exprHasFVar (ctx.hiAt 0 + i) cur = false) ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
        (∀ (rootFuel : Expr .anon → Nat)
            (outss : List (List (List NestFieldKind × Expr .anon))),
          ctorsAs.length = outss.length →
          (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
            ctorsAs[m]? = some cs →
            ∀ (os : List (List NestFieldKind × Expr .anon)),
              outss[m]? = some os →
              ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
              ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                o.2.allLevelParamsDefined ctx.lps = true ∧
                ∃ xq : List (Expr .anon) × Expr .anon,
                  openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                  ∀ j < c.2, ∃ fv ty u,
                    xq.1[j]? = some fv ∧
                    (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                    (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                    ((Level.isEquiv ctx.sort .zero == some true) = false →
                      ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
        (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
          checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
          ∀ M ∈ Ms, M.member = none →
            let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
            ∃ cvC capsC ty sL F,
              ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
              s.1.lvls.length = cvC.levelParams.length ∧
              (cvC.type.stripPis s.1.ds.length).isSome = true ∧
              instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
              ty.piBinders.2 = .sort sL ∧
              ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
              (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
              ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
        (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
        (∀ x ∈ holes, x.occDeep p.memberNames = false))
  -- Stage 4: Recursor generation, `StoredRecsRun`, and rule firing
  hstage4 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level)))
      (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
      (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon))) (pos st : NestState .anon)
      (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
    let T := composeStageOracles cS.env env₁ env_ctors T_formers
      (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) mkPosOracle (mkRecsOracle annPinR)
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
    checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
    checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
      .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
    nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
    Core.CoreEnvFacts cS₂.toCtx →
    Core.ScopedLoadFacts cS₂ →
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F)
      (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
      (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
      (pre : List (Expr .anon × BinderMeta))
      (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      p.toBlockShape.recs.length = es.length ∧
      p.toBlockShape.recs.length = tyAs.length ∧
      (delta = 1 → p.toBlockShape.elim = m0.raw.lvls) ∧
      (∀ rcS ∈ p.toBlockShape.recs,
        rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
      (∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false) ∧
      ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
        List.range p.toBlockShape.k) ∧
      (p.toBlockShape.recs.map (·.cvR.name)).Nodup ∧
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero) ∧
      Core.RCRep cS₂.t cS₂.lim hStart rc ∧
      (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
        p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
        ∃ (slotAddr : ByteAddr),
          rcS.cvR.levelParams.length < 4294967296 ∧
          env_ctors.find? rcS.cvR.name = none ∧
          reservedBasisNames.contains rcS.cvR.name = false ∧
          rcS.cvR.name.isProjFnShape = false ∧
          rcS.cvR.type.looseBVarsBounded 0 = true ∧
          rcS.cvR.type.hasFvar = false ∧
          rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
          (mkRecsOracle annPinR).ann env_ctors 0 rcS.cvR.type = some tyA ∧
          tyA.constsResolve env_ctors = true ∧
          (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
          ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
              j slotAddr hStart hEnd ∧
            ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
              Heap.Extends hStart h →
              ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
              loadValue m₁ x = .ok ci →
              ci = .construct "KernelTypes::KConstantInfo" "Rec"
                [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
              ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                (.field (j : F)) ci m₁ m₂ →
              nl' = .field (rcS.cvR.levelParams.length : F) ∧
              ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
      -- `classesNfs` discharged via `Stage34Glue.classesNfs_of_nestState`!
      (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList M.lvls e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
          let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
            (targetHoles (cvTas.map (·.type)) M.pfvs.length)
          let a' := absM (targetCanonParams M.pfvs a)
          let b' := absM (targetCanonParams M.pfvs b)
          a' ≠ b' →
            (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
            (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
      (∀ Ms' : List (TargetMajor .anon),
        classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' →
        classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
        (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
        Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
        (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
          some pre ∧
        classRecTysOk (oracleOps T) (mkFEnv env_ctors)
          ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
          p.toBlockShape.k p.toBlockShape.recs
          ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
          rd.recCls = .ok cvGs ∧
        classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
          (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
          ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
          (classRecOf rd.recCls cvGs)
          (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
          cvGs rd.recCls = .ok out) ∧
      -- Major-premise checks for `checkBlockRec` (`out`) and firing (`out'`)
      (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some entry ∨ out'[j]? = some entry →
        ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
          (np_n nmot_n nmin_n ni_n : Nat),
          np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
          p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
          p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
          cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
          ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
            (.field (ni_n : F)) expected aux args levels hm hm' ∧
          (∀ m, entry.2.1.member = some m →
            aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
            Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
            ∃ expLvls, RepKLevelList hm expLvls levels ∧
              ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                  (entry.1.levelParams.map Level.param))) ∧
          (entry.2.1.member = none →
            entry.1.type.constsResolve env_ctors = true ∧
            entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
            ∀ lvls pins,
              Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
              pins.length = entry.2.1.nPc)) ∧
      -- Stored recursors (`StoredRecsRun` via `Stage34Glue.storedRecsRun_of_member_ruleK_false`)
      es.length = out.length ∧
      out'.length = out.length ∧
      (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some g → g.2.1.member.isSome = true →
        ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false) ∧
      (∀ (j : Nat) (e : Eliminator)
        (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some g → out'[j]? = some x →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
        x.2.1 = g.2.1 ∧
        x.1 = { g.1 with type := x.1.type } ∧
        ∃ (sh : LeanRecShape) (l : Bool),
          storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
          leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
            (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
          (g.2.1.member = none →
            auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams x.1.type =
              auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)) ∧
      (∀ o ∈ out, env_ctors.find? o.1.name = none) ∧
      (∀ o ∈ out, Decl.NonAuxKey o.1.name)

/-- `BlockRouteJ` together with per-member former `ConstantValCheckJ` witnesses and
declared-vs-major recursor rule-header alignment, preserving full fidelity for `StoredAs`. -/
def BlockRouteJWithFidelity (env : Env .anon) (data : List Member) (es : List Eliminator)
    (nP : Nat) (env₂ : Env .anon) : Prop :=
  ∃ p₀, blockParts? nP (Declared.block data es) = some p₀ ∧
    ∃ (_ : (p₀.allCtors.map (·.1.name)).Nodup)
      (_ : p₀.memberNames.Nodup)
      (ops : CheckerOps .anon (CheckM .anon)) (_ : OpsJudged ops rulesJ)
      (eqLvl : Level → Level → CheckM .anon Bool) (_ : EqLvlSound (md := .anon) eqLvl)
      (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
      (isRec : Bool) (env₁ : Env .anon) (cvTas : List (ConstantVal .anon))
      (p₁ : BlockShape .anon) (p : BlockParts .anon)
      (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level)))
      (ctx : NestCtx .anon) (holes : List (Expr .anon))
      (rd : ClassRead .anon) (Ms : List (TargetMajor .anon))
      (kinds : List (List (List NestFieldKind))) (nfs : List (List (Expr .anon)))
      (pos st : NestState .anon) (isorts : List (List Level))
      (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
      List.Forall₂ (fun m cvTa => ConstantValCheckJ rulesJ env m.cvT cvTa) p₀.members cvTas ∧
      p = p₀.complete p₁ ∧
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss ∧
      blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) ∧
      checkBlockClassesAt eqLvl ops (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) ∧
      checkBlockPositivityAt eqLvl rootFuel ops env₁ env₁.find? p cvTas ctorsAs = .ok (kinds, nfs, pos) ∧
      nestSeedsAt eqLvl seedFuel ops env₁ ctx (classSeeds ctx holes Ms) pos = .ok st ∧
      isRec = blockRawRec p₀ ∧
      checkBlockIdxSorts ops env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
      checkBlockRec ops (consBlockCtors p.nP ctorsAs env₁) p (blockNestedBit p.toBlockShape kinds)
        ctx.params st.ctorNfs.toList rd Ms (Declared.block data es) cvTas = .ok out ∧
      StoredRecsRun (consBlockCtors p.nP ctorsAs env₁).find? p.toBlockShape rd (Declared.block data es) out out' ∧
      (∀ (j : Nat) (e : Eliminator) (x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out'[j]? = some x →
          e.rules.length = x.2.1.ctors.length ∧
          ∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
            e.rules[k]? = some r → x.2.1.ctors[k]? = some ct →
              r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
      (∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out'[j]? = some t →
        ∀ rl ∈ tgtStoredRules (consBlockCtors p.nP ctorsAs env₁).find?
            (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) t.1
            (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
          rl.fire ≠ .inert) ∧
      checkBlockTables (m := CheckM .anon) p.toBlockShape
        (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
        (consBlockRecsT (consBlockCtors p.nP ctorsAs env₁).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs env₁))
          p.toBlockShape 0 out' (consBlockCtors p.nP ctorsAs env₁)) = .ok env₂ ∧
      Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok

theorem BlockRouteJWithFidelity.toBlockRouteJ {env : Env .anon} {data : List Member}
    {es : List Eliminator} {nP : Nat} {env₂ : Env .anon}
    (h : BlockRouteJWithFidelity env data es nP env₂) :
    BlockRouteJ rulesJ env (Declared.block data es) nP env₂ := by
  obtain ⟨p₀, hp₀, hctorsNd, hmemsNd, ops, hJ, eqLvl, heqLvl, rootFuel, seedFuel,
    isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, out', hInd, _, hpc, hCtors, hCtx, hCls, hPos, hSeeds, hIsRec, hIdxSorts,
    hRec, hStored, _, hFire, hTables, hMemFree⟩ := h
  exact ⟨p₀, hp₀, hctorsNd, hmemsNd, ops, hJ, eqLvl, heqLvl, rootFuel, seedFuel,
    isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, out', hInd, hpc, hCtors, hCtx, hCls, hPos, hSeeds, hIsRec, hIdxSorts,
    hRec, hStored, hFire, hTables, hMemFree⟩

/-- Model-free end-to-end ordinary-record family step producing `BlockRouteJWithFidelity` from
`StoreInv`, `UniformEtaExtra`, `ThmLevels`, and `StoreArR` without any set-theory model parameter. -/
theorem ordinaryFamilyStep_endToEnd_blockRouteWithFidelity
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hStore₀ : Ix.Kernel.Open.StoreInv cS.env)
    (hex : UniformEtaExtra cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (hyps : OrdinaryEndToEndHyps cS calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC annPinR) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJWithFidelity cS.env (m0 :: dataRest) es p₀.nP env₂ := by
  let data := m0 :: dataRest
  let T_ctors := mkCtorsOracle data annPinC infPinC srtPinC
  let T_pos := mkPosOracle
  let T_recs := mkRecsOracle annPinR
  -- Oracle soundness & disjointness from `OrdinaryGlueSmall`
  have hT_ctors : OracleSound T_ctors :=
    oracleSound_mkCtorsOracle hyps.hAnnPinC hyps.hInfPinC hyps.hSrtPinC
  have hT_pos : OracleSound T_pos := oracleSound_mkPosOracle
  have hT_recs : OracleSound T_recs := oracleSound_mkRecsOracle hyps.hAnnPinR
  have hinfSort_env₁ : ∀ (env₁ : Env .anon) d e ty,
      (T_ctors.union T_pos).inf env₁ d e = some ty → ∃ u, rulesJ.sort env₁ d ty u :=
    hinfSort_mkCtors_union_mkPos hyps.hInfSortPinC
  have hctorsAnnPinned : ∀ (env₁ : Env .anon) (m : Member), m ∈ data →
      ∀ c ∈ m.shape.ctors, ∃ tyA, T_ctors.ann env₁ 0 c.1.type = some tyA :=
    hctorsAnnPinned_mkCtorsOracle hyps.hctorsAnnotEx
  -- `EtaStable cS.env` from `Uniform.Inv V cS.env` + `UniformEtaExtra cS.env`
  have heta₀ : EtaStable cS.env := hex.etaStable
  -- Stage 0: Block recognition, Nodup, NonAuxKey, basisPinHit = none
  obtain ⟨first, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hyps.hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hyps.hread
  have hes0 : es[0]? = some e0 := by
    cases es with
    | nil => cases he0Head
    | cons x _ => simpa using he0Head
  have hmlvl : ∀ m ∈ data, m.raw.lvls = m0.raw.lvls := fun m hm =>
    (hmemFields m hm).1.trans hmlvl0.symm
  have hclvl : ∀ m ∈ data, ∀ c ∈ m.ctors, c.raw.params = m0.raw.params ∧ c.raw.lvls = m0.raw.lvls := by
    intro m hm c hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨_, hp, hl⟩ := hctorFields m hm k c hk
    exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩
  obtain ⟨hmemNd, hctorNd, _⟩ := nodup_of_readsBlock hyps.hread hyps.htwf hyps.hmemLt hyps.hctorLt
    hyps.hrecLt hyps.hprojInd hyps.hprojCtor hyps.hprojRec
  obtain ⟨p₀, hparts, hpMembers, hpNP, hpLps, hpLarge⟩ :=
    Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0) (nP := m0.raw.params)
      (nl := m0.raw.lvls) (delta := delta)
      rfl hes0 rfl hyps.hdelta (hyps.he0 e0 hes0) hyps.hends hmlvl hclvl
      hyps.hresM hyps.hresC hyps.hresR hmemNd hyps.hret
  obtain ⟨hctorsNd, hmemsNd⟩ := blockParts_nodup_of_members hpMembers hmemNd hctorNd
  have hnames : ∀ ci ∈ Declared.block data es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock hyps.hread
  have hunpinned : basisPinHit (Declared.block data es) = none :=
    basisPinHit_of_readsBlock hyps.hread
  -- Stage 1: Formers (`check_originals` + `peers_agree`)
  set isRec := blockRawRec p₀
  obtain ⟨csOrig, csPeers, h₀, h₀', h₁, h₁', rc₀, block₀, originals, np₀, nl₀, outOrig,
    rc₁, typeAddrs, nl₁, lvl0, outPeers, ℓ0, bytes, src, ms, inds, xs, blob,
    hrc₀, hrc₁, hlvl0, hbd, unique, cover, hash, owner, decoded, shape, small, order, projected,
    base, repXs₀, repXs₁, xsLen, xsNames, insideOrig, runOrig, insidePeers, runPeers, hdecl, hfresh⟩ :=
    hyps.hstage1 p₀ hparts hpMembers hpNP hpLps hpLarge
  obtain ⟨T_formers, tyA0, s0, annsRest, hT_formers, h0Ok, hrestOk, hagree,
    halignedF, hInd, _hext₁F, _isortsF, _hisortsF, _hisLenF⟩ :=
    blockIndsRunJ_and_idxSorts_of_check_originals_and_peers (isRec := isRec)
      hyps.ht hyps.hstore_env hyps.hef hyps.hlf hyps.hgood hrc₀ hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected base repXs₀ repXs₁ xsLen xsNames insideOrig runOrig
      insidePeers runPeers hpMembers (fun m hm => hmlvl m (List.mem_cons_of_mem _ hm))
      hdecl hfresh hyps.hresM
  set cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
  set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
    (dataRest.map Member.shape) annsRest
  set cvTas := cvTa0 :: cvsRest.map (·.1)
  set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  set p := p₀.complete p₁
  set env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
  have hformerAligned : FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas := by
    obtain ⟨source, _, _, _, _, _, _, _, _, _, _, hsrcR, _⟩ := hyps.hread
    have hrecAtS : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
      rwa [← hyps.hstore_run.recordOf_eq_recordAt]
    have hsrcEq : src = source := hyps.hstore_run.record_eq hrecAtS hash owner decoded
    subst source
    intro src' ms' hrec' hinfo'
    have hsrcEq' : src' = src := Option.some.inj (hrec'.symm.trans hrecAtS)
    subst hsrcEq'
    have hmsEq' : ms' = ms := by
      rw [shape] at hinfo'
      exact Ixon.ConstantInfo.muts.inj hinfo'.symm
    subst hmsEq'
    exact halignedF
  -- Discharge `hwf₁` via `ScopedLiftInstances.formerWf_of_formerCore`!
  have hwf₁ : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve cS.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact formerWf_of_formerCore h0Ok
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hiD hiA
      simpa [cvsRest, p₁] using formerWf_of_formerCore hfi
  have hcvTasNames : cvTas.map (·.name) = p₀.memberNames := by
    have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
    have hrestNames : (cvsRest.map (·.1)).map (·.name) = (dataRest.map Member.shape).map (·.cvT.name) := by
      apply List.ext_getElem
      · simp only [cvsRest, List.length_map, List.length_zipWith]
        rw [List.length_map] at hlenR; omega
      · intro i hi1 hi2; simp [cvsRest]
    change cvTa0.name :: (cvsRest.map (·.1)).map (·.name) = p₀.members.map (·.cvT.name)
    rw [hpMembers, List.map_cons, List.map_cons, hrestNames]
  have hcvTasNd : (cvTas.map (·.name)).Nodup := by rw [hcvTasNames]; exact hmemsNd
  have hcvTasFresh : ∀ cv ∈ cvTas, cS.env.find? cv.name = none := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact h0Ok.fresh
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hiD hiA
      simpa [cvsRest] using hfi.fresh
  have hcvTasNonAux : ∀ cv ∈ cvTas, Decl.NonAuxKey cv.name := by
    intro cv hcv
    have hmemN : cv.name ∈ p₀.memberNames := by rw [← hcvTasNames]; exact List.mem_map_of_mem hcv
    rw [BlockShape.memberNames, hpMembers, List.map_map] at hmemN
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmemN
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna := hnames _ hciMem
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, Member.shape, ← hmEq] using hna
  have hcvTasNt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T := fun cv hcv =>
    ne_projTableName_of_nonAuxKey (hcvTasNonAux cv hcv)
  obtain ⟨hext₁, hef₁, hlf₁, hgood₁⟩ :=
    tableKeyed_lift_consBlockInds hyps.hef hyps.hlf hyps.hgood heta₀ hcvTasNd hcvTasFresh
      hcvTasNt hwf₁ (hyps.hnewLoads₁ p₀ p₁ cvTas T_formers hparts hT_formers hInd hformerAligned hpMembers hpNP hpLps hpLarge)
  set cS₁ := liftScopedCtx cS env₁
  have hlenCvTas : cvTas.length = p.members.length := by
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      simpa [List.map_cons] using hpMembers
    rw [hmemP]
    simp [cvTas, cvsRest, hrestOk.length_eq]
  -- Stage 2: Constructors
  obtain ⟨ind_lvl, hmatch, hnl_lt, hnP_lt, hlveq, hisProp, hmembersC⟩ :=
    hyps.hstage2 p₀ p₁ cvTas T_formers hparts hT_formers hInd hformerAligned hpMembers hpNP hpLps hpLarge hlenCvTas hef₁ hlf₁
  have hpMembersP : p.members = data.map Member.shape := by
    simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
    exact hpMembers
  have hpLpsP : p.lps = List.range m0.raw.lvls := by
    simpa [p, BlockParts.complete, p₁, BlockShape.withSorts, BlockShape.lps] using hpLps
  have hpNPP : ∀ m0', data[0]? = some m0' → p.nP = m0'.raw.params := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'
    simp only [p, BlockParts.complete_nP, p₁, BlockShape.withSorts_nP]
    exact hpNP
  have hnlP : ∀ m0', data[0]? = some m0' → m0.raw.lvls = m0'.raw.lvls := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'; rfl
  obtain ⟨ctorsAs, sortsssT, hCtors, hctorAligned⟩ :=
    blockCtorsRunJ_of_readsBlock_and_guards (cS := cS₁)
      hyps.ht hyps.hstore_run hyps.hread hyps.helim hmatch hpMembersP hpLpsP hnl_lt
      hpNPP hnlP hnP_lt hlenCvTas hlveq hisProp hef₁ hlf₁ hgood₁.raw hyps.hall hmembersC
  set env_ctors := consBlockCtors p.nP ctorsAs env₁
  set T := composeStageOracles cS.env env₁ env_ctors T_formers T_ctors T_pos T_recs
  have hT : OracleSound T := oracleSound_composeStageOracles hT_formers hT_ctors hT_pos hT_recs
  have hne01 : cS.env ≠ env₁ := env_ne_consBlockInds_cons
  have hne02 : cS.env ≠ env_ctors := env_ne_consBlockCtors_consBlockInds_cons
  have hidxPinT : ∀ mc ∈ p.members.zip cvTas, IdxSortsPinned T env₁ p₁.nP mc.1 mc.2 := by
    intro mc hmc
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simpa [data, List.map_cons] using hpMembersP
    rw [hmemP] at hmc
    simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
    rcases hmc with rfl | hmc
    · obtain ⟨stype, hinf⟩ := h0Ok.typed
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (hinfSort_env₁ env₁) hinf
    · have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      have hlenCvs : (cvsRest.map (·.1)).length = (dataRest.map Member.shape).length := by
        simp [cvsRest, List.length_zipWith, hlenR]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
      simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
      simp only [List.getElem_zip] at hget
      rw [← hget]
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hi hiA
      obtain ⟨stype, hinf⟩ := hfi.typed
      have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
          annsRest[i].1 := by simp only [List.getElem_map, cvsRest, List.getElem_zipWith]
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (hinfSort_env₁ env₁)
        (by simpa only [htyEq] using hinf)
  obtain ⟨_, _, isorts, hIdxSortsT, _⟩ :=
    blockIndsRunJ_and_idxSorts_oracleOps (isRec := isRec) hT
      (by simpa [data, List.map_cons] using hpMembers) h0Ok hrestOk hagree hidxPinT
  -- Discharge `hlift₂` (`heta₁`, `hctorsAsNd`, `hctorsAsFresh`, `hctorsAsNonAux`, `hctorsAsWf`)
  -- via `ScopedLiftInstances`!
  have hfreshC_p₁ : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, env₁.find? c.1.name = none := by
    intro ms hms c hc
    have hmemP₁ : p₁.members = data.map Member.shape := hpMembers
    rw [hmemP₁] at hms
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
    have hidxP : idx < p.members.length := by rw [hpMembersP, List.length_map]; exact hidx
    obtain ⟨mem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgetM, _, _, _, _, _, hfrM, _⟩ :=
      hmembersC idx hidxP
    have hmemEq : mem = data[idx]'hidx := Option.some.inj (hgetM.symm.trans (List.getElem?_eq_getElem hidx))
    rw [← hmemEq] at hc
    exact hfrM c hc
  have heta₁ : EtaStable env₁ := etaStable_consBlockInds heta₀ hext₁ hfreshC_p₁
  have hctorsAsFresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none :=
    ctorsFresh_of_blockCtorsRunJ hCtors
  have hctorsAsWf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
      x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve env₁ = true ∧ x.1.type.looseBVarsBounded 0 = true :=
    ctorsWf_of_blockCtorsRunJ hCtors
  obtain ⟨hnC, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hctorsAsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hnC
    simpa [List.map_map, Function.comp_def, p, p₁] using h1
  have hctorsAsNd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    rw [hctorsAsMapNames]
    have hfst : (p.members.zip cvTas).map Prod.fst = p₀.members := by
      rw [List.map_fst_zip (by omega)]; exact hpMembersP.trans hpMembers.symm
    have hzip : ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten =
        p₀.allCtors.map (·.1.name) := by
      calc ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten
          = (((p.members.zip cvTas).map Prod.fst).map (fun m => m.ctors.map (·.1.name))).flatten := by
            simp [List.map_map, Function.comp_def]
        _ = (p₀.members.map (fun m => m.ctors.map (·.1.name))).flatten := by rw [hfst]
        _ = p₀.allCtors.map (·.1.name) := by
            simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def]
    rw [hzip]; exact hctorsNd
  have hctorsAsNonAux : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name := by
    intro cs hcs x hx
    have hxn : x.1.name ∈ (ctorsAs.map (·.map (·.1.name))).flatten :=
      List.mem_flatten.mpr ⟨cs.map (·.1.name), List.mem_map_of_mem hcs, List.mem_map_of_mem hx⟩
    rw [hctorsAsMapNames] at hxn
    obtain ⟨ns, hns, hxn'⟩ := List.mem_flatten.mp hxn
    obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hns
    obtain ⟨c', hc', hc'n⟩ := List.mem_map.mp hxn'
    have hms : mc.1 ∈ p₀.members := by
      have h1 := (List.of_mem_zip hmc).1
      rwa [hpMembersP, ← hpMembers] at h1
    obtain ⟨c₀, hc₀, hc₀n⟩ := blockParts?_ctor_mem hparts mc.1 hms c' hc'
    have hna := hnames c₀ hc₀
    rw [← hc'n, ← hc₀n]; exact hna
  have hctorsAsNt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T :=
    fun cs hcs x hx => ne_projTableName_of_nonAuxKey (hctorsAsNonAux cs hcs x hx)
  obtain ⟨hext₂, hef₂, hlf₂, hgood₂⟩ :=
    tableKeyed_lift_consBlockCtors hef₁ hlf₁ hgood₁ heta₁ hctorsAsNd hctorsAsFresh
      hctorsAsNt hctorsAsWf (hyps.hnewLoads₂ p₀ p₁ cvTas ctorsAs sortsssT T_formers hparts hT_formers hInd hCtors hctorAligned hef₁ hlf₁)
  set cS₂ := liftScopedCtx cS₁ env_ctors
  -- Stage 3: Positivity, classes, `nestSeeds`, `memberFree`
  -- (`BlockPeerMeta` discharged via `Stage3PosGlue.blockPeerMeta_of_blockIndsRunJ`!)
  obtain ⟨rcP, blockP, paramsV, blockLevelV, entriesP, membersP, nlP_sv, npP_sv, hAux, hAux',
    rc0, motiveKeys, nMin, pvs, bodyRec, haux, hheadRec, hrpRec, hopenRec, hmot, hmin, hrecConcl,
    hlenK, hprefK, hsuffK, hwhnfFree,
    hprojUnique, hctxData⟩ :=
    hyps.hstage3 p₀ p₁ cvTas ctorsAs sortsssT T_formers hparts hT_formers hInd hCtors hef₁ hlf₁
  have hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false :=
    fun cs hcs c hc => (hctorsAsWf cs hcs c hc).1
  have hctxData_full : ∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
      blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
      BlockPeerMeta cS₁ ctx b₀ ∧
      PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
      (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
        rulesJ.whnf env₁ d_circ e_raw w_raw →
        exprMentionsAny ctx.names e_raw = false →
        PosRel ctx d_circ dep e_raw e_nest →
        ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
          PosRel ctx d_circ dep w_raw w_nest) ∧
      (∀ k ∈ motiveKeys,
        ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
      (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
        ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
      (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
        (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
        ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
          { classKeyCanon ctx.params k with ds := ds' }) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        ∃ e args h h', UniformOccsTrace membersP nlP_sv npP_sv (.field 0) args e h h' ∧
          c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
          (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
          (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        LevelParam.nodup c.1.levelParams = true ∧
        ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
          ∃ _ : PosFieldsTrace calls rcP blocks types tyV h h',
            (∀ h₀, Heap.Extends h h₀ →
              RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
            (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
              ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
              v₂ ≠ .field 0 →
              NoLetHeap h₂ wv) ∧
            nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
              (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
            (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
            (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
            Core.RCRep cS₁.t cS₁.lim h rcP ∧
            Core.TypesRep cS₁.κ Γ h d_circ types ∧
            Core.GhostScoped Γ d_circ ∧
            Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
            PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
            crest.stripPis c.2 = some (bs, body) ∧
            ∀ fuel ks nds cur,
              FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                c.2 0 crest ks nds cur →
              (((List.range c.2).any fun i =>
                ks.getD i .ordinary != .ordinary &&
                structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
              nestResHead cur = true ∧
              cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
      (∀ (rootFuel : Expr .anon → Nat)
          (outss : List (List (List NestFieldKind × Expr .anon))),
        ctorsAs.length = outss.length →
        (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
          ctorsAs[m]? = some cs → outss[m]? = some os →
          CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
            (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
        ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
          ctorsAs[m]? = some cs →
          ∀ (os : List (List NestFieldKind × Expr .anon)),
            outss[m]? = some os →
            ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
            ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
              o.2.allLevelParamsDefined ctx.lps = true ∧
              ∃ xq : List (Expr .anon) × Expr .anon,
                openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                ∀ j < c.2, ∃ fv ty u,
                  xq.1[j]? = some fv ∧
                  (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                  (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                  ((Level.isEquiv ctx.sort .zero == some true) = false →
                    ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
      (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
        checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
        ∀ M ∈ Ms, M.member = none →
          let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
          ∃ cvC capsC ty sL F,
            ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
            s.1.lvls.length = cvC.levelParams.length ∧
            (cvC.type.stripPis s.1.ds.length).isSome = true ∧
            instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
            ty.piBinders.2 = .sort sL ∧
            ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
            (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
            ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
              [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
      (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
      (∀ x ∈ holes, x.occDeep p.memberNames = false) := by
    intro ctx holes hCtx
    have hdataMem : data.map Declared.Member.key = p₁.memberNames := by
      have h1 : p₁.members = data.map Member.shape := hpMembers
      simp [BlockShape.memberNames, h1, List.map_map, Function.comp_def, Member.shape, Member.cv]
    have hdataRaw : ∀ j (hj : j < data.length),
        (data[j]'hj).raw.params = p₁.nP ∧
        ∀ ms, p₁.members[j]? = some ms → (data[j]'hj).raw.indices = ms.nIdx := by
      intro j hj
      have hmemJ := hmemFields (data[j]'hj) (List.getElem_mem hj)
      refine ⟨hmemJ.2.trans (hnP0.symm.trans hpNP.symm), fun ms hms => ?_⟩
      have h1 : p₁.members = data.map Member.shape := hpMembers
      rw [h1, List.getElem?_map, List.getElem?_eq_getElem hj] at hms
      obtain rfl := Option.some.inj hms
      rfl
    have hsmall : ∀ ms ∈ p₁.members, p₁.nP + ms.nIdx < 18446744069414584321 := by
      intro ms hms
      have h1 : p₁.members = data.map Member.shape := hpMembers
      rw [h1] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
      have hidxP : idx < p.members.length := by rw [hpMembersP, List.length_map]; exact hidx
      obtain ⟨mem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgetM, _, _, _, hnIdxLt, _⟩ :=
        hmembersC idx hidxP
      have hmemEq : mem = data[idx]'hidx := Option.some.inj (hgetM.symm.trans (List.getElem?_eq_getElem hidx))
      rw [← hmemEq]
      have : p₁.nP = (p₀.complete p₁).nP := rfl
      omega
    have hprojRec : ∀ j < p₁.memberNames.length,
        ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (Core.iprjAddr (ixAddr b₀) j) = some cm ∧
          cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ ∧
          Ingress.ConstantTablesValid cm := by
      intro j hj
      have hjD : j < data.length := by rw [← List.length_map (f := Declared.Member.key), hdataMem]; exact hj
      obtain ⟨ind, hrecInd⟩ := hyps.hprojInd j (data[j]'hjD) (List.getElem?_eq_getElem hjD)
      refine ⟨memberProjection (ixAddr b₀) j (.indc ind), ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [← hyps.hstore_run.recordOf_eq_recordAt]
      exact hrecInd
    have hmemLtP₁ : p₁.memberNames.length < UInt64.size := by
      rw [← hdataMem, List.length_map]; exact hyps.hmemLt
    have hpeer : BlockPeerMeta cS₁ ctx b₀ :=
      blockPeerMeta_of_blockIndsRunJ hInd hyps.hread hyps.hstore_run hmemsNd hCtx
        hdataMem hdataRaw hsmall hprojRec hmemLtP₁ hprojUnique
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hctxData ctx holes hCtx
    refine ⟨hpeer, h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11⟩
    intro cs hcs c hc
    obtain ⟨hndC', blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body,
      htr, hbasC, hnoLetC, hnc, hinf, hsort, hrc, hty, hgs, htm, hpr, hst, ⟨hfv, htyfv, hhead⟩, hfp⟩ := h7 cs hcs c hc
    refine ⟨hndC', blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body,
      htr, hbasC, hnoLetC, hnc, hinf, hsort, hrc, hty, hgs, htm, hpr, hst, ?_⟩
    intro fuel ks nds cur hok
    obtain ⟨hcurB, hnonOrd, hargs⟩ := hfp fuel ks nds cur hok
    exact ⟨fieldOrder_guard_false_of_fieldsPosOk hok hcurB hnonOrd,
      nestResHead_of_fieldsPosOk hok hst hhead, hargs⟩
  obtain ⟨ctx, holes, rd, Ms, rootFuel, seedFuel, outss, pos, st,
    hCtx, hCls, _hMsLen, hPos, hSeeds, hMemFree, _, _⟩ :=
    positivity_and_classes_discharged (T := T) (cS := cS₁) (env := cS.env)
      hyps.htwf hef₁ hlf₁ hgood₁ hmemsNd hInd haux hheadRec hrpRec hopenRec hmot hmin hrecConcl
      hlenK hprefK hsuffK hwhnfFree hctorsNoFv hctxData_full
  -- Stage 4: Recursor generation, `StoredRecsRun`, and rule firing
  obtain ⟨rcR, blockR, recBlockR, originalsR, flatR, ownR, familyR, countR, npR, bnlR, offR,
    hStart, hEnd, cvGs, tyAs, ctorsR, formerTysC, pre, out, out',
    hrecsLen, htyAsLen, helimParam, hrecParams, hunres, hown, hrecNd, hlargeRes, hrcR,
    hstreamSlots, hnfsHyps, hbuildAfterNfs, hmajorSlots,
    hesOutLen, hout'Len, hnoK, hstoredSlots,
    houtFresh, houtNonAux⟩ :=
    hyps.hstage4 p₀ p₁ cvTas ctorsAs sortsssT ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
      hparts hT_formers hInd hformerAligned hCtors hCtx hCls hPos hSeeds hef₂ hlf₂
  -- Discharge `classesNfs` via `Stage34Glue.classesNfs_of_nestState`!
  obtain ⟨Ms', hnfs, _, _⟩ := classesNfs_of_nestState hT hnfsHyps
  obtain ⟨hctorsR, hminors, hformers, hpre, hrecTys, hrulesR⟩ := hbuildAfterNfs Ms' hnfs
  have hpMembersShape : p.toBlockShape.members = data.map Member.shape := hpMembersP
  have hpLpsShape : p.toBlockShape.lps = List.range m0.raw.lvls := hpLpsP
  have hpLargeShape : p.toBlockShape.large = (delta == 1) := by
    simp only [p, BlockParts.complete_toBlockShape, p₁, BlockShape.withSorts_large]
    exact hpLarge
  -- Disjointness `(T_ctors.union T_pos).ann env₁ 0 rcS.cvR.type = none` when `env₁ = env_ctors`
  -- discharged via `OrdinaryGlueSmall.mkCtors_union_mkPos_ann_none_of_env_eq`!
  have hlenCtorsForall : List.Forall₂ (fun m cs => cs.length = m.shape.ctors.length) data ctorsAs := by
    have hlen1 : ctorsAs.length = (p.members.zip cvTas).length := hCtors.1
    have hlenZip : (p.members.zip cvTas).length = data.length := by
      rw [List.length_zip, hlenCvTas, Nat.min_self, hpMembersP, List.length_map]
    refine list_forall₂_of_getElem_e2e (by omega) (fun i hi1 hi2 => ?_)
    have hiZ : i < (p.members.zip cvTas).length := by omega
    obtain ⟨cs', _, hcs', _, hrun⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
    have hcsEq : cs' = ctorsAs[i]'hi2 := Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hi2))
    rw [← hcsEq, hrun.1]
    have hmsEq : ((p.members.zip cvTas)[i]'hiZ).1 = (data[i]'hi1).shape := by
      simp only [List.getElem_zip]
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem, hpMembersP, List.getElem?_map, List.getElem?_eq_getElem hi1]; rfl)
    rw [hmsEq]
  have hStoreC : Ix.Kernel.Open.StoreInv env_ctors :=
    (blockRoute_storeInv_ctors judgeFrames_rulesJ hStore₀ hctorsNd hmemsNd hInd rfl hCtors).1
  have hThmC : Ix.Kernel.ThmLevels env_ctors :=
    thmLevels_consBlockCtors (thmLevels_consBlockInds hThm₀)
  have hArC : Ix.Kernel.StoreAr env_ctors := by
    have hndCFlat : ((p.members.map (·.ctors.map (·.1.name))).flatten).Nodup := by
      have h1 : (p₀.allCtors.map (·.1.name)) =
          (p.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
        simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def, p, p₁,
          BlockShape.withSorts_members]
      rwa [← h1]
    exact (storeArR_consBlockCtors (storeArR_consBlockInds hAr₀ hmemsNd hInd) hndCFlat
      hCtors hlenCvTas).toStoreAr
  have hstreamSlotsT : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (slotAddr : ByteAddr),
        rcS.cvR.levelParams.length < 4294967296 ∧
        env_ctors.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann env_ctors 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve env_ctors = true ∧
        (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
        ScopedRecSlotFacts calls rcR blockR recBlockR originalsR flatR ownR familyR countR npR bnlR offR
            j slotAddr hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, npR, ni, countR, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rcR blockR recBlockR originalsR familyR ptr countR npR bnlR offR
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (rcS.cvR.levelParams.length : F) ∧
            ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j rcS tyA hrcS htyA
    obtain ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8, hann, h9, h10, h11, h12⟩ :=
      hstreamSlots j rcS tyA hrcS htyA
    have hdisj : env₁ = env_ctors → (T_ctors.union T_pos).ann env₁ 0 rcS.cvR.type = none :=
      fun heq => mkCtors_union_mkPos_ann_none_of_env_eq hlenCtorsForall heq rcS.cvR.type
    exact ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8,
      composeStageOracles_ann_env_ctors_recs hne02 hdisj hann, h9, h10, h11, h12⟩
  have hRec : checkBlockRec (oracleOps T) env_ctors p
      (blockNestedBit p.toBlockShape (outss.map (·.map (·.1))))
      ctx.params st.ctorNfs.toList rd Ms (Declared.block data es) cvTas = .ok out :=
    checkBlockRec_of_scopedRecSlots hT hyps.hread hyps.helim hpMembersShape hrecsLen htyAsLen
      hpLpsShape hpLargeShape helimParam hyps.hdelta hrecParams hunres hown hrecNd hlargeRes
      hStoreC hThmC hArC hrcR hef₂ hlf₂ hgood₂ hstreamSlotsT hnfs hctorsR hminors hformers hpre hrecTys hrulesR
      (fun j entry hentry => hmajorSlots j entry (Or.inl hentry))
  have hStored : StoredRecsRun env_ctors.find? p.toBlockShape rd
      (Declared.block data es) out out' :=
    storedRecsRun_of_member_ruleK_false hesOutLen hout'Len hnoK (fun j e g x he hg hx =>
      let ⟨h1, h2, _, _, h3, h4, h5⟩ := hstoredSlots j e g x he hg hx
      ⟨h1, h2, h3, h4, h5⟩)
  obtain ⟨_, _, _, _, _, _, hout'MapNames, hout'At⟩ := hStored.inv
  have hFire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules env_ctors.find? (·.constsResolve env_ctors) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert := by
    have hrecTysRun := classRecTysOk_run hrecTys
    have hrulesRun := classRecsRulesOk_run hrulesR
    intro j entry hentry
    obtain ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
      hbound, hrP_eq, hmI_eq, hrepPos, hmaj, hmemB, hauxB⟩ := hmajorSlots j entry (Or.inr hentry)
    have hEntryPerm : entry.1.levelParams.Perm (List.range entry.1.levelParams.length) := by
      have hjOut' : j < out'.length := (List.getElem?_eq_some_iff.mp hentry).1
      have hjOut : j < out.length := hout'Len ▸ hjOut'
      have hjR : j < p.toBlockShape.recs.length := by
        rw [hrecsLen, hesOutLen]; exact hjOut
      obtain ⟨c0, cvG, hc0, hG0, ⟨T0⟩⟩ := hrecTysRun.2 j _ (List.getElem?_eq_getElem hjR)
      obtain ⟨rhss0, ho0, _⟩ := hrulesRun.2 j cvG c0 hG0 hc0
      obtain ⟨_, x', _, hx', _, _, hlpX, _, _, _⟩ := hout'At j _ ho0
      obtain rfl : entry = x' := Option.some.inj (hentry.symm.trans hx')
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcvEq⟩ := classConstOk_inv T0.hcv
      have hlpEq : cvG.levelParams = p.toBlockShape.recs[j].cvR.levelParams := by
        simpa using congrArg ConstantVal.levelParams hcvEq
      rw [hlpX, hlpEq, hrecParams _ (List.getElem_mem hjR)]
      exact recLps_perm_range (delta == 1) m0.raw.lvls
    exact tgtStoredRules_fire_ne_inert_of_scopedMajor hef₂ hlf₂ hgood₂ hbound hEntryPerm hrP_eq hmI_eq
      hrepPos hmaj hmemB hauxB
  -- Stage 5: Projection tables (`checkBlockTables`) directly via `ExtractRecsAndTables.checkBlockTables_of_ordinary`
  set env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p.toBlockShape 0 out' env_ctors
  have hout'Fresh : ∀ o ∈ out', env_ctors.find? o.1.name = none := by
    intro o ho
    have hmem : o.1.name ∈ out.map (·.1.name) := by
      rw [← hout'MapNames]; exact List.mem_map_of_mem ho
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    rw [← hgn]; exact houtFresh g hg
  have hout'NonAux : ∀ o ∈ out', Decl.NonAuxKey o.1.name := by
    intro o ho
    have hmem : o.1.name ∈ out.map (·.1.name) := by
      rw [← hout'MapNames]; exact List.mem_map_of_mem ho
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    rw [← hgn]; exact houtNonAux g hg
  have hout'Nt : ∀ o ∈ out', ∀ T : Key .anon, o.1.name ≠ projTableName T :=
    fun o ho => ne_projTableName_of_nonAuxKey (hout'NonAux o ho)
  have hext₃ : EnvExt env_ctors env_recs :=
    envExt_consBlockRecsT_of_fresh hout'Fresh hout'Nt
  have hfreshAux_env₃ : ∀ m ∈ data,
      (∀ j, env_recs.find? (projFnName m.key j) = none) ∧
      env_recs.find? (projTableName m.key) = none := by
    intro m hm
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna : Decl.NonAuxKey m.key := hnames _ hciMem
    have hfr : cS.env.find? m.key = none := hfresh m hm
    exact ⟨fun j => auxKey_fresh_of_auxRootSynced hyps.hauxSynced hcvTasNonAux hctorsAsNonAux
        hout'NonAux hna hfr (.projFn j),
      auxKey_fresh_of_auxRootSynced hyps.hauxSynced hcvTasNonAux hctorsAsNonAux
        hout'NonAux hna hfr .projTable⟩
  have hlenCtorsAs := hCtors.1
  have hlenSortsss := hCtors.2.1
  have hlenZip : (p.members.zip cvTas).length = p.members.length := by
    rw [List.length_zip, hlenCvTas, Nat.min_self]
  rw [hlenZip] at hlenCtorsAs hlenSortsss
  have hlenMemberSorts : p.memberSorts.length = p.members.length := by
    simp only [p, BlockParts.complete_toBlockShape, p₁,
      BlockShape.withSorts_memberSorts, BlockShape.withSorts_members]
    rw [hpMembers]
    simp [cvsRest, hrestOk.length_eq]
  have hmemEq_entries :
      (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        data.map Member.key := by
    have hlenRhs : (ctorsAs.zip (sortsssT.zip p.memberSorts)).length = p.members.length := by
      simp [hlenCtorsAs, hlenSortsss, hlenMemberSorts]
    have hfst := zip_map_fst_e2e hlenRhs.symm
    have hmap : (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        ((p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map Prod.fst).map (·.cvT.name) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfst, hpMembersP]
    simp [List.map_map, Function.comp_def, Member.shape, Member.cv]
  have hctorsLps_p : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, c.1.levelParams = p.lps := by
    intro ms hms c hc
    have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
    have hms0 : ms ∈ p₀.members := by
      simpa [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members] using hms
    have hmemAll : c ∈ p₀.toBlockShape.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map_of_mem hms0, hc⟩
    have hlpsP : p.lps = p₀.lps := rfl
    rw [hlpsP]
    exact (hshapeOk.2.2.2.2.2.1 c hmemAll).1
  obtain ⟨env₂, hTables⟩ :=
    checkBlockTables_of_ordinary (p := p.toBlockShape) (env := env_recs)
      (entries := p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts)))
      (by rw [hmemEq_entries]; exact hmemNd)
      (fun e he => by
        have hmem : e.1.cvT.name ∈ data.map Member.key := by
          rw [← hmemEq_entries]; exact List.mem_map_of_mem he
        obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hmem
        rw [← hmk]
        exact hfreshAux_env₃ m hm)
      (fun ms cA sorts s hmemE _hnIdx0 => by
        obtain ⟨idx, hidxE, hgetE⟩ := List.mem_iff_getElem.mp hmemE
        have hidxM : idx < p.members.length := by
          simp only [List.length_zip] at hidxE; omega
        have hidxC : idx < ctorsAs.length := by omega
        have hmsEq : p.members[idx]'hidxM = ms := by
          have h1 := congrArg Prod.fst hgetE
          simpa using h1
        have hcsEq : ctorsAs[idx]'hidxC = [cA] := by
          have h1 := congrArg (fun x => x.2.1) hgetE
          simpa using h1
        have hcAMem : cA ∈ ctorsAs[idx]'hidxC := by rw [hcsEq]; exact List.mem_cons_self
        have hcsMem : ctorsAs[idx]'hidxC ∈ ctorsAs := List.getElem_mem hidxC
        obtain ⟨hcvWf_fv, hcvWf_lp, hcvWf_res, hcvWf_bd⟩ := hctorsAsWf _ hcsMem cA hcAMem
        have hiZ : idx < (p.members.zip cvTas).length := by rw [List.length_zip]; omega
        obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hiZ)
        have hcs'Eq : cs' = [cA] :=
          Option.some.inj (hcs'.symm.trans ((List.getElem?_eq_getElem hidxC).trans (by rw [hcsEq])))
        subst hcs'Eq
        have hmsCtLen : ms.ctors.length = 1 := by
          have h1 := hdeclC.1
          simp only [List.getElem_zip, hmsEq] at h1
          exact h1.symm
        obtain ⟨c0, hc0Eq⟩ : ∃ c0, ms.ctors = [c0] := by
          cases h : ms.ctors with
          | nil => simp [h] at hmsCtLen
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp [h] at hmsCtLen
        have hc0At : ((p.members.zip cvTas)[idx]'hiZ).1.ctors[0]? = some c0 := by
          simp [List.getElem_zip, hmsEq, hc0Eq]
        obtain ⟨hnF_eq, _, _, hrun⟩ := hdeclC.2.2 0 c0 cA hc0At rfl
        have hcALps : cA.1.levelParams = p.lps :=
          (constantValCheckJ_props_e2e hrun.1).2.1.trans
            (hctorsLps_p ms (hmsEq ▸ List.getElem_mem hidxM) c0 (by rw [hc0Eq]; exact List.mem_cons_self))
        obtain ⟨cbs, cbody, hst, _⟩ := hrun.2.1
        have hstripSome : (cA.1.type.stripPis (p.nP + cA.2)).isSome = true := by
          rw [hnF_eq, hst]; rfl
        have hcvIdx : idx < cvTas.length := hlenCvTas.symm ▸ hidxM
        have hnameEq : (cvTas[idx]'hcvIdx).name = ms.cvT.name := by
          have h1 := congrArg (fun l => l[idx]?) hcvTasNames
          have hidx0 : idx < p₀.members.length := by
            have : p.members.length = p₀.members.length :=
              congrArg List.length (hpMembersP.trans hpMembers.symm)
            omega
          simp only [List.getElem?_map, List.getElem?_eq_getElem hcvIdx,
            BlockShape.memberNames, List.getElem?_eq_getElem hidx0, Option.map_some,
            Option.some.injEq] at h1
          have hms0 : p₀.members[idx]'hidx0 = ms := by
            rw [← hmsEq]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem hidx0, ← List.getElem?_eq_getElem hidxM,
                hpMembers, hpMembersP])
          rw [h1, hms0]
        have hci : env₁.find? ms.cvT.name =
            some (.indInfo (cvTas[idx]'hcvIdx) (blockCapsAt p₁ (0 + idx) isRec)) := by
          rw [← hnameEq]
          exact consBlockInds_find?_at (p₁ := p₁) (isRec := isRec) (i := 0) (env := cS.env)
            hcvTasNd (List.getElem?_eq_getElem hcvIdx)
        exact ⟨hstripSome, hcvWf_fv, hcALps ▸ hcvWf_lp,
          constsResolve_of_envExt_e2e (hext₂.trans hext₃) _ hcvWf_res, hcvWf_bd,
          Option.isSome_iff_exists.mpr ⟨_, (hext₂.trans hext₃).find hci⟩⟩)
  -- Per-member former `ConstantValCheckJ` and recursor rule-header fidelity witnesses
  have hcvCheckAll : List.Forall₂ (fun m cvTa => ConstantValCheckJ rulesJ cS.env m.cvT cvTa)
      p₀.members cvTas := by
    have hmemCons : p₀.members = m0.shape :: dataRest.map Member.shape := by
      simpa [data, List.map_cons] using hpMembers
    rw [hmemCons]
    have hcvCheckOfCore : ∀ {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level},
        FormerCore cS.env p₀.nP ms tyA s →
        ConstantValCheckJ rulesJ cS.env ms.cvT { ms.cvT with type := tyA } := by
      intro ms tyA s hc
      obtain ⟨bs', hst'⟩ := hc.stripPis_ann
      have hsp : isSortOrPi tyA = true := isSortOrPi_of_stripPis_sort hst'
      obtain ⟨stype, hinf⟩ := hc.typed
      obtain ⟨u₀, rfl⟩ := Infer.sort_of_sortOrPi hinf hsp
      exact ⟨tyA, ⟨by simp [hc.fresh], hc.notReserved, hc.notProjFn, hc.lpsNodup,
        hc.bounded, hc.noFvar, hc.ann, hc.lpsAnn, hc.constsResolve,
        .sort u₀, u₀, hinf, Red.refl⟩, rfl⟩
    refine List.Forall₂.cons (hcvCheckOfCore h0Ok) ?_
    have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
    refine list_forall₂_of_getElem_e2e (by simp [cvsRest, List.length_zipWith, hlenR]) fun i hi1 hi2 => ?_
    have hiA : i < annsRest.length := by omega
    have hfi := list_forall₂_getElem_e2e hrestOk i hi1 hiA
    simpa [cvsRest] using hcvCheckOfCore hfi
  have hrecHeaders : ∀ (j : Nat) (e : Eliminator)
      (x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out'[j]? = some x →
        e.rules.length = x.2.1.ctors.length ∧
        ∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
          e.rules[k]? = some r → x.2.1.ctors[k]? = some ct →
            r.ctor = ct.1.name ∧ r.nfields = ct.2 := by
    intro j e x he hx
    have hjOut' : j < out'.length := (List.getElem?_eq_some_iff.mp hx).1
    have hjOut : j < out.length := hout'Len ▸ hjOut'
    obtain ⟨_, _, hlenCt, hhdr, hMx, _, _⟩ :=
      hstoredSlots j e (out[j]'hjOut) x he (List.getElem?_eq_getElem hjOut) hx
    rw [hMx]
    exact ⟨hlenCt, hhdr⟩
  -- Final assembly
  have hparts' : blockParts? p₀.nP (Declared.block data es) = some p₀ := by
    rw [hpNP]; exact hparts
  let kinds : List (List (List NestFieldKind)) := outss.map (fun os => os.map (fun o => o.1))
  let nfs : List (List (Expr .anon)) := outss.map (fun os => os.map (fun o => o.2))
  have hPos' : checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find?
      p cvTas ctorsAs = .ok (kinds, nfs, pos) := hPos
  have hRec' : checkBlockRec (oracleOps T) (consBlockCtors p.nP ctorsAs env₁) p
      (blockNestedBit p.toBlockShape kinds) ctx.params st.ctorNfs.toList rd Ms
      (Declared.block data es) cvTas = .ok out := hRec
  have hMemFree' : Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok := hMemFree
  exact ⟨p₀, env₂, hparts, ⟨p₀, hparts', hctorsNd, hmemsNd, oracleOps T, opsJudged_oracleOps hT,
    semanticEqLvl, semanticEqLvl_sound, rootFuel, seedFuel, isRec, env₁, cvTas, p₁, p,
    ctorsAs, sortsssT, ctx, holes, rd, Ms, kinds, nfs,
    pos, st, isorts, out, out', hInd, hcvCheckAll, rfl, hCtors, hCtx, hCls, hPos', hSeeds,
    rfl, hIdxSortsT, hRec', hStored, hrecHeaders, hFire, hTables, hMemFree'⟩⟩

/-- Model-free end-to-end ordinary-record family step producing `BlockRouteJ rulesJ` from
`StoreInv`, `UniformEtaExtra`, `ThmLevels`, and `StoreArR` without any set-theory model parameter. -/
theorem ordinaryFamilyStep_endToEnd_blockRoute
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hStore₀ : Ix.Kernel.Open.StoreInv cS.env)
    (hex : UniformEtaExtra cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (hyps : OrdinaryEndToEndHyps cS calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC annPinR) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJ rulesJ cS.env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ := by
  obtain ⟨p₀, env₂, hparts, hroute⟩ :=
    ordinaryFamilyStep_endToEnd_blockRouteWithFidelity hStore₀ hex hThm₀ hAr₀ hyps
  exact ⟨p₀, env₂, hparts, hroute.toBlockRouteJ⟩

/-- Lifts `ordinaryFamilyStep_endToEnd_blockRoute` through `Decl.Uniform.Inv V`. -/
theorem ordinaryFamilyStep_endToEnd {V : Type _} [SetTheory V]
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V cS.env)
    (hex : UniformEtaExtra cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (hyps : OrdinaryEndToEndHyps cS calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC annPinR) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJ rulesJ cS.env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ ∧
      IxVM.Refinement.Decl.Uniform.Inv V env₂ ∧
      IxVM.Consistency.claimedEnv env₂ = env₂ ∧
      (∀ k, ¬ HasModel env₂ k) := by
  obtain ⟨p₀, env₂, hparts, route⟩ :=
    ordinaryFamilyStep_endToEnd_blockRoute inv.store hex hThm₀ hAr₀ hyps
  have hnames : ∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock hyps.hread
  have hunpinned : basisPinHit (Declared.block (m0 :: dataRest) es) = none :=
    basisPinHit_of_readsBlock hyps.hread
  have inv' : IxVM.Refinement.Decl.Uniform.Inv V env₂ := inv.install hnames hunpinned route
  exact ⟨p₀, env₂, hparts, route, inv', inv'.clean.claimed, inv'.clean.noModel⟩

#guard_kernel_axioms IxVM_A.Ordinary.etaStable_consBlockCtors_sameEnv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStep_endToEnd_blockRoute [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStep_endToEnd [propext, Classical.choice, Quot.sound]

/-! ## Section 3: Instantiating `UniformFamilyStep` and `UniformFamilyStepBridge` -/

/-- Narrow end-to-end family-step bridge connecting a modeled family `(A, c, rb, crb)` directly to
`ordinaryFamilyStep_endToEnd` (which calls `OrdinaryBlockStep.uniformInv_of_stages` with
`Stage34Glue.checkStoredRecs_of_member_ruleK_false`) and `OrdinaryGlueSmall.blockRouteJ_family_decomp`
+ `OrdinaryGlueSmall.vacuous_family_new`. -/
structure UniformFamilyEndToEndBridge (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop where
  step : ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    ∃ (cS : ScopedCtx) (_ : cS.TableKeyed)
      (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator)
      (delta : Nat)
      (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
      (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
      (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)),
      cS.env = env ∧
      OrdinaryEndToEndHyps cS calls b₀ bRec ptrBlk m0 dataRest es delta
        annPinC infPinC srtPinC annPinR ∧
      ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀) ∧
      (∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
        ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x) ∧
      (∀ (p₀ : BlockParts .anon) (env₂ : Env .anon),
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        BlockRouteJWithFidelity env (m0 :: dataRest) es p₀.nP env₂ →
        ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
          ∃ ci, env₂.find? ci₀.name = some ci ∧ StoredAs ci ci₀)

/-- **Discharges `UniformFamilyStep.{u}` directly** from `UniformFamilyEndToEndBridge`,
combining `ordinaryFamilyStep_endToEnd` with `OrdinaryGlueSmall.blockRouteJ_family_decomp` and
`OrdinaryGlueSmall.vacuous_family_new`. -/
theorem uniformFamilyStep_of_endToEnd {calls : List (Call F)} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hB : UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb) :
    UniformFamilyStep.{u} t envT E₀ A c rb crb := by
  intro env hext hinv hrefs hfreshA hfreshRb
  obtain ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta,
    annPinC, infPinC, srtPinC, annPinR,
    henvEq, hyps, hblockNd, hblockReads, hblockNames, hstored⟩ :=
    hB.step env hext hinv hrefs hfreshA hfreshRb
  have hnames : ∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock hyps.hread
  have hunpin : basisPinHit (Declared.block (m0 :: dataRest) es) = none :=
    basisPinHit_of_readsBlock hyps.hread
  have hStore₀ : Ix.Kernel.Open.StoreInv cS.env := by rw [henvEq]; exact hinv.storeInv.store
  have hex₀ : UniformEtaExtra cS.env := by rw [henvEq]; exact hinv.etaExtra
  have hlv₀ : Ix.Kernel.ThmLevels cS.env ∧ Ix.Kernel.Model.StoreArR cS.env := by
    rw [henvEq]; exact hinv.lvClauses
  obtain ⟨p₀, env₂, hparts, hrouteF⟩ :=
    @ordinaryFamilyStep_endToEnd_blockRouteWithFidelity cS hTK calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC annPinR hStore₀ hex₀ hlv₀.1 hlv₀.2 hyps
  rw [henvEq] at hrouteF
  have hroute := hrouteF.toBlockRouteJ
  obtain ⟨new, rfl, hndNew, hfreshNew, hreads, hciNames⟩ :=
    blockRouteJ_family_decomp hroute hfreshA hfreshRb hblockReads hblockNames
      (hstored p₀ env₂ hparts hrouteF)
  exact ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_blockRoute hinv hnames hunpin hroute hndNew hfreshNew, hreads, hciNames⟩

/-- **Instantiates `OrdinaryTypingDischarge.UniformFamilyStepBridge`** using
`OrdinaryGlueSmall.blockRouteJ_family_decomp` and `OrdinaryGlueSmall.vacuous_family_new`
(discharging both the non-vacuous list-append decomposition and the vacuous branch
unconditionally!). -/
theorem uniformFamilyStepBridge_of_residual {calls : List (Call F)} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hstep : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
          ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
      ∃ (cS : ScopedCtx) (_ : cS.TableKeyed)
        (b₀ bRec : ByteAddr) (ptrBlk : SV)
        (m0 : Member) (dataRest : List Member) (es : List Eliminator)
        (delta : Nat) (T_ctors T_pos T_recs : OracleTables),
        cS.env = env ∧
        OrdinaryStepResidual cS calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs ∧
        ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup ∧
        (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
          ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀) ∧
        (∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
          ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x) ∧
        (∀ (p₀ : BlockParts .anon) (env₂ : Env .anon),
          blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
          BlockRouteJ rulesJ env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ →
          ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
            ∃ ci, env₂.find? ci₀.name = some ci ∧ StoredAs ci ci₀)) :
    UniformFamilyStepBridge.{u} calls t envT E₀ A c rb crb where
  step env hext hinv hrefs hfreshA hfreshRb := by
    obtain ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta, T_ctors, T_pos, T_recs,
      henvEq, hres, hblockNd, hblockReads, hblockNames, hstored⟩ :=
      hstep env hext hinv hrefs hfreshA hfreshRb
    have hnames : ∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name :=
      nonAuxKey_of_readsBlock hres.hread
    have hunpin : basisPinHit (Declared.block (m0 :: dataRest) es) = none :=
      basisPinHit_of_readsBlock hres.hread
    exact ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta, T_ctors, T_pos, T_recs,
      henvEq, hres, hnames, hunpin,
      fun p₀ env₂ hparts hroute =>
        blockRouteJ_family_decomp hroute hfreshA hfreshRb hblockReads hblockNames
          (hstored p₀ env₂ hparts hroute),
      vacuous_family_new hinv.etaExtra hinv.auxSynced hblockNd hnames
        (declaredBlock_ctorLpsNodup (m0 :: dataRest) es) hfreshA hfreshRb hblockReads hblockNames⟩

#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyStep_of_endToEnd [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyStepBridge_of_residual [propext, Classical.choice, Quot.sound]

/-! ## Section 4: Top-level end-to-end `CircuitComposed` theorem -/

/-- **End-to-end typing steps (`OrdinaryTypingSteps.{u} calls`)**: assembles
`ordinaryFamGraph_of_ordinaryTop`, `uniformUnitStep_of_plainKinds`,
`uniformFamilyStep_of_endToEnd` (calling `OrdinaryBlockStep.uniformInv_of_stages` with
`Stage34Glue.checkStoredRecs_of_member_ruleK_false`), and
`uniformTwinStep_of_scopedTwinRecSlots`. -/
theorem ordinaryTypingSteps_endToEnd {calls : List (Call F)}
    (IsTwinOf : _root_.Address → RoleTable → Ixon.Env → Option Nat → (_root_.Address → Prop) →
      Env .anon → _root_.Address → _root_.Address → Prop)
    (hFamBridge : ∀ b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        OrdinaryFamBridge calls b t envT E₀ lim Top (IsTwinOf b t E₀ lim Top envT))
    (hPlain : ∀ b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf b t E₀ lim Top envT)
        PlainKindSteps.{u} t envT E₀ Top fam twin)
    (hFamStep : ∀ b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
          UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb)
    (hTwinStep : ∀ b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf b t E₀ lim Top envT)
        ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
          UniformTwinStepBridge.{u} calls t envT E₀ A c rb crb)
    (hTwinStored : ∀ b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf b t E₀ lim Top envT)
        ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = none →
          UniformUnitStep.{u} t envT E₀ A c) :
    OrdinaryTypingSteps.{u} calls := by
  intro b t seeds E₀ lim Top rank hOrd hG R envT hS
  let hB := hFamBridge b t seeds E₀ lim Top rank hOrd hG R envT hS
  obtain ⟨rank', hG', hFG⟩ := ordinaryFamGraph_of_ordinaryTop hOrd hG hB
  refine ⟨rank', ordinaryFam calls b t envT E₀ lim Top,
    ordinaryTwin E₀ Top (ordinaryFam calls b t envT E₀ lim Top) (IsTwinOf b t E₀ lim Top envT),
    hG', hFG, ?_, ?_, ?_, ?_⟩
  · intro A c hT hU hc hlog hkind hfa htw
    exact uniformUnitStep_of_plainKinds (hPlain b t seeds E₀ lim Top rank hOrd hG R envT hS)
      hT hU hc hlog hkind hfa htw
  · intro A c rb crb rs hT hc hlog hkind hfa hR
    exact uniformFamilyStep_of_endToEnd
      (hFamStep b t seeds E₀ lim Top rank hOrd hG R envT hS A c rb crb rs hT hc hlog hkind hfa hR)
  · intro A c B rb crb hT hc hlog htw hfb hcrb
    exact uniformTwinStep_of_scopedTwinRecSlots
      (hTwinStep b t seeds E₀ lim Top rank hOrd hG R envT hS A c B rb crb hT hc hlog htw hfb hcrb)
  · intro A c B hT hc hlog htw hfb
    exact hTwinStored b t seeds E₀ lim Top rank hOrd hG R envT hS A c B hT hc hlog htw hfb

/-- Group-closure step obligations expressed directly in terms of `OrdinaryGroupGraph`,
`PlainKindSteps`, `UniformFamilyEndToEndBridge`, `UniformTwinStepBridge`,
`OrdinaryOpRoleStep`, and `OrdinaryAxiomRoleStep`. -/
structure OrdinaryGroupEndToEndObligations (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (Rs : Nat → Ixon.Env) (g : Nat)
    (recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))))
    (env : Env .anon) : Prop where
  graph : ∃ (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address),
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    OrdinaryGroupGraph t env E₀ R R' R₁ g rank fam twin ∧
    (∀ A c, GroupNew R R₁ A → Unclaimed fam A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = none → twin A = none →
      UniformUnitStep.{u} t env E₀ A c) ∧
    (∀ A c rb crb rs, GroupNew R R₁ A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyEndToEndBridge.{u} calls t env E₀ A c rb crb ∧
      (∀ (env' : Env .anon) (new : List (ConstantInfo .anon)),
        (new.map (·.name)).Nodup →
        (∀ ci ∈ new, env'.find? ci.name = none) →
        UniformEnvInv.{u} t ⟨new ++ env'.consts⟩ →
        (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) →
        ∃ (ms rs' : Array Ixon.MutConst) (es : List Binding.FamilyFlat.FlatEntry) (off : Nat),
          Binding.FamilyOf.FamilyOfBlock R₁ A c ms rb crb rs'
            (es.map Binding.FamilyFlat.FlatEntry.addr) ∧
          Binding.FamilyFlat.RecordFlat t R₁ rb crb rs' es ∧
          Binding.FamilyFlat.BlockDerivedFlat t R₁ A off es ∧
          Binding.FamilyRecon.RFormS t R₁ A rb ∧
          StoredOrdinaryFamilyRecs t R₁ ⟨new ++ env'.consts⟩ A c rb crb)) ∧
    (∀ A c B rb crb, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStepBridge.{u} calls t env E₀ A c rb crb) ∧
    (∀ A c B, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = none →
      UniformUnitStep.{u} t env E₀ A c)
  opRoleStep : ∀ env₁ r a, roleGroup g = [r] → r ∈ ordinaryOpRoles → t.addressOf? r = some a →
    GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a →
    OrdinaryOpRoleStep.{u} calls bAddr t E₀ g (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1)))
      (Rs (g + 1)) env₁ r a
  axiomRoleStep : ∀ env₁ r a, roleGroup g = [r] → r ∈ standardAxioms → t.addressOf? r = some a →
    GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a →
    OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1)))
      (Rs (g + 1)) env₁ r a

/-- **Top-level end-to-end `CircuitComposed.{u}` theorem**: specializes
`OrdinaryGroupSteps.ordinary_circuitComposed_of_steps` + `ordinaryTypingSteps_endToEnd` +
`uniformFamilyStep_of_endToEnd` + `uniformTwinStep_of_scopedTwinRecSlots`, leaving ONLY:
1. Binding-group graph/plain/family/twin/role obligations (`OrdinaryGroupEndToEndObligations`);
2. Typing-half graph/plain/family/twin obligations (`OrdinaryFamBridge`, `PlainKindSteps`,
   `UniformFamilyEndToEndBridge`, `UniformTwinStepBridge`, and already-stored twins). -/
theorem ordinary_circuitComposed_endToEnd
    (IsTwinOf : List (Call F) → _root_.Address → RoleTable → Ixon.Env → Option Nat →
      (_root_.Address → Prop) → Env .anon → _root_.Address → _root_.Address → Prop)
    (hGroup : ∀ calls bAddr t E₀ Rs, OrdinaryBindingRun' calls bAddr t E₀ Rs → AllBound t →
      ∀ g, 6 ≤ g → g < 80 →
        ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
          ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
            OrdinaryGroupEndToEndObligations.{u} calls bAddr t E₀ Rs g recs env)
    (hFamBridge : ∀ calls b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        OrdinaryFamBridge calls b t envT E₀ lim Top (IsTwinOf calls b t E₀ lim Top envT))
    (hPlain : ∀ calls b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf calls b t E₀ lim Top envT)
        PlainKindSteps.{u} t envT E₀ Top fam twin)
    (hFamStep : ∀ calls b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
          UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb)
    (hTwinStep : ∀ calls b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf calls b t E₀ lim Top envT)
        ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
          UniformTwinStepBridge.{u} calls t envT E₀ A c rb crb)
    (hTwinStored : ∀ calls b t seeds E₀ lim Top rank,
      OrdinaryTop calls b t seeds E₀ lim Top rank →
      TopGraph t E₀ seeds Top rank →
      ∀ R envT, TableShape.{u} t (fun _ => True) R envT →
        let fam := ordinaryFam calls b t envT E₀ lim Top
        let twin := ordinaryTwin E₀ Top fam (IsTwinOf calls b t E₀ lim Top envT)
        ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = none →
          UniformUnitStep.{u} t envT E₀ A c) :
    CircuitComposed.{u} :=
  ordinary_circuitComposed_of_steps
    (fun calls bAddr t E₀ Rs hrun hall g hg6 hg recs hcl env hb => by
      obtain ⟨⟨rank, fam, twin, hG, hU, hF, hTw, hTwS⟩, hOp, hAx⟩ :=
        hGroup calls bAddr t E₀ Rs hrun hall g hg6 hg recs hcl env hb
      exact
        { graph := ⟨rank, fam, twin, hG, hU,
            fun A c rb crb rs h1 h2 h3 h4 h5 h6 => by
              obtain ⟨hB, hSt⟩ := hF A c rb crb rs h1 h2 h3 h4 h5 h6
              intro env' hext' hinv' hrefs' hfrA' hfrRb'
              obtain ⟨new, hnd, hfr, hinvN, hreads, hnames⟩ :=
                uniformFamilyStep_of_endToEnd hB env' hext' hinv' hrefs' hfrA' hfrRb'
              exact ⟨new, hnd, hfr, hinvN, hreads, hnames, hSt env' new hnd hfr hinvN hreads⟩,
            fun A c B rb crb h1 h2 h3 h4 h5 h6 =>
              uniformTwinStep_of_scopedTwinRecSlots (hTw A c B rb crb h1 h2 h3 h4 h5 h6),
            hTwS⟩
          opRoleStep := hOp
          axiomRoleStep := hAx })
    (fun calls =>
      ordinaryTypingSteps_endToEnd (IsTwinOf calls) (hFamBridge calls) (hPlain calls)
        (hFamStep calls) (hTwinStep calls) (hTwinStored calls))

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTypingSteps_endToEnd [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed_endToEnd [propext, Classical.choice, Quot.sound]

/-! ## Section 5: Scoped `cS` (`noBlockProjScopedCtx`) & parameterized `T_pos` (`mkPosOraclePinned`) -/

private theorem hinfSort_mkCtors_union_pos {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    {T_pos : OracleTables}
    (hInfSort : ∀ env d e ty, infPin env d e = some ty → ∃ u, rulesJ.sort env d ty u)
    (hT_pos_inf : ∀ env d e, T_pos.inf env d e = none) :
    ∀ (env₁ : Env .anon) d e ty,
      ((mkCtorsOracle ms annPin infPin srtPin).union T_pos).inf env₁ d e = some ty →
      ∃ u, rulesJ.sort env₁ d ty u := by
  intro env₁ d e ty h
  apply hinfSort_mkCtors_union_mkPos (ms := ms) (annPin := annPin) (infPin := infPin) (srtPin := srtPin) hInfSort env₁ d e ty
  unfold OracleTables.union at h ⊢
  dsimp only at h ⊢
  rw [hT_pos_inf] at h
  exact h

private theorem mkCtors_union_pos_ann_none_of_env_eq {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    {T_pos : OracleTables}
    {nP : Nat} {ctorsAs : List (List (ConstantVal .anon × Nat))} {env₁ : Env .anon}
    (hT_pos_ann : ∀ env d e, T_pos.ann env d e = none)
    (hlen : List.Forall₂ (fun m cs => cs.length = m.shape.ctors.length) ms ctorsAs)
    (heq : env₁ = consBlockCtors nP ctorsAs env₁) (e : Expr .anon) :
    ((mkCtorsOracle ms annPin infPin srtPin).union T_pos).ann env₁ 0 e = none := by
  have h := mkCtors_union_mkPos_ann_none_of_env_eq (annPin := annPin) (infPin := infPin)
    (srtPin := srtPin) hlen heq e
  unfold OracleTables.union at h ⊢
  dsimp only at h ⊢
  rw [hT_pos_ann]
  exact h

private theorem extract_modeled_ctor_run_e2e_scoped {cS : Core.ScopedCtx}
    {b₀ : Bytes.Address} {i : F} {j nP nIdx nF : Nat}
    {Tkey : KKey} {lps : List LevelParam} {cvC cvCa : ConstantVal .anon}
    {rc : SourceValue F} {start : Heap F} {calls : List (Call F)}
    (st : ModeledCtorRun b₀ i (j : F) nP nIdx lps.length 0 rc start calls)
    (hkey : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val i)) = Tkey)
    (hlps : lps = List.range lps.length)
    (hlps_lt : lps.length < 4294967296)
    (hnPF : nP + nF < 144115188075855872)
    (hnPI : nP + nIdx < 144115188075855872)
    (hvs : ValStored cvCa cvC)
    (hlps_c : cvC.levelParams = lps)
    (hlbd : cvC.type.looseBVarsBounded 0 = true)
    (hfv : cvC.type.hasFvar = false)
    (hrawLp : cvC.type.allLevelParamsDefined cvC.levelParams = true)
    (hfresh : cS.env.find? cvC.name = none)
    (hbasis : reservedBasisNames.contains cvC.name = false)
    (hshape : cvC.name.isProjFnShape = false)
    (hv : Decl.ValRepExact cS.κ st.after st.nl st.ty cvCa)
    (hnf : st.numFields = .field (nF : F))
    (hrc : Core.RCRep cS.t cS.lim start rc)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls) :
    ModeledCtorExtracted cS.env Tkey lps nP nIdx cvC nF cvCa st.retAfter st.ty := by
  have hlps_ca : cvCa.levelParams = List.range lps.length := by
    rw [hvs.2.1, hlps_c]; exact hlps
  have hlps_ca_len : cvCa.levelParams = List.range cvCa.levelParams.length := by
    rw [hlps_ca]; simp
  have e_after_scope : Heap.Extends st.after st.scopeBefore := st.extended
  have e_scope_sort : Heap.Extends st.scopeBefore st.sortBefore := by
    have e1 := st.scopeRun.heap_extends
    rw [st.nilTypes]
    exact e1.trans (Heap.Extends.snoc _ _)
  have e_start_sort : Heap.Extends start st.sortBefore :=
    st.fromStart.trans (st.loaded.heap_extends.trans (e_after_scope.trans e_scope_sort))
  have hv_scope : Decl.ValRepExact cS.κ st.scopeBefore st.nl st.ty cvCa :=
    ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.mono e_after_scope⟩
  have htypes : Core.TypesRep cS.κ (fun _ => default) st.sortBefore 0
      (.ptr (.enum Core.kexprListEnum) st.scopeAfter.length) := by
    rw [st.nilTypes]
    exact Decl.typesRep_alloc_nil cS.κ (fun _ => default) st.scopeAfter
  have hg_sort : Core.CoreGood cS st.sortCalls := hgood.sub st.sortSubset
  obtain ⟨hchk, sty₀, u₀, _, hinf₀, hred₀, _, _⟩ :=
    Decl.constantValCheckJ_of_scoped (c := cS) (Γ := fun _ => default) hvs hv_scope
      hlbd hfv hfresh hbasis hshape hef.store (Decl.PosSortLift.of_range hlps_ca_len)
      st.scopeRun e_scope_sort (hrc.mono e_start_sort) htypes hef hlf hg_sort st.sortRun
  obtain ⟨ty', hcvRun, hcvEq⟩ := hchk
  have hty'_eq : ty' = cvCa.type := (congrArg ConstantVal.type hcvEq).symm
  subst hty'_eq
  rw [hlps_ca, Decl.posOf_range] at hinf₀
  have e_after_ret : Heap.Extends st.after st.retBefore :=
    e_after_scope.trans (e_scope_sort.trans (st.sortRun.heap_extends.trans st.sortToRet))
  have htm_ret : Decl.TmExact cS.κ 0 (fun _ => default) st.retBefore 0 cvCa.type st.ty := by
    have h0 := (hv.2.2.2 0 (fun _ => default)).mono e_after_ret
    rwa [hlps_ca, Decl.posOf_range] at h0
  have hretRun := st.retRun
  rw [hnf] at hretRun
  have hbound_ret : Bounded st.retCalls := (hgood.sub st.retSubset).bounded
  obtain ⟨hnt, cbs, es, hstrip, _, hesLen⟩ :=
    check_ctor_return_type_exact_spec hbound_ret hlps hlps_lt hnPF hnPI htm_ret
      (Bytes.repAddressRef_heapMono₂ addrTy (st.loaded.heap_extends.trans e_after_ret) st.blockRep)
      hretRun
  rw [hkey] at hstrip
  obtain ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩ :=
    Decl.ctor_openPis_residual hstrip hesLen
  exact {
    cvRun := hcvRun
    cvEq := hcvEq
    rawLp := hrawLp
    sortWitness := ⟨sty₀, u₀, hinf₀, hred₀⟩
    noTopLet := hnt
    strip := ⟨cbs, es, hstrip, hesLen⟩
    openRes := ⟨fvsP, crest, xFvs, idxArgs, hopP, hopF, hopAll, hidxLen⟩
  }

/-- Scoped Stage 2 constructor extraction under `Core.CoreGood cS calls` (no `∀ cl, cS.allowed cl`). -/
theorem blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ cS.env cS.env p.toBlockShape (p.members.zip cvTas)
        ctorsAs sortsss ∧
      CtorCanonAlignedAt cS.E (ixAddr b₀) data ctorsAs := by
  classical
  have hperMem : ∀ idx (hidx : idx < p.members.length),
      ∃ (ms : MemberShape .anon) (cvTa : ConstantVal .anon)
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level)),
        p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
    intro idx hidx
    obtain ⟨mem, cvTa, rcCtors, blockArgCtors, rCtors, startCtors, stopCtors, csCtors,
      rcGuards, blockArgGuards, membersArg, nlArg, indTy, lvl0, isUnsafe, rGuards,
      startGuards, stopGuards, csGuards,
      hmem, hcvTa, hidxLt, hkey, hnIdx, hncLt, hfresh, hbasis, hshape,
      hrcC, hbpC, hsubC, evC, hrcG, hbpG, hIndTy, hLvl0, hTaOpen, hsubG, evG⟩ :=
      hmembers idx hidx
    obtain ⟨ctorsA, hloads, hcanonMem, hnoTopLoads, hlpsC, hlbdC, hfvC, hrawLpC, hnFC⟩ :=
      modeledMemberCtorLoads_of_readsBlock ht hstore hgood.bounded hread hidxLt hmem hnP hnl hncLt
        hbpC hsubC evC
    have hkey' : cS.κ (Core.iprjAddr (ixAddr b₀) (ZMod.val (idx : F))) = mem.shape.cvT.name := by
      rwa [Ingress.val_cast_u56_ing hidxLt]
    have hruns := modeled_ctor_runs (b := b₀) (n := mem.shape.ctors.length)
      (levels := (List.range nl).length) (params := p.nP) (indices := mem.shape.nIdx)
      (i := (idx : F)) (safety := 0) hncLt (calls := calls) (rc := rcCtors) (start := startCtors)
      mem.shape.ctors.length 0 (Nat.add_zero _) (Heap.Extends.refl startCtors) hsubC hbpC
      (by simpa [List.length_range] using evC)
    have hguards := modeled_ctor_guard_runs (b := b₀) (n := mem.shape.ctors.length)
      (params := p.nP) (i := (idx : F)) hncLt (calls := calls) (rc := rcGuards)
      (members := membersArg) (nl := nlArg) (indTy := indTy) (lvl0 := lvl0)
      (isUnsafe := isUnsafe) (start := startGuards) mem.shape.ctors.length 0 (Nat.add_zero _)
      (Heap.Extends.refl startGuards) hsubG hbpG evG
    obtain ⟨tfvs₀, trest₀, hopT₀⟩ := hTaOpen
    obtain ⟨tbs₀, tbody₀, hstT₀, -⟩ := Ix.Kernel.Verify.openPisAtFvars_stripPis p.nP hopT₀
    have hperSpec : ∀ j (hj : j < mem.shape.ctors.length),
        ∃ c cvCa sorts,
          mem.shape.ctors[j]? = some c ∧
          ctorsA[j]? = some (cvCa, c.2) ∧
          CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) p.nP mem.shape.nIdx
            p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts := by
      intro j hj
      obtain ⟨st⟩ := hruns j (Nat.zero_le j) hj
      obtain ⟨c, cvCa, hc, hcA, hvs, hload⟩ := hloads.2 j hj
      have hc_mem : c ∈ mem.shape.ctors := List.mem_of_getElem? hc
      have hnF : c.2 < 72057594037927936 := hnFC c hc_mem
      obtain ⟨nl', cty', cblk', cnp', cnf', hld', hv', _, hnf'⟩ :=
        hload st.blockArg st.ptr st.before st.after st.loadCalls st.loadSubset st.blockRep st.loaded
      have htag := st.tag
      rw [hld'] at htag
      injection htag with hval; injection hval with _ _ hxs
      injection hxs with hnl_eq hxs; injection hxs with hcty_eq hxs
      injection hxs with _ hxs; injection hxs with _ hxs
      injection hxs with _ hxs; injection hxs with _ hxs
      injection hxs with hcnf_eq _
      rw [hnl_eq, hcty_eq] at hv'
      have hnf_st : st.numFields = .field (c.2 : F) := hcnf_eq.symm.trans hnf'
      have hex := extract_modeled_ctor_run_e2e_scoped st hkey' (by simp) (by simpa using hnl_lt)
        (by omega) (by omega) hvs (hlpsC c hc_mem) (hlbdC c hc_mem) (hfvC c hc_mem)
        (hrawLpC c hc_mem) (hfresh c hc_mem) (hbasis c hc_mem) (hshape c hc_mem)
        hv' hnf_st hrcC hef hlf hgood
      obtain ⟨guard⟩ := hguards j (Nat.zero_le j) hj
      obtain ⟨nlG, ctyG, _, _, _, hldG, hvG, _, _⟩ :=
        hload guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
          guard.loadSubset guard.blockRep guard.loaded
      have htagG := guard.tag
      rw [hldG] at htagG
      injection htagG with hvalG; injection hvalG with _ _ hxsG
      injection hxsG with hnlG_eq hxsG; injection hxsG with hctyG_eq _
      rw [hnlG_eq, hctyG_eq] at hvG
      have hCaClosed : cvCa.type.hasFvar = false :=
        Decl.annotates_hasFvar_false hvs.2.2 (hfvC c hc_mem)
      have hlps_ca : cvCa.levelParams = List.range nl := hvs.2.1.trans (hlpsC c hc_mem)
      obtain ⟨fvsP₀, crest₀, xFvs₀, idxArgs₀, hopP₀, hopF₀, hopAll₀, hidxLen₀⟩ := hex.openRes
      obtain ⟨cbsAll, esAll, hstripAll, _⟩ := hex.strip
      obtain ⟨cbsP, cbodyP, _, hstripP, _⟩ := stripPis_split p.nP c.2 hstripAll
      have extStartPa : Heap.Extends startGuards guard.paBefore :=
        guard.fromStart.trans (guard.loaded.heap_extends.trans guard.afterToPa)
      have htmCtyPa : Decl.TmExact cS.κ 0 (fun _ => default) guard.paBefore 0 cvCa.type guard.cty := by
        have h0 := (hvG.2.2.2 0 (fun _ => default)).mono guard.afterToPa
        rwa [hlps_ca, Decl.posOf_range] at h0
      have hgPa : Core.CoreGood cS guard.paCalls := hgood.sub guard.paSubset
      have hsharedJ : SharedStructDomsJ rulesJ cS.env fvsP₀ tfvs₀ p.nP :=
        sharedStructDomsJ_of_check_param_agreement hnP_lt (hrcG.mono extStartPa) hef hlf hgPa
          (hIndTy.mono extStartPa) htmCtyPa guard.paRun hopT₀ hopP₀ hstT₀ hstripP hCaClosed
      have extPaFu : Heap.Extends guard.paBefore guard.paAfter := guard.paRun.heap_extends
      have htmCtyFu : Decl.TmExact cS.κ 0 (fun _ => default) guard.paAfter 0 cvCa.type guard.cty :=
        htmCtyPa.mono extPaFu
      have hntFu : Decl.NoTopLetSpine (p.nP + c.2) guard.paAfter guard.cty :=
        (hnoTopLoads j hj c hc guard.blockArg guard.ptr guard.before guard.after guard.loadCalls
          guard.loadSubset guard.blockRep guard.loaded _ _ _ _ _ _ _ _ guard.tag).mono
          (guard.afterToPa.trans extPaFu)
      have hgFu : Core.CoreGood cS guard.fuCalls := hgood.sub guard.fuSubset
      obtain ⟨sorts, hfs₀⟩ := extract_field_sorts_of_declaredElim helim hmatch hex (by omega) hlveq hisProp
        hopP₀ hopF₀ hopAll₀ (hrcG.mono (extStartPa.trans extPaFu)) hef hlf hgFu
        (KernelLevels.repKLevel_heapMono₂ (extStartPa.trans extPaFu) hLvl0)
        htmCtyFu.toTm hntFu guard.fuRun
      refine ⟨c, cvCa, sorts, hc, hcA,
        CtorSpecJ.ofSameEnv hex.cvRun hex.cvEq hex.strip
          ⟨fvsP₀, crest₀, tfvs₀, trest₀, xFvs₀, idxArgs₀, hopP₀, hopT₀, Or.inr hsharedJ,
            hopF₀, hidxLen₀, hfs₀⟩⟩
    let sortss : List (List Level) :=
      (List.finRange mem.shape.ctors.length).map fun j =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hperSpec j.1 j.2)))
    have hmsAt : p.members[idx]? = some mem.shape := by
      rw [hpMembers, List.getElem?_map, hmem]; rfl
    refine ⟨mem.shape, cvTa, ctorsA, sortss, hmsAt, hcvTa, hloads.1, by simp [sortss], hcanonMem, ?_⟩
    rw [hpLps]
    intro j hj
    have hp := hperSpec j hj
    let c₀ := Classical.choose hp
    let cvCa₀ := Classical.choose (Classical.choose_spec hp)
    let sorts₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    obtain ⟨hc₀, hcA₀, hspec₀⟩ :=
      show mem.shape.ctors[j]? = some c₀ ∧
        ctorsA[j]? = some (cvCa₀, c₀.2) ∧
        CtorSpecJ cS.env cS.env mem.shape.cvT.name (List.range nl) p.nP mem.shape.nIdx
          p.resSort p.isProp p.large c₀.1 c₀.2 cvTa cvCa₀ sorts₀ from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp))
    have hsAt : sortss[j]? = some sorts₀ := by
      rw [List.getElem?_eq_getElem (by simp [sortss]; exact hj)]
      simp only [sortss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨c₀, cvCa₀, sorts₀, hc₀, hcA₀, hsAt, hspec₀⟩
  let ctorsAs : List (List (ConstantVal .anon × Nat)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2)))
  let sortsss : List (List (List Level)) :=
    (List.finRange p.members.length).map fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperMem i.1 i.2))))
  refine ⟨ctorsAs, sortsss, blockCtorsRunJ_rulesJ hlenT (by simp [ctorsAs]) (by simp [sortsss]) ?_, ?_⟩
  · intro idx hidx
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, hcvTa, hlenA, hlenS, _, hspecs⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hctA : ctorsAs[idx]? = some ctorsA := by
      rw [List.getElem?_eq_getElem (by simp [ctorsAs]; exact hidx)]
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hssA : sortsss[idx]? = some sortss := by
      rw [List.getElem?_eq_getElem (by simp [sortsss]; exact hidx)]
      simp only [sortsss, List.getElem_map, List.getElem_finRange]
      rfl
    exact ⟨ms, cvTa, ctorsA, sortss, hms, hcvTa, hctA, hssA, hlenA, hlenS, hspecs⟩
  · intro src ms' hrec' hshape' idx hiD hiC ind hmsIdx j hj hjC ct hctJ
    have hidx : idx < p.members.length := by rw [hpMembers, List.length_map]; exact hiD
    have hp := hperMem idx hidx
    let ms := Classical.choose hp
    let cvTa := Classical.choose (Classical.choose_spec hp)
    let ctorsA := Classical.choose (Classical.choose_spec (Classical.choose_spec hp))
    let sortss := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    obtain ⟨hms, _, _, _, hcanonM, _⟩ :=
      show p.members[idx]? = some ms ∧
        cvTas[idx]? = some cvTa ∧
        ctorsA.length = ms.ctors.length ∧
        sortss.length = ms.ctors.length ∧
        (∀ src ms', Ix.Cert.recordAt cS.E (ixAddr b₀) = some src → src.info = .muts ms' →
          ∀ ind, ms'[idx]? = some (.indc ind) →
          ∀ j (hj : j < ms.ctors.length) (hjA : j < ctorsA.length) (ct : Ixon.Constructor),
            ind.ctors[j]? = some ct →
            canonBinderAnn src ct.lvls.toNat
              (((Ingress.mutsRootOffset ms'.toList idx : Nat) : F) + 1 + (j : F))
              ct.typ (ms.ctors[j]'hj).1.type =
              some (ctorsA[j]'hjA).1.type) ∧
        ∀ j < ms.ctors.length,
          ∃ c cvCa sorts,
            ms.ctors[j]? = some c ∧
            ctorsA[j]? = some (cvCa, c.2) ∧
            sortss[j]? = some sorts ∧
            CtorSpecJ cS.env cS.env ms.cvT.name p.lps p.nP ms.nIdx
              p.resSort p.isProp p.large c.1 c.2 cvTa cvCa sorts from
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hp)))
    have hmsEq : ms = (data[idx]'hiD).shape := by
      have h1 : p.members[idx]? = some (data[idx]'hiD).shape := by
        rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
      exact Option.some.inj (hms.symm.trans h1)
    have hcsEq : ctorsAs[idx]'hiC = ctorsA := by
      simp only [ctorsAs, List.getElem_map, List.getElem_finRange]
      rfl
    have hjM : j < ms.ctors.length := hmsEq ▸ hj
    have hjA : j < ctorsA.length := hcsEq ▸ hjC
    have h1 := hcanonM src ms' hrec' hshape' ind hmsIdx j hjM hjA ct hctJ
    simpa only [hmsEq, hcsEq] using h1

/-- Scoped end-to-end ordinary-record hypotheses parameterized over arbitrary `cS : ScopedCtx`
(such as `noBlockProjScopedCtx`, requiring no `∀ cl, cS.allowed cl`) and arbitrary positivity
oracle `T_pos : OracleTables` with empty `ann`/`inf` (such as `mkPosOraclePinned whPin`), while
passing `CtorCanonAlignedAt` directly from Stage 2 into Stage 3 and keeping `annPinR` plumbed for
Stage 4 (`canonRecAnnPin`). -/
structure OrdinaryEndToEndHypsScoped (cS : ScopedCtx) [cS.TableKeyed]
    (calls : List (Call F)) (b₀ bRec : ByteAddr) (ptrBlk : SV)
    (m0 : Member) (dataRest : List Member) (es : List Eliminator)
    (delta : Nat)
    (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
    (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
    (T_pos : OracleTables)
    (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)) : Prop where
  ht : cS.t.check = .ok ()
  htwf : cS.t.wf = true
  hstore_run : LoadedReads.RunStore calls cS.E
  hstore_env : Ix.Kernel.Open.StoreInv cS.env
  hef : Core.CoreEnvFacts cS.toCtx
  hlf : Core.ScopedLoadFacts cS
  hgood : Core.CoreGood cS calls
  hauxSynced : Decl.AuxRootSynced cS.env
  hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk (m0 :: dataRest) es
  helim : DeclaredElimination (m0 :: dataRest) es
  hdelta : delta ≤ 1
  he0 : ∀ e0, es[0]? = some e0 →
    e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)
  hends : ∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u
  hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false
  hresC : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors, reservedBasisNames.contains c.key = false
  hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false
  hret : ∀ m ∈ (m0 :: dataRest), ∀ c ∈ m.ctors,
    Declared.Returns (m0.raw.params + c.raw.fields) c.raw.type m.key m0.raw.lvls
  hmemLt : (m0 :: dataRest).length < UInt64.size
  hctorLt : ∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size
  hrecLt : es.length < UInt64.size
  hprojInd : ∀ (j : Nat) (m : Member), (m0 :: dataRest)[j]? = some m →
    ∃ ind, recordOf cS.E (memberAddr (ixAddr b₀) j (.indc ind)) =
      some (memberProjection (ixAddr b₀) j (.indc ind))
  hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
    (m0 :: dataRest)[j]? = some m → m.ctors[k]? = some ct →
    recordOf cS.E (ctorAddr (ixAddr b₀) j k) =
      some (constructorProjection (ixAddr b₀) j k)
  hprojRec : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
    ∃ r, recordOf cS.E (memberAddr (ixAddr bRec) j (.recr r)) =
      some (memberProjection (ixAddr bRec) j (.recr r))
  hblockObs : ∃ (rcBlk rBlk : SV) (hBlkStart hBlkEnd : Heap F) (csBlk : List (Call F)),
    (∀ cl ∈ csBlk, cl ∈ calls) ∧
    ObsFn W "KernelModeled::check_modeled_block" [rcBlk, ptrBlk] hBlkStart rBlk hBlkEnd csBlk
  hAnnPinC : ∀ env d e e', annPinC env d e = some e' → rulesJ.annot env d e e'
  hInfPinC : ∀ env d e ty, infPinC env d e = some ty → rulesJ.infer env d e ty
  hInfSortPinC : ∀ env d e ty, infPinC env d e = some ty → ∃ u, rulesJ.sort env d ty u
  hSrtPinC : ∀ env d t u, srtPinC env d t = some u → rulesJ.sort env d t u
  hT_pos : OracleSound T_pos
  hT_pos_ann : ∀ env d e, T_pos.ann env d e = none
  hT_pos_inf : ∀ env d e, T_pos.inf env d e = none
  hAnnPinR : ∀ env d e e', annPinR env d e = some e' → rulesJ.annot env d e e'
  hctorsAnnotEx : ∀ (env₁ : Env .anon) (m : Member), m ∈ (m0 :: dataRest) →
    ∀ c ∈ m.shape.ctors, ∃ tyA, rulesJ.annot env₁ 0 c.1.type tyA
  hstage1 : ∀ (p₀ : BlockParts .anon),
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    ∃ (csOrig csPeers : List (Call F)) (h₀ h₀' h₁ h₁' : Heap F)
      (rc₀ block originals np₀ nl₀ outOrig : SV)
      (rc₁ typeAddrs nl₁ lvl0 outPeers : SV) (ℓ0 : KLevel)
      (bytes : ByteArray) (src : Ixon.Constant) (ms : Array Ixon.MutConst)
      (inds : List Ixon.Inductive) (xs : List ByteAddr)
      (blob : _root_.Address → Option ByteArray),
      Core.RCRep cS.t cS.lim h₀ rc₀ ∧
      Core.RCRep cS.t cS.lim h₁ rc₁ ∧
      RepKLevel h₁ ℓ0 lvl0 ∧
      Bounded calls ∧
      ¬ HashConflict calls ∧
      BlobCoverage calls blob ∧
      Hashed calls bytes ∧
      _root_.Address.blake3Pure bytes = ixAddr b₀ ∧
      Ixon.deConstantExact bytes = .ok src ∧
      src.info = .muts ms ∧
      ms.size < 2 ^ 39 ∧
      ms.toList = inds.map .indc ∧
      (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m, #[], #[], #[], #[]⟩)) ∧
      AddressRef h₀ b₀ block ∧
      RepList addrListEnum AddressRef h₀ xs originals ∧
      RepList addrListEnum AddressRef h₁ xs typeAddrs ∧
      xs.length = ms.size ∧
      xs.map ixAddr = (ms.toList.mapIdx fun i m =>
        Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m)) ∧
      (∀ cl ∈ csOrig, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig ∧
      (∀ cl ∈ csPeers, cl ∈ calls) ∧
      ObsFn Obs.W "KernelModeled::peers_agree"
        [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers ∧
      (∀ j (hj : j < (m0 :: dataRest).length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
          (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
          (exprReader cS.t blob src id (blockSelf cS.t (ixAddr b₀) ms)).read ind.typ =
            .ok (m0 :: dataRest)[j].type) ∧
      (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none)
  hliftLoads₁ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    EtaStable cS.env →
    ∀ added : List (ConstantInfo .anon),
      env₁ = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      EnvExt cS.env ⟨added ++ cS.env.consts⟩ →
      Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩)
  hstage2 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    p₀.members = (m0 :: dataRest).map Member.shape →
    p₀.nP = m0.raw.params →
    p₀.lps = List.range m0.raw.lvls →
    p₀.large = (delta == 1) →
    cvTas.length = p.members.length →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (ind_lvl : KLevel),
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u) ∧
      m0.raw.lvls < 4294967296 ∧
      p.nP < 72057594037927936 ∧
      Core.LvEq p.resSort ind_lvl ∧
      p.isProp = (Level.isEquiv p.resSort .zero == some true) ∧
      (∀ idx < p.members.length,
        ∃ (mem : Member) (cvTa : ConstantVal .anon)
          (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F)
          (csCtors : List (Call F))
          (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SV)
          (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
          (m0 :: dataRest)[idx]? = some mem ∧
          cvTas[idx]? = some cvTa ∧
          idx < 72057594037927936 ∧
          cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
          mem.shape.nIdx < 72057594037927936 ∧
          mem.shape.ctors.length < 72057594037927936 ∧
          (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
          (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
          (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
          Core.RCRep cS₁.t cS₁.lim startCtors rcCtors ∧
          Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
          (∀ cl ∈ csCtors, cl ∈ calls) ∧
          ObsFn W "KernelCheck::check_modeled_ctors"
            [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
              .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
            startCtors rCtors stopCtors csCtors ∧
          Core.RCRep cS₁.t cS₁.lim startGuards rcGuards ∧
          Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
          Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
          RepKLevel startGuards ind_lvl lvl0 ∧
          (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
          (∀ cl ∈ csGuards, cl ∈ calls) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
              membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
            startGuards rGuards stopGuards csGuards)
  hliftLoads₂ : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level))) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    EtaStable env₁ →
    ∀ added : List (ConstantInfo .anon),
      env_ctors = ⟨added ++ env₁.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
      EnvExt env₁ ⟨added ++ env₁.consts⟩ →
      Core.ScopedLoadFacts (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩)
  hstage3 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level))) (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₁ := liftScopedCtx cS env₁
    let T := composeStageOracles cS.env env₁ env_ctors T_formers
      (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) T_pos (mkRecsOracle annPinR)
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
    Core.CoreEnvFacts cS₁.toCtx →
    Core.ScopedLoadFacts cS₁ →
    ∃ (rc block paramsV blockLevelV entries members nl np : SV)
      (hAux hAux' : Heap F)
      (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux' ∧
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
        p₁.memberNames[t]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
      (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
        e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
      (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
        m < p₁.memberNames.length →
        Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
        Ingress.ConstantTablesValid cm →
        cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
        ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
      (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
        (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
          rulesJ.whnf env₁ d_circ e_raw w_raw →
          exprMentionsAny ctx.names e_raw = false →
          PosRel ctx d_circ dep e_raw e_nest →
          ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
            PosRel ctx d_circ dep w_raw w_nest) ∧
        (∀ k ∈ motiveKeys,
          ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
        (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
          ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
        (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
            { classKeyCanon ctx.params k with ds := ds' }) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
            c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
            (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
            (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          LevelParam.nodup c.1.levelParams = true ∧
          ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
            ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
              (∀ h₀, Heap.Extends h h₀ →
                RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                v₂ ≠ .field 0 →
                NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.RCRep cS₁.t cS₁.lim h rc ∧
              Core.TypesRep cS₁.κ Γ h d_circ types ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis c.2 = some (bs, body) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  c.2 0 crest ks nds cur →
                (((List.range c.2).any fun i =>
                  ks.getD i .ordinary != .ordinary &&
                  structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
                nestResHead cur = true ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
        (∀ (rootFuel : Expr .anon → Nat)
            (outss : List (List (List NestFieldKind × Expr .anon))),
          ctorsAs.length = outss.length →
          (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
            ctorsAs[m]? = some cs →
            ∀ (os : List (List NestFieldKind × Expr .anon)),
              outss[m]? = some os →
              ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
              ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                o.2.allLevelParamsDefined ctx.lps = true ∧
                ∃ xq : List (Expr .anon) × Expr .anon,
                  openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                  ∀ j < c.2, ∃ fv ty u,
                    xq.1[j]? = some fv ∧
                    (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                    (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                    ((Level.isEquiv ctx.sort .zero == some true) = false →
                      ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
        (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
          checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
          ∀ M ∈ Ms, M.member = none →
            let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
            ∃ cvC capsC ty sL F,
              ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
              s.1.lvls.length = cvC.levelParams.length ∧
              (cvC.type.stripPis s.1.ds.length).isSome = true ∧
              instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
              ty.piBinders.2 = .sort sL ∧
              ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
              (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
              ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
        (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
        (∀ x ∈ holes, x.occDeep p.memberNames = false))
  hstage4 : ∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
      (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Level)))
      (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
      (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon))) (pos st : NestState .anon)
      (T_formers : OracleTables),
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
    let T := composeStageOracles cS.env env₁ env_ctors T_formers
      (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) T_pos (mkRecsOracle annPinR)
    blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
    OracleSound T_formers →
    BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
    FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
    BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
    blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
    checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
    checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
      .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
    nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
    Core.CoreEnvFacts cS₂.toCtx →
    Core.ScopedLoadFacts cS₂ →
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F)
      (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
      (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
      (pre : List (Expr .anon × BinderMeta))
      (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      p.toBlockShape.recs.length = es.length ∧
      p.toBlockShape.recs.length = tyAs.length ∧
      (delta = 1 → p.toBlockShape.elim = m0.raw.lvls) ∧
      (∀ rcS ∈ p.toBlockShape.recs,
        rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
      (∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false) ∧
      ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
        List.range p.toBlockShape.k) ∧
      (p.toBlockShape.recs.map (·.cvR.name)).Nodup ∧
      (∀ m u d, (m0 :: dataRest)[0]? = some m →
        EndsAt (m.raw.params + m.raw.indices) m.type u →
        (d == (1 : Nat)) = u.isNeverZero →
        p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero) ∧
      Core.RCRep cS₂.t cS₂.lim hStart rc ∧
      (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
        p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
        ∃ (slotAddr : ByteAddr),
          rcS.cvR.levelParams.length < 4294967296 ∧
          env_ctors.find? rcS.cvR.name = none ∧
          reservedBasisNames.contains rcS.cvR.name = false ∧
          rcS.cvR.name.isProjFnShape = false ∧
          rcS.cvR.type.looseBVarsBounded 0 = true ∧
          rcS.cvR.type.hasFvar = false ∧
          rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
          (mkRecsOracle annPinR).ann env_ctors 0 rcS.cvR.type = some tyA ∧
          tyA.constsResolve env_ctors = true ∧
          (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
          ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
              j slotAddr hStart hEnd ∧
            ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
              Heap.Extends hStart h →
              ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
              loadValue m₁ x = .ok ci →
              ci = .construct "KernelTypes::KConstantInfo" "Rec"
                [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
              ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                (.field (j : F)) ci m₁ m₂ →
              nl' = .field (rcS.cvR.levelParams.length : F) ∧
              ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
      (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList M.lvls e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
          let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
            (targetHoles (cvTas.map (·.type)) M.pfvs.length)
          let a' := absM (targetCanonParams M.pfvs a)
          let b' := absM (targetCanonParams M.pfvs b)
          a' ≠ b' →
            (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
            (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
      (∀ Ms' : List (TargetMajor .anon),
        classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' →
          classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' =
            .ok ctors ∧
          (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
          Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
          (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
            some pre ∧
          classRecTysOk (oracleOps T) (mkFEnv env_ctors)
            ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
            p.toBlockShape.k p.toBlockShape.recs
            ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
            rd.recCls = .ok cvGs ∧
          classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
            (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
            ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
            (classRecOf rd.recCls cvGs)
            (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
            cvGs rd.recCls = .ok out) ∧
      (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        (out[j]? = some entry ∨ out'[j]? = some entry) →
        ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
          (np_n nmot_n nmin_n ni_n : Nat),
          np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
          p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
          p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
          cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
          ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
            (.field (ni_n : F)) expected aux args levels hm hm' ∧
          (∀ m, entry.2.1.member = some m →
            aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
            Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
            ∃ expLvls, RepKLevelList hm expLvls levels ∧
              ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                  (entry.1.levelParams.map Level.param))) ∧
          (entry.2.1.member = none →
            entry.1.type.constsResolve env_ctors = true ∧
            entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
            ∀ lvls pins,
              Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
              pins.length = entry.2.1.nPc)) ∧
      es.length = out.length ∧
      out'.length = out.length ∧
      (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some g → g.2.1.member.isSome = true →
        ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false) ∧
      (∀ (j : Nat) (e : Eliminator)
        (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some g → out'[j]? = some x →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
        x.2.1 = g.2.1 ∧
        x.1 = { g.1 with type := x.1.type } ∧
        ∃ (sh : LeanRecShape) (l : Bool),
          storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
          leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
            (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
          (g.2.1.member = none →
            auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams x.1.type =
              auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)) ∧
      (∀ o ∈ out, env_ctors.find? o.1.name = none) ∧
      (∀ o ∈ out, Decl.NonAuxKey o.1.name)

/-- Scoped end-to-end ordinary-record step producing `BlockRouteJWithFidelity` under arbitrary
`cS` (e.g. `noBlockProjScopedCtx`) and arbitrary `T_pos` (e.g. `mkPosOraclePinned`). -/
theorem ordinaryFamilyStep_endToEnd_blockRouteWithFidelity_scoped
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {delta : Nat}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {T_pos : OracleTables}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hStore₀ : Ix.Kernel.Open.StoreInv cS.env)
    (hex : UniformEtaExtra cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (hyps : OrdinaryEndToEndHypsScoped cS calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC T_pos annPinR) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJWithFidelity cS.env (m0 :: dataRest) es p₀.nP env₂ := by
  let data := m0 :: dataRest
  let T_ctors := mkCtorsOracle data annPinC infPinC srtPinC
  let T_recs := mkRecsOracle annPinR
  have hT_ctors : OracleSound T_ctors :=
    oracleSound_mkCtorsOracle hyps.hAnnPinC hyps.hInfPinC hyps.hSrtPinC
  have hT_recs : OracleSound T_recs := oracleSound_mkRecsOracle hyps.hAnnPinR
  have hinfSort_env₁ : ∀ (env₁ : Env .anon) d e ty,
      (T_ctors.union T_pos).inf env₁ d e = some ty → ∃ u, rulesJ.sort env₁ d ty u :=
    hinfSort_mkCtors_union_pos hyps.hInfSortPinC hyps.hT_pos_inf
  have heta₀ : EtaStable cS.env := hex.etaStable
  obtain ⟨first, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hyps.hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hyps.hread
  have hes0 : es[0]? = some e0 := by
    cases es with
    | nil => cases he0Head
    | cons x _ => simpa using he0Head
  have hmlvl : ∀ m ∈ data, m.raw.lvls = m0.raw.lvls := fun m hm =>
    (hmemFields m hm).1.trans hmlvl0.symm
  have hclvl : ∀ m ∈ data, ∀ c ∈ m.ctors, c.raw.params = m0.raw.params ∧ c.raw.lvls = m0.raw.lvls := by
    intro m hm c hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨_, hp, hl⟩ := hctorFields m hm k c hk
    exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩
  obtain ⟨hmemNd, hctorNd, _⟩ := nodup_of_readsBlock hyps.hread hyps.htwf hyps.hmemLt hyps.hctorLt
    hyps.hrecLt hyps.hprojInd hyps.hprojCtor hyps.hprojRec
  obtain ⟨p₀, hparts, hpMembers, hpNP, hpLps, hpLarge⟩ :=
    Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0) (nP := m0.raw.params)
      (nl := m0.raw.lvls) (delta := delta)
      rfl hes0 rfl hyps.hdelta (hyps.he0 e0 hes0) hyps.hends hmlvl hclvl
      hyps.hresM hyps.hresC hyps.hresR hmemNd hyps.hret
  obtain ⟨hctorsNd, hmemsNd⟩ := blockParts_nodup_of_members hpMembers hmemNd hctorNd
  have hnames : ∀ ci ∈ Declared.block data es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock hyps.hread
  -- Stage 1: Formers
  set isRec := blockRawRec p₀
  obtain ⟨csOrig, csPeers, h₀, h₀', h₁, h₁', rc₀, block₀, originals, np₀, nl₀, outOrig,
    rc₁, typeAddrs, nl₁, lvl0, outPeers, ℓ0, bytes, src, ms, inds, xs, blob,
    hrc₀, hrc₁, hlvl0, hbd, unique, cover, hash, owner, decoded, shape, small, order, projected,
    base, repXs₀, repXs₁, xsLen, xsNames, insideOrig, runOrig, insidePeers, runPeers, hdecl, hfresh⟩ :=
    hyps.hstage1 p₀ hparts hpMembers hpNP hpLps hpLarge
  obtain ⟨T_formers, tyA0, s0, annsRest, hT_formers, h0Ok, hrestOk, hagree,
    halignedF, hInd, _hext₁F, _isortsF, _hisortsF, _hisLenF⟩ :=
    blockIndsRunJ_and_idxSorts_of_check_originals_and_peers (isRec := isRec)
      hyps.ht hyps.hstore_env hyps.hef hyps.hlf hyps.hgood hrc₀ hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected base repXs₀ repXs₁ xsLen xsNames insideOrig runOrig
      insidePeers runPeers hpMembers (fun m hm => hmlvl m (List.mem_cons_of_mem _ hm))
      hdecl hfresh hyps.hresM
  set cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
  set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
    (dataRest.map Member.shape) annsRest
  set cvTas := cvTa0 :: cvsRest.map (·.1)
  set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
  set p := p₀.complete p₁
  set env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
  have hformerAligned : FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas := by
    obtain ⟨source, _, _, _, _, _, _, _, _, _, _, hsrcR, _⟩ := hyps.hread
    have hrecAtS : Ix.Cert.recordAt cS.E (ixAddr b₀) = some source := by
      rwa [← hyps.hstore_run.recordOf_eq_recordAt]
    have hsrcEq : src = source := hyps.hstore_run.record_eq hrecAtS hash owner decoded
    subst source
    intro src' ms' hrec' hinfo'
    have hsrcEq' : src' = src := Option.some.inj (hrec'.symm.trans hrecAtS)
    subst hsrcEq'
    have hmsEq' : ms' = ms := by
      rw [shape] at hinfo'
      exact Ixon.ConstantInfo.muts.inj hinfo'.symm
    subst hmsEq'
    exact halignedF
  have hwf₁ : ∀ cv ∈ cvTas, cv.type.hasFvar = false ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      cv.type.constsResolve cS.env = true ∧ cv.type.looseBVarsBounded 0 = true ∧
      (cv.type.stripPis p₁.nP).isSome = true := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact formerWf_of_formerCore h0Ok
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hiD hiA
      simpa [cvsRest, p₁] using formerWf_of_formerCore hfi
  have hcvTasNames : cvTas.map (·.name) = p₀.memberNames := by
    have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
    have hrestNames : (cvsRest.map (·.1)).map (·.name) = (dataRest.map Member.shape).map (·.cvT.name) := by
      apply List.ext_getElem
      · simp only [cvsRest, List.length_map, List.length_zipWith]
        rw [List.length_map] at hlenR; omega
      · intro i hi1 hi2; simp [cvsRest]
    change cvTa0.name :: (cvsRest.map (·.1)).map (·.name) = p₀.members.map (·.cvT.name)
    rw [hpMembers, List.map_cons, List.map_cons, hrestNames]
  have hcvTasNd : (cvTas.map (·.name)).Nodup := by rw [hcvTasNames]; exact hmemsNd
  have hcvTasFresh : ∀ cv ∈ cvTas, cS.env.find? cv.name = none := by
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact h0Ok.fresh
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hcv
      have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hiD : i < (dataRest.map Member.shape).length := by simp [cvsRest, hlenR] at hi; omega
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hiD hiA
      simpa [cvsRest] using hfi.fresh
  have hcvTasNonAux : ∀ cv ∈ cvTas, Decl.NonAuxKey cv.name := by
    intro cv hcv
    have hmemN : cv.name ∈ p₀.memberNames := by rw [← hcvTasNames]; exact List.mem_map_of_mem hcv
    rw [BlockShape.memberNames, hpMembers, List.map_map] at hmemN
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmemN
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna := hnames _ hciMem
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, Member.shape, ← hmEq] using hna
  have hcvTasNt : ∀ cv ∈ cvTas, ∀ T : Key .anon, cv.name ≠ projTableName T := fun cv hcv =>
    ne_projTableName_of_nonAuxKey (hcvTasNonAux cv hcv)
  obtain ⟨hef₁, hext₁⟩ := coreEnvFacts_consBlockInds (isRec := isRec) hyps.hef hcvTasNd hcvTasFresh hcvTasNt hwf₁
  have hlf₁ : Core.ScopedLoadFacts (liftScopedCtx cS env₁) := by
    obtain ⟨added, heq, hmem⟩ := consBlockInds_added p₁ isRec cvTas 0
    have hextA : EnvExt cS.env ⟨added ++ cS.env.consts⟩ := by simpa [env₁, heq] using hext₁
    simpa [env₁, heq] using hyps.hliftLoads₁ p₀ p₁ cvTas T_formers hparts hT_formers hInd
      hformerAligned hpMembers hpNP hpLps hpLarge heta₀ added (heq cS.env) hmem hextA
  have hgood₁ : Core.CoreGood (liftScopedCtx cS env₁) calls := coreGood_liftScopedCtx hyps.hgood
  set cS₁ := liftScopedCtx cS env₁
  have hlenCvTas : cvTas.length = p.members.length := by
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
      simpa [List.map_cons] using hpMembers
    rw [hmemP]
    simp [cvTas, cvsRest, hrestOk.length_eq]
  -- Stage 2: Constructors (scoped — no `hall`!)
  obtain ⟨ind_lvl, hmatch, hnl_lt, hnP_lt, hlveq, hisProp, hmembersC⟩ :=
    hyps.hstage2 p₀ p₁ cvTas T_formers hparts hT_formers hInd hformerAligned hpMembers hpNP hpLps hpLarge hlenCvTas hef₁ hlf₁
  have hpMembersP : p.members = data.map Member.shape := by
    simp only [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members]
    exact hpMembers
  have hpLpsP : p.lps = List.range m0.raw.lvls := by
    simpa [p, BlockParts.complete, p₁, BlockShape.withSorts, BlockShape.lps] using hpLps
  have hpNPP : ∀ m0', data[0]? = some m0' → p.nP = m0'.raw.params := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'
    simp only [p, BlockParts.complete_nP, p₁, BlockShape.withSorts_nP]
    exact hpNP
  have hnlP : ∀ m0', data[0]? = some m0' → m0.raw.lvls = m0'.raw.lvls := by
    intro m0' hm0'
    simp only [data, List.getElem?_cons_zero, Option.some.injEq] at hm0'
    subst hm0'; rfl
  obtain ⟨ctorsAs, sortsssT, hCtors, hctorAligned⟩ :=
    blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped (cS := cS₁)
      hyps.ht hyps.hstore_run hyps.hread hyps.helim hmatch hpMembersP hpLpsP hnl_lt
      hpNPP hnlP hnP_lt hlenCvTas hlveq hisProp hef₁ hlf₁ hgood₁ hmembersC
  set env_ctors := consBlockCtors p.nP ctorsAs env₁
  set T := composeStageOracles cS.env env₁ env_ctors T_formers T_ctors T_pos T_recs
  have hT : OracleSound T := oracleSound_composeStageOracles hT_formers hT_ctors hyps.hT_pos hT_recs
  have hne01 : cS.env ≠ env₁ := env_ne_consBlockInds_cons
  have hne02 : cS.env ≠ env_ctors := env_ne_consBlockCtors_consBlockInds_cons
  have hidxPinT : ∀ mc ∈ p.members.zip cvTas, IdxSortsPinned T env₁ p₁.nP mc.1 mc.2 := by
    intro mc hmc
    have hmemP : p.members = m0.shape :: dataRest.map Member.shape := by
      simpa [data, List.map_cons] using hpMembersP
    rw [hmemP] at hmc
    simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
    rcases hmc with rfl | hmc
    · obtain ⟨stype, hinf⟩ := h0Ok.typed
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (hinfSort_env₁ env₁) hinf
    · have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
      have hlenCvs : (cvsRest.map (·.1)).length = (dataRest.map Member.shape).length := by
        simp [cvsRest, List.length_zipWith, hlenR]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
      simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
      simp only [List.getElem_zip] at hget
      rw [← hget]
      have hiA : i < annsRest.length := by omega
      have hfi := list_forall₂_getElem_e2e hrestOk i hi hiA
      obtain ⟨stype, hinf⟩ := hfi.typed
      have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
          annsRest[i].1 := by simp only [List.getElem_map, cvsRest, List.getElem_zipWith]
      exact idxSortsPinned_composeStageOracles hne01 hext₁ (hinfSort_env₁ env₁)
        (by simpa only [htyEq] using hinf)
  obtain ⟨_, _, isorts, hIdxSortsT, _⟩ :=
    blockIndsRunJ_and_idxSorts_oracleOps (isRec := isRec) hT
      (by simpa [data, List.map_cons] using hpMembers) h0Ok hrestOk hagree hidxPinT
  have hfreshC_p₁ : ∀ ms ∈ p₁.members, ∀ c ∈ ms.ctors, env₁.find? c.1.name = none := by
    intro ms hms c hc
    have hmemP₁ : p₁.members = data.map Member.shape := hpMembers
    rw [hmemP₁] at hms
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
    have hidxP : idx < p.members.length := by rw [hpMembersP, List.length_map]; exact hidx
    obtain ⟨mem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgetM, _, _, _, _, _, hfrM, _⟩ :=
      hmembersC idx hidxP
    have hmemEq : mem = data[idx]'hidx := Option.some.inj (hgetM.symm.trans (List.getElem?_eq_getElem hidx))
    rw [← hmemEq] at hc
    exact hfrM c hc
  have heta₁ : EtaStable env₁ := etaStable_consBlockInds heta₀ hext₁ hfreshC_p₁
  have hctorsAsFresh : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none :=
    ctorsFresh_of_blockCtorsRunJ hCtors
  have hctorsAsWf : ∀ cs ∈ ctorsAs, ∀ x ∈ cs,
      x.1.type.hasFvar = false ∧
      x.1.type.allLevelParamsDefined x.1.levelParams = true ∧
      x.1.type.constsResolve env₁ = true ∧ x.1.type.looseBVarsBounded 0 = true :=
    ctorsWf_of_blockCtorsRunJ hCtors
  obtain ⟨hnC, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hctorsAsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hnC
    simpa [List.map_map, Function.comp_def, p, p₁] using h1
  have hctorsAsNd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    rw [hctorsAsMapNames]
    have hfst : (p.members.zip cvTas).map Prod.fst = p₀.members := by
      rw [List.map_fst_zip (by omega)]; exact hpMembersP.trans hpMembers.symm
    have hzip : ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten =
        p₀.allCtors.map (·.1.name) := by
      calc ((p.members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten
          = (((p.members.zip cvTas).map Prod.fst).map (fun m => m.ctors.map (·.1.name))).flatten := by
            simp [List.map_map, Function.comp_def]
        _ = (p₀.members.map (fun m => m.ctors.map (·.1.name))).flatten := by rw [hfst]
        _ = p₀.allCtors.map (·.1.name) := by
            simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def]
    rw [hzip]; exact hctorsNd
  have hctorsAsNonAux : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name := by
    intro cs hcs x hx
    have hxn : x.1.name ∈ (ctorsAs.map (·.map (·.1.name))).flatten :=
      List.mem_flatten.mpr ⟨cs.map (·.1.name), List.mem_map_of_mem hcs, List.mem_map_of_mem hx⟩
    rw [hctorsAsMapNames] at hxn
    obtain ⟨ns, hns, hxn'⟩ := List.mem_flatten.mp hxn
    obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hns
    obtain ⟨c', hc', hc'n⟩ := List.mem_map.mp hxn'
    have hms : mc.1 ∈ p₀.members := by
      have h1 := (List.of_mem_zip hmc).1
      rwa [hpMembersP, ← hpMembers] at h1
    obtain ⟨c₀, hc₀, hc₀n⟩ := blockParts?_ctor_mem hparts mc.1 hms c' hc'
    have hna := hnames c₀ hc₀
    rw [← hc'n, ← hc₀n]; exact hna
  have hctorsAsNt : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, ∀ T : Key .anon, x.1.name ≠ projTableName T :=
    fun cs hcs x hx => ne_projTableName_of_nonAuxKey (hctorsAsNonAux cs hcs x hx)
  obtain ⟨hef₂, hext₂⟩ := coreEnvFacts_consBlockCtors (nP := p.nP) hef₁ hctorsAsNd hctorsAsFresh hctorsAsNt hctorsAsWf
  have hlf₂ : Core.ScopedLoadFacts (liftScopedCtx cS₁ env_ctors) := by
    obtain ⟨added, heq, hmem⟩ := consBlockCtors_added p.nP ctorsAs
    have hextA : EnvExt env₁ ⟨added ++ env₁.consts⟩ := by simpa [env_ctors, heq] using hext₂
    simpa [env_ctors, heq] using hyps.hliftLoads₂ p₀ p₁ cvTas ctorsAs sortsssT T_formers
      hparts hT_formers hInd hCtors hctorAligned hef₁ hlf₁ heta₁ added (heq env₁) hmem hextA
  have hgood₂ : Core.CoreGood (liftScopedCtx cS₁ env_ctors) calls := coreGood_liftScopedCtx hgood₁
  set cS₂ := liftScopedCtx cS₁ env_ctors
  -- Stage 3: Positivity, classes, `nestSeeds`, `memberFree` (receiving `hctorAligned` directly!)
  obtain ⟨rcP, blockP, paramsV, blockLevelV, entriesP, membersP, nlP_sv, npP_sv, hAux, hAux',
    rc0, motiveKeys, nMin, pvs, bodyRec, haux, hheadRec, hrpRec, hopenRec, hmot, hmin, hrecConcl,
    hlenK, hprefK, hsuffK, hwhnfFree,
    hprojUnique, hctxData⟩ :=
    hyps.hstage3 p₀ p₁ cvTas ctorsAs sortsssT T_formers hparts hT_formers hInd hCtors hctorAligned hef₁ hlf₁
  have hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false :=
    fun cs hcs c hc => (hctorsAsWf cs hcs c hc).1
  have hctxData_full : ∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
      blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
      BlockPeerMeta cS₁ ctx b₀ ∧
      PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
      (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
        rulesJ.whnf env₁ d_circ e_raw w_raw →
        exprMentionsAny ctx.names e_raw = false →
        PosRel ctx d_circ dep e_raw e_nest →
        ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
          PosRel ctx d_circ dep w_raw w_nest) ∧
      (∀ k ∈ motiveKeys,
        ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
      (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
        ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
      (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
        (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
        ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
          { classKeyCanon ctx.params k with ds := ds' }) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        ∃ e args h h', UniformOccsTrace membersP nlP_sv npP_sv (.field 0) args e h h' ∧
          c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
          (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
          (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        LevelParam.nodup c.1.levelParams = true ∧
        ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
          ∃ _ : PosFieldsTrace calls rcP blocks types tyV h h',
            (∀ h₀, Heap.Extends h h₀ →
              RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
            (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
              ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
              v₂ ≠ .field 0 →
              NoLetHeap h₂ wv) ∧
            nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
              (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
            (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
            (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
            Core.RCRep cS₁.t cS₁.lim h rcP ∧
            Core.TypesRep cS₁.κ Γ h d_circ types ∧
            Core.GhostScoped Γ d_circ ∧
            Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
            PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
            crest.stripPis c.2 = some (bs, body) ∧
            ∀ fuel ks nds cur,
              FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                c.2 0 crest ks nds cur →
              (((List.range c.2).any fun i =>
                ks.getD i .ordinary != .ordinary &&
                structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
              nestResHead cur = true ∧
              cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
      (∀ (rootFuel : Expr .anon → Nat)
          (outss : List (List (List NestFieldKind × Expr .anon))),
        ctorsAs.length = outss.length →
        (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
          ctorsAs[m]? = some cs → outss[m]? = some os →
          CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
            (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
        ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
          ctorsAs[m]? = some cs →
          ∀ (os : List (List NestFieldKind × Expr .anon)),
            outss[m]? = some os →
            ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
            ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
              o.2.allLevelParamsDefined ctx.lps = true ∧
              ∃ xq : List (Expr .anon) × Expr .anon,
                openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                ∀ j < c.2, ∃ fv ty u,
                  xq.1[j]? = some fv ∧
                  (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                  (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                  ((Level.isEquiv ctx.sort .zero == some true) = false →
                    ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
      (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
        checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
        ∀ M ∈ Ms, M.member = none →
          let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
          ∃ cvC capsC ty sL F,
            ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
            s.1.lvls.length = cvC.levelParams.length ∧
            (cvC.type.stripPis s.1.ds.length).isSome = true ∧
            instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
            ty.piBinders.2 = .sort sL ∧
            ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
            (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
            ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
              [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
      (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
      (∀ x ∈ holes, x.occDeep p.memberNames = false) := by
    intro ctx holes hCtx
    have hdataMem : data.map Declared.Member.key = p₁.memberNames := by
      have h1 : p₁.members = data.map Member.shape := hpMembers
      simp [BlockShape.memberNames, h1, List.map_map, Function.comp_def, Member.shape, Member.cv]
    have hdataRaw : ∀ j (hj : j < data.length),
        (data[j]'hj).raw.params = p₁.nP ∧
        ∀ ms, p₁.members[j]? = some ms → (data[j]'hj).raw.indices = ms.nIdx := by
      intro j hj
      have hmemJ := hmemFields (data[j]'hj) (List.getElem_mem hj)
      refine ⟨hmemJ.2.trans (hnP0.symm.trans hpNP.symm), fun ms hms => ?_⟩
      have h1 : p₁.members = data.map Member.shape := hpMembers
      rw [h1, List.getElem?_map, List.getElem?_eq_getElem hj] at hms
      obtain rfl := Option.some.inj hms
      rfl
    have hsmall : ∀ ms ∈ p₁.members, p₁.nP + ms.nIdx < 18446744069414584321 := by
      intro ms hms
      have h1 : p₁.members = data.map Member.shape := hpMembers
      rw [h1] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
      have hidxP : idx < p.members.length := by rw [hpMembersP, List.length_map]; exact hidx
      obtain ⟨mem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgetM, _, _, _, hnIdxLt, _⟩ :=
        hmembersC idx hidxP
      have hmemEq : mem = data[idx]'hidx := Option.some.inj (hgetM.symm.trans (List.getElem?_eq_getElem hidx))
      rw [← hmemEq]
      have : p₁.nP = (p₀.complete p₁).nP := rfl
      omega
    have hprojRec : ∀ j < p₁.memberNames.length,
        ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (Core.iprjAddr (ixAddr b₀) j) = some cm ∧
          cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ ∧
          Ingress.ConstantTablesValid cm := by
      intro j hj
      have hjD : j < data.length := by rw [← List.length_map (f := Declared.Member.key), hdataMem]; exact hj
      obtain ⟨ind, hrecInd⟩ := hyps.hprojInd j (data[j]'hjD) (List.getElem?_eq_getElem hjD)
      refine ⟨memberProjection (ixAddr b₀) j (.indc ind), ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [← hyps.hstore_run.recordOf_eq_recordAt]
      exact hrecInd
    have hmemLtP₁ : p₁.memberNames.length < UInt64.size := by
      rw [← hdataMem, List.length_map]; exact hyps.hmemLt
    have hpeer : BlockPeerMeta cS₁ ctx b₀ :=
      blockPeerMeta_of_blockIndsRunJ hInd hyps.hread hyps.hstore_run hmemsNd hCtx
        hdataMem hdataRaw hsmall hprojRec hmemLtP₁ hprojUnique
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hctxData ctx holes hCtx
    exact ⟨hpeer, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨ctx, holes, rd, Ms, rootFuel, seedFuel, outss, pos, st,
    hCtx, hCls, _hMsLen, hPos, hSeeds, hMemFree, _, _⟩ :=
    positivity_and_classes_discharged (T := T) (cS := cS₁) (env := cS.env)
      hyps.htwf hef₁ hlf₁ hgood₁ hmemsNd hInd haux hheadRec hrpRec hopenRec hmot hmin hrecConcl
      hlenK hprefK hsuffK hwhnfFree hctorsNoFv hctxData_full
  -- Stage 4: Recursor generation, `StoredRecsRun`, and rule firing
  obtain ⟨rcR, blockR, recBlockR, originalsR, flatR, ownR, familyR, countR, npR, bnlR, offR,
    hStart, hEnd, cvGs, tyAs, ctorsR, formerTysC, pre, out, out',
    hrecsLen, htyAsLen, helimParam, hrecParams, hunres, hown, hrecNd, hlargeRes, hrcR,
    hstreamSlots, hnfsHyps, hbuildAfterNfs, hmajorSlots,
    hesOutLen, hout'Len, hnoK, hstoredSlots,
    houtFresh, houtNonAux⟩ :=
    hyps.hstage4 p₀ p₁ cvTas ctorsAs sortsssT ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
      hparts hT_formers hInd hformerAligned hCtors hCtx hCls hPos hSeeds hef₂ hlf₂
  obtain ⟨Ms', hnfs, _, _⟩ := classesNfs_of_nestState hT hnfsHyps
  obtain ⟨hctorsR, hminors, hformers, hpre, hrecTys, hrulesR⟩ := hbuildAfterNfs Ms' hnfs
  have hpMembersShape : p.toBlockShape.members = data.map Member.shape := hpMembersP
  have hpLpsShape : p.toBlockShape.lps = List.range m0.raw.lvls := hpLpsP
  have hpLargeShape : p.toBlockShape.large = (delta == 1) := by
    simp only [p, BlockParts.complete_toBlockShape, p₁, BlockShape.withSorts_large]
    exact hpLarge
  have hlenCtorsForall : List.Forall₂ (fun m cs => cs.length = m.shape.ctors.length) data ctorsAs := by
    have hlen1 : ctorsAs.length = (p.members.zip cvTas).length := hCtors.1
    have hlenZip : (p.members.zip cvTas).length = data.length := by
      rw [List.length_zip, hlenCvTas, Nat.min_self, hpMembersP, List.length_map]
    refine list_forall₂_of_getElem_e2e (by omega) (fun i hi1 hi2 => ?_)
    have hiZ : i < (p.members.zip cvTas).length := by omega
    obtain ⟨cs', _, hcs', _, hrun⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
    have hcsEq : cs' = ctorsAs[i]'hi2 := Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hi2))
    rw [← hcsEq, hrun.1]
    have hmsEq : ((p.members.zip cvTas)[i]'hiZ).1 = (data[i]'hi1).shape := by
      simp only [List.getElem_zip]
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem, hpMembersP, List.getElem?_map, List.getElem?_eq_getElem hi1]; rfl)
    rw [hmsEq]
  have hStoreC : Ix.Kernel.Open.StoreInv env_ctors :=
    (blockRoute_storeInv_ctors judgeFrames_rulesJ hStore₀ hctorsNd hmemsNd hInd rfl hCtors).1
  have hThmC : Ix.Kernel.ThmLevels env_ctors :=
    thmLevels_consBlockCtors (thmLevels_consBlockInds hThm₀)
  have hArC : Ix.Kernel.StoreAr env_ctors := by
    have hndCFlat : ((p.members.map (·.ctors.map (·.1.name))).flatten).Nodup := by
      have h1 : (p₀.allCtors.map (·.1.name)) =
          (p.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
        simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def, p, p₁,
          BlockShape.withSorts_members]
      rwa [← h1]
    exact (storeArR_consBlockCtors (storeArR_consBlockInds hAr₀ hmemsNd hInd) hndCFlat
      hCtors hlenCvTas).toStoreAr
  have hstreamSlotsT : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (slotAddr : ByteAddr),
        rcS.cvR.levelParams.length < 4294967296 ∧
        env_ctors.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann env_ctors 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve env_ctors = true ∧
        (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
        ScopedRecSlotFacts calls rcR blockR recBlockR originalsR flatR ownR familyR countR npR bnlR offR
            j slotAddr hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, npR, ni, countR, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rcR blockR recBlockR originalsR familyR ptr countR npR bnlR offR
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (rcS.cvR.levelParams.length : F) ∧
            ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j rcS tyA hrcS htyA
    obtain ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8, hann, h9, h10, h11, h12⟩ :=
      hstreamSlots j rcS tyA hrcS htyA
    have hdisj : env₁ = env_ctors → (T_ctors.union T_pos).ann env₁ 0 rcS.cvR.type = none :=
      fun heq => mkCtors_union_pos_ann_none_of_env_eq hyps.hT_pos_ann hlenCtorsForall heq rcS.cvR.type
    exact ⟨slotAddr, h1, h3, h4, h5, h6, h7, h8,
      composeStageOracles_ann_env_ctors_recs hne02 hdisj hann, h9, h10, h11, h12⟩
  have hRec : checkBlockRec (oracleOps T) env_ctors p
      (blockNestedBit p.toBlockShape (outss.map (·.map (·.1))))
      ctx.params st.ctorNfs.toList rd Ms (Declared.block data es) cvTas = .ok out :=
    checkBlockRec_of_scopedRecSlots hT hyps.hread hyps.helim hpMembersShape hrecsLen htyAsLen
      hpLpsShape hpLargeShape helimParam hyps.hdelta hrecParams hunres hown hrecNd hlargeRes
      hStoreC hThmC hArC hrcR hef₂ hlf₂ hgood₂ hstreamSlotsT hnfs hctorsR hminors hformers hpre hrecTys hrulesR
      (fun j entry hentry => hmajorSlots j entry (Or.inl hentry))
  have hStored : StoredRecsRun env_ctors.find? p.toBlockShape rd
      (Declared.block data es) out out' :=
    storedRecsRun_of_member_ruleK_false hesOutLen hout'Len hnoK (fun j e g x he hg hx =>
      let ⟨h1, h2, _, _, h3, h4, h5⟩ := hstoredSlots j e g x he hg hx
      ⟨h1, h2, h3, h4, h5⟩)
  obtain ⟨_, _, _, _, _, _, hout'MapNames, hout'At⟩ := hStored.inv
  have hFire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules env_ctors.find? (·.constsResolve env_ctors) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert := by
    have hrecTysRun := classRecTysOk_run hrecTys
    have hrulesRun := classRecsRulesOk_run hrulesR
    intro j entry hentry
    obtain ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
      hbound, hrP_eq, hmI_eq, hrepPos, hmaj, hmemB, hauxB⟩ := hmajorSlots j entry (Or.inr hentry)
    have hEntryPerm : entry.1.levelParams.Perm (List.range entry.1.levelParams.length) := by
      have hjOut' : j < out'.length := (List.getElem?_eq_some_iff.mp hentry).1
      have hjOut : j < out.length := hout'Len ▸ hjOut'
      have hjR : j < p.toBlockShape.recs.length := by
        rw [hrecsLen, hesOutLen]; exact hjOut
      obtain ⟨c0, cvG, hc0, hG0, ⟨T0⟩⟩ := hrecTysRun.2 j _ (List.getElem?_eq_getElem hjR)
      obtain ⟨rhss0, ho0, _⟩ := hrulesRun.2 j cvG c0 hG0 hc0
      obtain ⟨_, x', _, hx', _, _, hlpX, _, _, _⟩ := hout'At j _ ho0
      obtain rfl : entry = x' := Option.some.inj (hentry.symm.trans hx')
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcvEq⟩ := classConstOk_inv T0.hcv
      have hlpEq : cvG.levelParams = p.toBlockShape.recs[j].cvR.levelParams := by
        simpa using congrArg ConstantVal.levelParams hcvEq
      rw [hlpX, hlpEq, hrecParams _ (List.getElem_mem hjR)]
      exact recLps_perm_range (delta == 1) m0.raw.lvls
    exact tgtStoredRules_fire_ne_inert_of_scopedMajor hef₂ hlf₂ hgood₂ hbound hEntryPerm hrP_eq hmI_eq
      hrepPos hmaj hmemB hauxB
  -- Stage 5: Projection tables
  set env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p.toBlockShape 0 out' env_ctors
  have hout'Fresh : ∀ o ∈ out', env_ctors.find? o.1.name = none := by
    intro o ho
    have hmem : o.1.name ∈ out.map (·.1.name) := by
      rw [← hout'MapNames]; exact List.mem_map_of_mem ho
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    rw [← hgn]; exact houtFresh g hg
  have hout'NonAux : ∀ o ∈ out', Decl.NonAuxKey o.1.name := by
    intro o ho
    have hmem : o.1.name ∈ out.map (·.1.name) := by
      rw [← hout'MapNames]; exact List.mem_map_of_mem ho
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hmem
    rw [← hgn]; exact houtNonAux g hg
  have hout'Nt : ∀ o ∈ out', ∀ T : Key .anon, o.1.name ≠ projTableName T :=
    fun o ho => ne_projTableName_of_nonAuxKey (hout'NonAux o ho)
  have hext₃ : EnvExt env_ctors env_recs :=
    envExt_consBlockRecsT_of_fresh hout'Fresh hout'Nt
  have hfreshAux_env₃ : ∀ m ∈ data,
      (∀ j, env_recs.find? (projFnName m.key j) = none) ∧
      env_recs.find? (projTableName m.key) = none := by
    intro m hm
    have hciMem : ConstantInfo.indInfo m.cv {} ∈ Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    have hna : Decl.NonAuxKey m.key := hnames _ hciMem
    have hfr : cS.env.find? m.key = none := hfresh m hm
    exact ⟨fun j => auxKey_fresh_of_auxRootSynced hyps.hauxSynced hcvTasNonAux hctorsAsNonAux
        hout'NonAux hna hfr (.projFn j),
      auxKey_fresh_of_auxRootSynced hyps.hauxSynced hcvTasNonAux hctorsAsNonAux
        hout'NonAux hna hfr .projTable⟩
  have hlenCtorsAs := hCtors.1
  have hlenSortsss := hCtors.2.1
  have hlenZip : (p.members.zip cvTas).length = p.members.length := by
    rw [List.length_zip, hlenCvTas, Nat.min_self]
  rw [hlenZip] at hlenCtorsAs hlenSortsss
  have hlenMemberSorts : p.memberSorts.length = p.members.length := by
    simp only [p, BlockParts.complete_toBlockShape, p₁,
      BlockShape.withSorts_memberSorts, BlockShape.withSorts_members]
    rw [hpMembers]
    simp [cvsRest, hrestOk.length_eq]
  have hmemEq_entries :
      (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        data.map Member.key := by
    have hlenRhs : (ctorsAs.zip (sortsssT.zip p.memberSorts)).length = p.members.length := by
      simp [hlenCtorsAs, hlenSortsss, hlenMemberSorts]
    have hfst := zip_map_fst_e2e hlenRhs.symm
    have hmap : (p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map (·.1.cvT.name) =
        ((p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts))).map Prod.fst).map (·.cvT.name) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfst, hpMembersP]
    simp [List.map_map, Function.comp_def, Member.shape, Member.cv]
  have hctorsLps_p : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, c.1.levelParams = p.lps := by
    intro ms hms c hc
    have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
    have hms0 : ms ∈ p₀.members := by
      simpa [p, BlockParts.complete_members, p₁, BlockShape.withSorts_members] using hms
    have hmemAll : c ∈ p₀.toBlockShape.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map_of_mem hms0, hc⟩
    have hlpsP : p.lps = p₀.lps := rfl
    rw [hlpsP]
    exact (hshapeOk.2.2.2.2.2.1 c hmemAll).1
  obtain ⟨env₂, hTables⟩ :=
    checkBlockTables_of_ordinary (p := p.toBlockShape) (env := env_recs)
      (entries := p.members.zip (ctorsAs.zip (sortsssT.zip p.memberSorts)))
      (by rw [hmemEq_entries]; exact hmemNd)
      (fun e he => by
        have hmem : e.1.cvT.name ∈ data.map Member.key := by
          rw [← hmemEq_entries]; exact List.mem_map_of_mem he
        obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hmem
        rw [← hmk]
        exact hfreshAux_env₃ m hm)
      (fun ms cA sorts s hmemE _hnIdx0 => by
        obtain ⟨idx, hidxE, hgetE⟩ := List.mem_iff_getElem.mp hmemE
        have hidxM : idx < p.members.length := by
          simp only [List.length_zip] at hidxE; omega
        have hidxC : idx < ctorsAs.length := by omega
        have hmsEq : p.members[idx]'hidxM = ms := by
          have h1 := congrArg Prod.fst hgetE
          simpa using h1
        have hcsEq : ctorsAs[idx]'hidxC = [cA] := by
          have h1 := congrArg (fun x => x.2.1) hgetE
          simpa using h1
        have hcAMem : cA ∈ ctorsAs[idx]'hidxC := by rw [hcsEq]; exact List.mem_cons_self
        have hcsMem : ctorsAs[idx]'hidxC ∈ ctorsAs := List.getElem_mem hidxC
        obtain ⟨hcvWf_fv, hcvWf_lp, hcvWf_res, hcvWf_bd⟩ := hctorsAsWf _ hcsMem cA hcAMem
        have hiZ : idx < (p.members.zip cvTas).length := by rw [List.length_zip]; omega
        obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hiZ)
        have hcs'Eq : cs' = [cA] :=
          Option.some.inj (hcs'.symm.trans ((List.getElem?_eq_getElem hidxC).trans (by rw [hcsEq])))
        subst hcs'Eq
        have hmsCtLen : ms.ctors.length = 1 := by
          have h1 := hdeclC.1
          simp only [List.getElem_zip, hmsEq] at h1
          exact h1.symm
        obtain ⟨c0, hc0Eq⟩ : ∃ c0, ms.ctors = [c0] := by
          cases h : ms.ctors with
          | nil => simp [h] at hmsCtLen
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp [h] at hmsCtLen
        have hc0At : ((p.members.zip cvTas)[idx]'hiZ).1.ctors[0]? = some c0 := by
          simp [List.getElem_zip, hmsEq, hc0Eq]
        obtain ⟨hnF_eq, _, _, hrun⟩ := hdeclC.2.2 0 c0 cA hc0At rfl
        have hcALps : cA.1.levelParams = p.lps :=
          (constantValCheckJ_props_e2e hrun.1).2.1.trans
            (hctorsLps_p ms (hmsEq ▸ List.getElem_mem hidxM) c0 (by rw [hc0Eq]; exact List.mem_cons_self))
        obtain ⟨cbs, cbody, hst, _⟩ := hrun.2.1
        have hstripSome : (cA.1.type.stripPis (p.nP + cA.2)).isSome = true := by
          rw [hnF_eq, hst]; rfl
        have hcvIdx : idx < cvTas.length := hlenCvTas.symm ▸ hidxM
        have hnameEq : (cvTas[idx]'hcvIdx).name = ms.cvT.name := by
          have h1 := congrArg (fun l => l[idx]?) hcvTasNames
          have hidx0 : idx < p₀.members.length := by
            have : p.members.length = p₀.members.length :=
              congrArg List.length (hpMembersP.trans hpMembers.symm)
            omega
          simp only [List.getElem?_map, List.getElem?_eq_getElem hcvIdx,
            BlockShape.memberNames, List.getElem?_eq_getElem hidx0, Option.map_some,
            Option.some.injEq] at h1
          have hms0 : p₀.members[idx]'hidx0 = ms := by
            rw [← hmsEq]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem hidx0, ← List.getElem?_eq_getElem hidxM,
                hpMembers, hpMembersP])
          rw [h1, hms0]
        have hci : env₁.find? ms.cvT.name =
            some (.indInfo (cvTas[idx]'hcvIdx) (blockCapsAt p₁ (0 + idx) isRec)) := by
          rw [← hnameEq]
          exact consBlockInds_find?_at (p₁ := p₁) (isRec := isRec) (i := 0) (env := cS.env)
            hcvTasNd (List.getElem?_eq_getElem hcvIdx)
        exact ⟨hstripSome, hcvWf_fv, hcALps ▸ hcvWf_lp,
          constsResolve_of_envExt_e2e (hext₂.trans hext₃) _ hcvWf_res, hcvWf_bd,
          Option.isSome_iff_exists.mpr ⟨_, (hext₂.trans hext₃).find hci⟩⟩)
  have hcvCheckAll : List.Forall₂ (fun m cvTa => ConstantValCheckJ rulesJ cS.env m.cvT cvTa)
      p₀.members cvTas := by
    have hmemCons : p₀.members = m0.shape :: dataRest.map Member.shape := by
      simpa [data, List.map_cons] using hpMembers
    rw [hmemCons]
    have hcvCheckOfCore : ∀ {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level},
        FormerCore cS.env p₀.nP ms tyA s →
        ConstantValCheckJ rulesJ cS.env ms.cvT { ms.cvT with type := tyA } := by
      intro ms tyA s hc
      obtain ⟨bs', hst'⟩ := hc.stripPis_ann
      have hsp : isSortOrPi tyA = true := isSortOrPi_of_stripPis_sort hst'
      obtain ⟨stype, hinf⟩ := hc.typed
      obtain ⟨u₀, rfl⟩ := Infer.sort_of_sortOrPi hinf hsp
      exact ⟨tyA, ⟨by simp [hc.fresh], hc.notReserved, hc.notProjFn, hc.lpsNodup,
        hc.bounded, hc.noFvar, hc.ann, hc.lpsAnn, hc.constsResolve,
        .sort u₀, u₀, hinf, Red.refl⟩, rfl⟩
    refine List.Forall₂.cons (hcvCheckOfCore h0Ok) ?_
    have hlenR : (dataRest.map Member.shape).length = annsRest.length := hrestOk.length_eq
    refine list_forall₂_of_getElem_e2e (by simp [cvsRest, List.length_zipWith, hlenR]) fun i hi1 hi2 => ?_
    have hiA : i < annsRest.length := by omega
    have hfi := list_forall₂_getElem_e2e hrestOk i hi1 hiA
    simpa [cvsRest] using hcvCheckOfCore hfi
  have hrecHeaders : ∀ (j : Nat) (e : Eliminator)
      (x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out'[j]? = some x →
        e.rules.length = x.2.1.ctors.length ∧
        ∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
          e.rules[k]? = some r → x.2.1.ctors[k]? = some ct →
            r.ctor = ct.1.name ∧ r.nfields = ct.2 := by
    intro j e x he hx
    have hjOut' : j < out'.length := (List.getElem?_eq_some_iff.mp hx).1
    have hjOut : j < out.length := hout'Len ▸ hjOut'
    obtain ⟨_, _, hlenCt, hhdr, hMx, _, _⟩ :=
      hstoredSlots j e (out[j]'hjOut) x he (List.getElem?_eq_getElem hjOut) hx
    rw [hMx]
    exact ⟨hlenCt, hhdr⟩
  have hparts' : blockParts? p₀.nP (Declared.block data es) = some p₀ := by
    rw [hpNP]; exact hparts
  let kinds : List (List (List NestFieldKind)) := outss.map (fun os => os.map (fun o => o.1))
  let nfs : List (List (Expr .anon)) := outss.map (fun os => os.map (fun o => o.2))
  have hPos' : checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find?
      p cvTas ctorsAs = .ok (kinds, nfs, pos) := hPos
  have hRec' : checkBlockRec (oracleOps T) (consBlockCtors p.nP ctorsAs env₁) p
      (blockNestedBit p.toBlockShape kinds) ctx.params st.ctorNfs.toList rd Ms
      (Declared.block data es) cvTas = .ok out := hRec
  have hMemFree' : Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok := hMemFree
  exact ⟨p₀, env₂, hparts, ⟨p₀, hparts', hctorsNd, hmemsNd, oracleOps T, opsJudged_oracleOps hT,
    semanticEqLvl, semanticEqLvl_sound, rootFuel, seedFuel, isRec, env₁, cvTas, p₁, p,
    ctorsAs, sortsssT, ctx, holes, rd, Ms, kinds, nfs,
    pos, st, isorts, out, out', hInd, hcvCheckAll, rfl, hCtors, hCtx, hCls, hPos', hSeeds,
    rfl, hIdxSortsT, hRec', hStored, hrecHeaders, hFire, hTables, hMemFree'⟩⟩

/-- Scoped end-to-end family-step bridge parameterized over `cS` (e.g. `noBlockProjScopedCtx`) and
`T_pos` (e.g. `mkPosOraclePinned`). -/
structure UniformFamilyEndToEndBridgeScoped (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop where
  step : ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    ∃ (cS : ScopedCtx) (_ : cS.TableKeyed)
      (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator)
      (delta : Nat)
      (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
      (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
      (T_pos : OracleTables)
      (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)),
      cS.env = env ∧
      OrdinaryEndToEndHypsScoped cS calls b₀ bRec ptrBlk m0 dataRest es delta
        annPinC infPinC srtPinC T_pos annPinR ∧
      ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀) ∧
      (∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
        ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x) ∧
      (∀ (p₀ : BlockParts .anon) (env₂ : Env .anon),
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        BlockRouteJWithFidelity env (m0 :: dataRest) es p₀.nP env₂ →
        ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
          ∃ ci, env₂.find? ci₀.name = some ci ∧ StoredAs ci ci₀)

/-- Discharges `UniformFamilyStep.{u}` directly from `UniformFamilyEndToEndBridgeScoped`. -/
theorem uniformFamilyStep_of_endToEnd_scoped {calls : List (Call F)} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hB : UniformFamilyEndToEndBridgeScoped.{u} calls t envT E₀ A c rb crb) :
    UniformFamilyStep.{u} t envT E₀ A c rb crb := by
  intro env hext hinv hrefs hfreshA hfreshRb
  obtain ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta,
    annPinC, infPinC, srtPinC, T_pos, annPinR,
    henvEq, hyps, hblockNd, hblockReads, hblockNames, hstored⟩ :=
    hB.step env hext hinv hrefs hfreshA hfreshRb
  have hnames : ∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name :=
    nonAuxKey_of_readsBlock hyps.hread
  have hunpin : basisPinHit (Declared.block (m0 :: dataRest) es) = none :=
    basisPinHit_of_readsBlock hyps.hread
  have hStore₀ : Ix.Kernel.Open.StoreInv cS.env := by rw [henvEq]; exact hinv.storeInv.store
  have hex₀ : UniformEtaExtra cS.env := by rw [henvEq]; exact hinv.etaExtra
  have hlv₀ : Ix.Kernel.ThmLevels cS.env ∧ Ix.Kernel.Model.StoreArR cS.env := by
    rw [henvEq]; exact hinv.lvClauses
  obtain ⟨p₀, env₂, hparts, hrouteF⟩ :=
    @ordinaryFamilyStep_endToEnd_blockRouteWithFidelity_scoped cS hTK calls b₀ bRec ptrBlk m0 dataRest es delta
      annPinC infPinC srtPinC T_pos annPinR hStore₀ hex₀ hlv₀.1 hlv₀.2 hyps
  rw [henvEq] at hrouteF
  have hroute := hrouteF.toBlockRouteJ
  obtain ⟨new, rfl, hndNew, hfreshNew, hreads, hciNames⟩ :=
    blockRouteJ_family_decomp hroute hfreshA hfreshRb hblockReads hblockNames
      (hstored p₀ env₂ hparts hrouteF)
  exact ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_blockRoute hinv hnames hunpin hroute hndNew hfreshNew, hreads, hciNames⟩

#guard_kernel_axioms IxVM_A.Ordinary.blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStep_endToEnd_blockRouteWithFidelity_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyStep_of_endToEnd_scoped
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
