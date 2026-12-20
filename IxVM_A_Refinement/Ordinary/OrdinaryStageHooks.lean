import IxVM_A_Refinement.Ordinary.OrdinaryFamilyDischarge
import IxVM_A_Refinement.Ordinary.ReturnHead
import IxVM_A_Refinement.Decl.DeclInvM
import IxVM_A_Refinement.Decl.NativeRec
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonCtor
import IxVM_A_Refinement.Claim.TopSeed

/-! # Stage-Hook Discharges for `OrdinaryFamilyStageHooks`

Discharges the fields of `IxVM_A.Ordinary.OrdinaryFamilyStageHooks` (defined in
`OrdinaryFamilyDischarge.lean`, feeding `uniformFamilyEndToEndBridge_of_ordinaryGate`) from an
authenticated ordinary gate (`OrdinaryGateAt`, `OrdinaryFamRecRecord`, `RunStore`,
`HashedRecordsStored`, `Bounded`, `t.check = .ok ()`, `InLogic`, `CheckedOriginals`, and
an observed `KernelModeled::check_family` call at the gate's `(rc, block, locator, mid)` with
`Core.RCRep`), and isolates the remaining context/stage hooks into `OrdinaryStageResidual`:

1. **Syntactic bounds, `EndsAt`, `Returns`, and constructor closure (`readsBlock_syntactic_facts`)**:
   discharges `hends`, `hret`, `hmemLt`, `hctorLt`, `hrecLt`, and `hctorsClosed` unconditionally.
2. **Recursor `Reads` discharge (`declaredBlock_reads_rec`)**:
   discharges `OrdinaryFamilyStageHooks.recReads`, connecting `Declared.RecInput` to
   `IxVM.Consistency.RecReads` (`familyKey` via `KernelModeled::check_carriers`, `majorKey` via
   `KernelModeled::rec_major_pins`, `IndKeyAt` via `LoadedReads.iprj_canonical`, and `InLogic`
   of auxiliary container blocks via `Guard.BlockReach.convExpr_keysIn` + `¬ OutsideLogicAt`).
3. **Classical oracle pin soundness (`emptyOraclePins_sound`)**:
   discharges all five oracle-pin soundness fields (`hAnnPinC`, `hInfPinC`, `hInfSortPinC`,
   `hSrtPinC`, `hAnnPinR`).
4. **Stage 1 discharge (`ordinaryStage1_discharge`)**:
   discharges `hstage1` completely via `ExtractBlockTrace.extract_check_family`,
   `OriginalRows.originalRows`, `role_ctx_without_axioms_rcRep`, `ElimSpine.endOfSort`,
   and `DeclaredMembers`.
5. **Projection-table freshness from `Decl.AuxRootSynced` (`projTable_fresh_of_auxRootSynced`)**:
   proves that `Decl.AuxRootSynced env` + member freshness suffices for `checkBlockTables`
   projection-table freshness (`env_recs.find? (projTableName ms.cvT.name) = none`).
6. **Stage 1–4 hook discharges & `OrdinaryStageResidual` assembly**:
   discharges `hnewLoads₁` (`ordinaryNewLoads1_discharge` via `newLoads_consBlockInds`),
   `hstage2` (`ordinaryStage2_discharge`), `hnewLoads₂` (`ordinaryNewLoads2_discharge` via
   `newLoads_consBlockCtors`), Stage 3 `AuxClassesTrace` / `hprojUnique` / `LevelParam.nodup` /
   `stripPis` / `occDeep` (`stage3_aux_and_projUnique`, `ordinaryStage3_facts`), and Stage 4
   metadata / bounds / `Nodup` / `RCRep` / `ScopedRecSlotFacts` / freshness / `NewRecEnvFacts` /
   `NewRecLoads` / Stage 5 constructor typing & return facts (`ordinaryStage4_discharge`),
   leaving only the narrow residual obligations in `OrdinaryStageResidual`.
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
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  load_cell load_cell_ne loadValue_enum_cell)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open Declared (Member Eliminator FieldRow)

/-! ## Shared helpers -/

private theorem heap_extends_snoc_ord {h h' : Heap F} {v : SV}
    (heq : h' = h ++ [v]) : Heap.Extends h h' := by
  subst heq
  exact ⟨[v], rfl⟩

/-- Lightweight trace of `KernelModeled::block_elim` for Stage 1 extraction. -/
private structure StageBlockElimTrace (rc typeAddrs : SV) (h : Heap F) (bnl off : SV)
    (h' : Heap F) (cs : List (Call F)) : Type where
  t0 : SV
  restPtr : SV
  ptr : SV
  ty : SV
  np : SV
  ni : SV
  w1 : SV
  w2 : SV
  w3 : SV
  w4 : SV
  npni : SV
  lvl0 : SV
  rPeers : SV
  h₁ : Heap F
  h₁' : Heap F
  h₂ : Heap F
  h₃ : Heap F
  csCi : List (Call F)
  csLvl : List (Call F)
  csPeers : List (Call F)
  ldCons : loadValue h typeAddrs = .ok (.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons" [t0, restPtr])
  obsCi : ObsFn W "Ingress::get_ci" [t0] h ptr h₁ csCi
  ldInd : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
    [bnl, ty, np, ni, w1, w2, w3, w4])
  hadd : Aiur.evalBinOp .add np ni = .ok npni
  obsLvl : ObsFn W "KernelCheck::get_result_sort_level"
    [rc, ty, npni, .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») h₁.length] h₁' lvl0 h₂ csLvl
  obsPeers : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, bnl, lvl0] h₂ rPeers h₃ csPeers
  subCi : ∀ cl ∈ csCi, cl ∈ cs
  subPeers : ∀ cl ∈ csPeers, cl ∈ cs
  ext₁ : Heap.Extends h h₁
  ext₁' : Heap.Extends h₁ h₁'
  ext₂ : Heap.Extends h₁' h₂

private theorem StageBlockElimTrace.extToPeers {rc typeAddrs bnl off : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : StageBlockElimTrace rc typeAddrs h bnl off h' cs) : Heap.Extends h tr.h₂ :=
  tr.ext₁.trans (tr.ext₁'.trans tr.ext₂)

private theorem extractStageBlockElim {rc typeAddrs bnl off : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::block_elim" [rc, typeAddrs] h (.tuple [bnl, off]) h' cs) :
    Nonempty (StageBlockElimTrace rc typeAddrs h bnl off h' cs) := by
  match Obs.«KernelModeled::block_elim».obs ev with
  | .run (ld11 := ldCons) (ev43 := obsCi) (ld37 := ldInd) (op147 := hadd)
      (hm159 := allocNil) (ev115 := obsLvl) (ev176 := obsPeers) (he213 := hr)
      (he241 := hh) (hc242 := hcs) .. =>
    have hpair := Aiur.Value.tuple.inj hr
    simp only [List.cons.injEq, and_true] at hpair
    obtain ⟨hbnl, hoff⟩ := hpair
    subst hbnl hoff hh
    exact ⟨{
      t0 := _, restPtr := _, ptr := _, ty := _, np := _, ni := _,
      w1 := _, w2 := _, w3 := _, w4 := _, npni := _, lvl0 := _, rPeers := _,
      h₁ := _, h₁' := _, h₂ := _, h₃ := _,
      csCi := _, csLvl := _, csPeers := _,
      ldCons := ldCons
      obsCi := obsCi
      ldInd := ldInd
      hadd := hadd
      obsLvl := obsLvl
      obsPeers := obsPeers
      subCi := fun cl hcl => by rw [hcs]; simp [hcl]
      subPeers := fun cl hcl => by rw [hcs]; simp [hcl]
      ext₁ := obsCi.heap_extends
      ext₁' := heap_extends_snoc_ord allocNil
      ext₂ := obsLvl.heap_extends
    }⟩

/-- Lightweight trace of `KernelModeled::check_family` exposing the stage observations
used by `declaredBlock_reads_rec`, `ordinaryStage1_discharge`, `stage3_aux_and_projUnique`,
and `stage4_recs_meta_and_slots`. -/
private structure StageFamilyTrace (rc block recBlock : SV) (h : Heap F) (r : SV) (h' : Heap F)
    (cs : List (Call F)) : Type where
  clean : SV
  members : SV
  sharing : SV
  refs : SV
  univs : SV
  annotations : SV
  np : SV
  originals : SV
  bnl : SV
  off : SV
  rOrig : SV
  recs : SV
  candidate : SV
  flat : SV
  n : SV
  rNoRole : SV
  params : SV
  blockLevel : SV
  classes : SV
  rAux : SV
  own : SV
  h₁ : Heap F
  h₂ : Heap F
  h₃ : Heap F
  h₄ : Heap F
  h₅ : Heap F
  h₆ : Heap F
  h₇ : Heap F
  h₈ : Heap F
  h₉ : Heap F
  h₁₀ : Heap F
  h₁₁ : Heap F
  h₁₂ : Heap F
  h₁₃ : Heap F
  h₁₄ : Heap F
  h₁₅ : Heap F
  h₁₆ : Heap F
  h₁₇ : Heap F
  h₁₈ : Heap F
  h₁₈' : Heap F
  h₁₉ : Heap F
  h₂₀ : Heap F
  h₂₁ : Heap F
  h₂₂ : Heap F
  h₂₃ : Heap F
  h₂₄ : Heap F
  csClean : List (Call F)
  csLoad : List (Call F)
  csOrigAddrs : List (Call F)
  csBlockElim : List (Call F)
  csOriginals : List (Call F)
  csFamilyRecs : List (Call F)
  csNestedAux : List (Call F)
  csLt1 : List (Call F)
  csLenRecs : List (Call F)
  csNoRole : List (Call F)
  csAuxClasses : List (Call F)
  csGenRecs : List (Call F)
  obsClean : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h clean h₁ csClean
  obsLoad : ObsFn W "Ingress::load_verified_constant" [block] h₂
    (.construct "Ixon::Constant" "Mk"
      [.construct "Ixon::ConstantInfo" "Muts" [members], sharing, refs, univs, annotations]) h₃ csLoad
  obsOrigAddrs : ObsFn W "Ingress::build_recur_addrs" [members, block] h₆ originals h₇ csOrigAddrs
  obsBlockElim : ObsFn W "KernelModeled::block_elim" [clean, originals] h₈ (.tuple [bnl, off]) h₉ csBlockElim
  blockElimTrace : StageBlockElimTrace clean originals h₈ bnl off h₉ csBlockElim
  obsOriginals : ObsFn W "KernelModeled::check_originals"
    [clean, block, originals, np, bnl, .field 0] h₉ rOrig h₁₀ csOriginals
  obsFamilyRecs : ObsFn W "KernelModeled::family_recs" [recBlock] h₁₀ recs h₁₁ csFamilyRecs
  obsNestedAux : ObsFn W "KernelModeled::check_nested_aux" [block, candidate, off] h₁₂ flat h₁₃ csNestedAux
  obsLt1 : ObsFn W "UInt32::less_than_fields" [.field 1, n] h₁₄ (.field 1) h₁₅ csLt1
  obsLenRecs : ObsFn W Obs.Names.«Lists::length<&[Field; 32]>» [recs] h₁₅ n h₁₆ csLenRecs
  obsNoRole : ObsFn W "KernelModeled::assert_no_role" [clean, recs] h₁₆ rNoRole h₁₇ csNoRole
  obsAuxClasses : ObsFn W "KernelModeled::check_auxiliary_classes" [clean, block, params, blockLevel, classes]
    h₂₁ rAux h₂₂ csAuxClasses
  obsGenRecs : ObsFn W "KernelModeled::check_generated_recs"
    [clean, block, recBlock, originals, flat, own, recs, recs, n, np, bnl, off, .field 0, .field 0]
    h₂₄ r h' csGenRecs
  subLoad : ∀ cl ∈ csLoad, cl ∈ cs
  subBlockElim : ∀ cl ∈ csBlockElim, cl ∈ cs
  subOriginals : ∀ cl ∈ csOriginals, cl ∈ cs
  subFamilyRecs : ∀ cl ∈ csFamilyRecs, cl ∈ cs
  subNestedAux : ∀ cl ∈ csNestedAux, cl ∈ cs
  subGenRecs : ∀ cl ∈ csGenRecs, cl ∈ cs
  ext₁ : Heap.Extends h h₁
  ext₂ : Heap.Extends h₁ h₂
  ext₃ : Heap.Extends h₂ h₃
  ext₄ : Heap.Extends h₃ h₄
  ext₅ : Heap.Extends h₄ h₅
  ext₆ : Heap.Extends h₅ h₆
  ext₇ : Heap.Extends h₆ h₇
  ext₈ : Heap.Extends h₇ h₈
  ext₉ : Heap.Extends h₈ h₉
  ext₁₀ : Heap.Extends h₉ h₁₀
  ext₁₁ : Heap.Extends h₁₀ h₁₁
  ext₁₂ : Heap.Extends h₁₁ h₁₂
  ext₁₃ : Heap.Extends h₁₂ h₁₃
  ext₁₄ : Heap.Extends h₁₃ h₁₄
  ext₁₅ : Heap.Extends h₁₄ h₁₅
  ext₁₆ : Heap.Extends h₁₅ h₁₆
  ext₁₇ : Heap.Extends h₁₆ h₁₇
  ext₁₈ : Heap.Extends h₁₇ h₁₈
  ext₁₈' : Heap.Extends h₁₈ h₁₈'
  ext₁₉ : Heap.Extends h₁₈' h₁₉
  ext₂₀ : Heap.Extends h₁₉ h₂₀
  ext₂₁ : Heap.Extends h₂₀ h₂₁
  ext₂₂ : Heap.Extends h₂₁ h₂₂
  ext₂₃ : Heap.Extends h₂₂ h₂₃
  ext₂₄ : Heap.Extends h₂₃ h₂₄

private theorem StageFamilyTrace.extToOriginals {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : StageFamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₉ :=
  tr.ext₁.trans <| tr.ext₂.trans <| tr.ext₃.trans <| tr.ext₄.trans <|
  tr.ext₅.trans <| tr.ext₆.trans <| tr.ext₇.trans <| tr.ext₈.trans tr.ext₉

private theorem extractStageFamilyTrace {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_family" [rc, block, recBlock] h r h' cs) :
    Nonempty (StageFamilyTrace rc block recBlock h r h' cs) := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (ev_spdgszmw := obsClean) (ev_yqjbwijz := obsOrder) (ev_tffdhkaf := obsLoad)
      (ev601 := obsLenMembers) (ev634 := obsIndcCount)
      (ev664 := obsNparams) (ev_fhwfbkbu := obsOrigAddrs) (ev_srfmazjk := obsNoTypeRole)
      (ev_khhwlndz := obsBlockElim) (ev_gewhgzoi := obsOriginals)
      (ev_yqufphbw := obsFamilyRecs) (ev_sxtmabtd := obsFlatBlock)
      (ev_pwnldugi := obsNestedAux) (ev_wgrdxpxq := obsLenFlat)
      (ev_dowjzuoi := obsLt1) (heq_rkkyjofg := hlt1)
      (ev_qpbvzkmv := obsLenRecs) (heq_nogwvvze := hlenRecs)
      (ev_ursqbimm := obsNoRole) (ev_dhyobyei := obsFirst)
      (hm_vjnynkbf := allocNilLvl) (ev_hfldupyl := obsBlockLevel)
      (hm_mpzffpar := allocNilParams) (ev_jklmnquz := obsPeelParams)
      (sg_amvlpzzv := segClasses) (ev_vyyljjue := obsLenClasses)
      (ev_fjigjolm := obsAuxClasses) (ev_txlftlfq := obsFamilyRefs)
      (ev_mijgdqjt := obsOwnParams) (ev_eyycsyxm := obsGenRecs) (hc1474 := hcs) .. =>
    rw [hlt1] at obsLt1
    rw [hlenRecs] at obsLenRecs
    obtain ⟨trElim⟩ := extractStageBlockElim obsBlockElim
    exact ⟨{
      clean := _, members := _, sharing := _, refs := _, univs := _, annotations := _,
      np := _, originals := _, bnl := _, off := _, rOrig := _, recs := _,
      candidate := _, flat := _, n := _, rNoRole := _, params := _, blockLevel := _, classes := _, rAux := _, own := _,
      h₁ := _, h₂ := _, h₃ := _, h₄ := _, h₅ := _, h₆ := _, h₇ := _, h₈ := _, h₉ := _,
      h₁₀ := _, h₁₁ := _, h₁₂ := _, h₁₃ := _, h₁₄ := _, h₁₅ := _, h₁₆ := _, h₁₇ := _,
      h₁₈ := _, h₁₈' := _, h₁₉ := _, h₂₀ := _, h₂₁ := _, h₂₂ := _, h₂₃ := _, h₂₄ := _,
      csClean := _, csLoad := _, csOrigAddrs := _, csBlockElim := _, csOriginals := _, csFamilyRecs := _,
      csNestedAux := _, csLt1 := _, csLenRecs := _, csNoRole := _, csAuxClasses := _, csGenRecs := _,
      obsClean := obsClean
      obsLoad := obsLoad
      obsOrigAddrs := obsOrigAddrs
      obsBlockElim := obsBlockElim
      blockElimTrace := trElim
      obsOriginals := obsOriginals
      obsFamilyRecs := obsFamilyRecs
      obsNestedAux := obsNestedAux
      obsLt1 := obsLt1
      obsLenRecs := obsLenRecs
      obsNoRole := obsNoRole
      obsAuxClasses := obsAuxClasses
      obsGenRecs := obsGenRecs
      subLoad := fun cl hcl => by rw [hcs]; simp [hcl]
      subBlockElim := fun cl hcl => by rw [hcs]; simp [hcl]
      subOriginals := fun cl hcl => by rw [hcs]; simp [hcl]
      subFamilyRecs := fun cl hcl => by rw [hcs]; simp [hcl]
      subNestedAux := fun cl hcl => by rw [hcs]; simp [hcl]
      subGenRecs := fun cl hcl => by rw [hcs]; simp [hcl]
      ext₁ := obsClean.heap_extends
      ext₂ := obsOrder.heap_extends
      ext₃ := obsLoad.heap_extends
      ext₄ := obsLenMembers.heap_extends
      ext₅ := obsIndcCount.heap_extends
      ext₆ := obsNparams.heap_extends
      ext₇ := obsOrigAddrs.heap_extends
      ext₈ := obsNoTypeRole.heap_extends
      ext₉ := obsBlockElim.heap_extends
      ext₁₀ := obsOriginals.heap_extends
      ext₁₁ := obsFamilyRecs.heap_extends
      ext₁₂ := obsFlatBlock.heap_extends
      ext₁₃ := obsNestedAux.heap_extends
      ext₁₄ := obsLenFlat.heap_extends
      ext₁₅ := obsLt1.heap_extends
      ext₁₆ := obsLenRecs.heap_extends
      ext₁₇ := obsNoRole.heap_extends
      ext₁₈ := obsFirst.heap_extends
      ext₁₈' := (heap_extends_snoc_ord allocNilLvl).trans
        (obsBlockLevel.heap_extends.trans (heap_extends_snoc_ord allocNilParams))
      ext₁₉ := obsPeelParams.heap_extends
      ext₂₀ := by
        match segClasses with
        | .n0 (he_mbothnfu := hh) .. => rw [hh]
        | .other (ev_dnmtlibl := evRec) .. => exact evRec.heap_extends
      ext₂₁ := obsLenClasses.heap_extends
      ext₂₂ := obsAuxClasses.heap_extends
      ext₂₃ := obsFamilyRefs.heap_extends
      ext₂₄ := obsOwnParams.heap_extends
    }⟩

private theorem not_hashConflict_of_runStore {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) : ¬ HashConflict calls := by
  rintro ⟨_, _, hx, hy, hne, heq⟩
  exact hne (hS.hashed_inj hx hy heq)

private theorem same_bytes_of_noConflict {calls : List (Call F)} (unique : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (heq : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun hne => unique ⟨x, y, hx, hy, hne, heq⟩

private theorem declaredMembers_length' {t : RoleTable} {env : Ixon.Env} {b : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat}
    {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))} {data : List Member}
    (h : Declared.DeclaredMembers t env b c ms i inds rows data) :
    data.length = inds.length ∧ rows.length = inds.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem declaredMembers_getElem' {t : RoleTable} {env : Ixon.Env} {b : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat}
    {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))} {data : List Member}
    (h : Declared.DeclaredMembers t env b c ms i inds rows data) {j : Nat} {m : Member}
    (hm : data[j]? = some m) :
    ∃ ind ty xs, inds[j]? = some ind ∧
      m = Declared.fromRecord t b (i + j) ind ty xs ∧
      (exprReader t (fun x => env.blobs.get? x) c id (blockSelf t b ms)).read ind.typ = .ok ty ∧
      ind.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x) b c ms) = some xs := by
  have hjD : j < data.length := (List.getElem?_eq_some_iff.mp hm).1
  have hjI : j < inds.length := (declaredMembers_length' h).1 ▸ hjD
  let ind := inds[j]'hjI
  obtain ⟨ty, xs, hm', hty, hxs⟩ := h.atMember (List.getElem?_eq_getElem hjI)
  have hmEq : m = Declared.fromRecord t b (i + j) ind ty xs := Option.some.inj (hm.symm.trans hm')
  exact ⟨ind, ty, xs, List.getElem?_eq_getElem hjI, hmEq, hty, hxs⟩

private theorem mapM_option_length' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by simp at h; subst h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact congrArg Nat.succ (mapM_option_length' hxs)

private theorem mapM_option_getElem' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ {k : Nat} {x : α}, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = some y
  | [], _, _, _, _, hx => by simp at hx
  | x0 :: xs, _, h, k, x, hx => by
    rw [List.mapM_cons] at h
    cases hf : f x0 with
    | none => rw [hf] at h; cases h
    | some y0 =>
      rw [hf] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨y0, rfl, hf⟩
        | succ k' =>
          exact mapM_option_getElem' hxs hx

private theorem atSlots_length' {P : Nat → Ixon.Recursor → Eliminator → Prop}
    {xs : List Ixon.MutConst} {es : List Eliminator}
    (honly : ∀ m ∈ xs, ∃ r, m = .recr r) (h : Declared.AtSlots P xs es) :
    es.length = xs.length := by
  have h1 := congrArg List.length h.1
  simp only [List.length_map] at h1
  have hlenR : ∀ (l : List Ixon.MutConst),
      (∀ m ∈ l, ∃ r, m = .recr r) → (recordRows l).length = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m rest ih =>
      intro ho
      obtain ⟨r, rfl⟩ := ho m List.mem_cons_self
      exact congrArg Nat.succ (ih fun x hx => ho x (List.mem_cons_of_mem _ hx))
  rw [h1, hlenR xs honly]

private theorem rawOfRead_stage {calls : List (Call F)} {t : RoleTable}
    {blob : _root_.Address → Option ByteArray} {b : ByteAddr} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {nl : Nat} {e : Ixon.Expr}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {p : SV} {declared : KExpr}
    (ht : t.check = .ok ()) (cover : BlobCoverage calls blob)
    (hnl : nl < 4294967296) (hashed : Ingress.HashedPairs calls blobs)
    (raw : Ingress.RawConvExpr c.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
      c.univs.toList c.sharing.toList blobs h 4294967295 e p)
    (read : (exprReader t blob c id (blockSelf t (ixAddr b) ms)).read e = .ok declared)
    (bound : declared.looseBVarsBounded 0 = true)
    (defined : declared.allLevelParamsDefined (List.range nl) = true) :
    ∃ r ty, Decl.RawTmExact (Core.keyOf t) 0 ghost0 h 0 r ty p ∧
      r.eraseMeta = declared.eraseMeta := by
  have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
    intro x bs mem
    obtain ⟨hash, address⟩ := hashed (x, bs) mem
    have eq := cover bs hash
    rwa [address] at eq
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) c
      (Ix.Kernel.Reader.recParam (List.range nl)) (blockSelf t (ixAddr b) ms)).read e =
      .ok declared := by
    rw [Assembly.recParam_range]
    exact read
  obtain ⟨ctx, tbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) c
    (Ix.Kernel.Reader.recParam (List.range nl)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [ctx, tbl, ← List.take_length (l := c.sharing.toList)] at typed
  obtain ⟨r, ty, _, represented, _, trace⟩ :=
    raw.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range nl)
      (by simp) (by simpa using hnl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed bound defined
  have faithful := represented 0 ghost0
  rw [posOf_range_eq, posOf_range_eq] at faithful
  obtain ⟨plan, planRep⟩ := binderPlan faithful
  have htr := trace plan planRep []
  exact ⟨r, ty, faithful, Ingress.applyRawBinderTrace_eraseMeta declared htr⟩

/-- Observed `KernelModeled::check_modeled_block` + `KernelModeled::check_family` witness pinned
to the gate's `(A, rb)` pair, together with `Claim.RCLimRep` at the initial `rc` argument. -/
structure OrdinaryGateTrace (calls : List (Call F)) (t : RoleTable) (E₀ : Ixon.Env)
    (A rb : _root_.Address) (lim : Option Nat) : Type where
  bAddr : _root_.Address
  rcBlk : SV
  ptrBlk : SV
  locator : SV
  rFam : SV
  hBlkStart : Heap F
  hMid : Heap F
  hFamEnd : Heap F
  csFam : List (Call F)
  b₀ : ByteAddr
  bRec : ByteAddr
  callMem : (⟨"KernelModeled::check_modeled_block", [rcBlk, ptrBlk], hBlkStart⟩ : Call F) ∈ calls
  rcLimRep : Claim.RCLimRep t bAddr lim hBlkStart rcBlk
  locExt : Heap.Extends hBlkStart hMid
  ownerRef : AddressRef hBlkStart b₀ ptrBlk
  ownerEq : ixAddr b₀ = A
  recRef : AddressRef hMid bRec locator
  recEq : ixAddr bRec = rb
  subFam : ∀ cl ∈ csFam, cl ∈ calls
  obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid rFam hFamEnd csFam

theorem OrdinaryGateTrace.rcRep {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {lim : Option Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim) :
    Core.RCRep t lim htrace.hBlkStart htrace.rcBlk := by
  obtain ⟨tbl, htbl, hcases⟩ := htrace.rcLimRep.cases
  rcases hcases with ⟨n, rfl, hn, hl⟩ | ⟨rfl, hl⟩
  · exact ⟨tbl, .construct Core.addrMapEnum "Nil" [], _, hl, .inl ⟨n, rfl, hn, rfl⟩, htbl.toTableRep⟩
  · exact ⟨tbl, .construct Core.addrMapEnum "Nil" [], _, hl, .inr ⟨rfl, rfl⟩, htbl.toTableRep⟩

/-! ## Section 1: Syntactic bounds, `EndsAt`, `Returns`, and constructor closure -/

private theorem eraseMeta_getAppFn : ∀ (e : KExpr), e.eraseMeta.getAppFn = e.getAppFn.eraseMeta
  | .app f _ => eraseMeta_getAppFn f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem stripPis_of_eraseMeta :
    ∀ (n : Nat) {a b : KExpr}, a.eraseMeta = b.eraseMeta →
      (a.stripPis n = none ∧ b.stripPis n = none) ∨
      ∃ bs body bs' body', a.stripPis n = some (bs, body) ∧ b.stripPis n = some (bs', body') ∧
        body.eraseMeta = body'.eraseMeta
  | 0, a, b, h => Or.inr ⟨[], a, [], b, rfl, rfl, h⟩
  | n + 1, a, b, h => by
    cases a <;> cases b <;> simp [Expr.eraseMeta] at h
    case forallE.forallE t1 b1 m1 t2 b2 m2 =>
      rcases stripPis_of_eraseMeta n h.2 with ⟨h1, h2⟩ | ⟨bs, body, bs', body', h1, h2, heq⟩
      · exact Or.inl ⟨by simp [Expr.stripPis, h1], by simp [Expr.stripPis, h2]⟩
      · exact Or.inr ⟨(t1, m1) :: bs, body, (t2, m2) :: bs', body',
          by simp [Expr.stripPis, h1], by simp [Expr.stripPis, h2], heq⟩
    all_goals exact Or.inl ⟨rfl, rfl⟩

private theorem returns_of_eraseMeta_eq {n : Nat} {e₁ e₂ : KExpr} {k : KKey} {nl : Nat}
    (heq : e₁.eraseMeta = e₂.eraseMeta) (h : Declared.Returns n e₁ k nl) :
    Declared.Returns n e₂ k nl := by
  obtain ⟨bs, body, hs, hhead⟩ := h
  rcases stripPis_of_eraseMeta n heq with ⟨h1, _⟩ | ⟨_, body₁, bs', body', hs₁, hs', hbdEq⟩
  · rw [hs] at h1; cases h1
  · have hbEq : body₁ = body := (Prod.mk.inj (Option.some.inj (hs₁.symm.trans hs))).2
    subst hbEq
    refine ⟨bs', body', hs', ?_⟩
    have hfnEq : body₁.getAppFn.eraseMeta = body'.getAppFn.eraseMeta := by
      rw [← eraseMeta_getAppFn, ← eraseMeta_getAppFn, hbdEq]
    rw [hhead] at hfnEq
    cases hbg : body'.getAppFn <;> rw [hbg] at hfnEq <;> simp [Expr.eraseMeta] at hfnEq
    rw [← hfnEq.1, ← hfnEq.2]

private theorem traversal_cons_sub {calls : List (Call F)} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {k c : Nat} {h : Heap F}
    (step : Traversal calls ind xrc xni xblk k c h)
    (left : c < ind.ctors.size) (small : ind.ctors.size < 72057594037927936) :
    ∃ ptr ty blk i nf m cs before after output checks next,
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn W "Ingress::get_ci_cprj" [xblk, .field (k : F), .field (c : F)] h ptr m cs ∧
      loadValue m ptr = .ok (.construct Core.kciEnum "Ctor"
        [.field (ind.lvls.toNat : F), ty, blk, i, .field (c : F), .field (ind.params.toNat : F),
          nf, .field 0]) ∧
      Heap.Extends m before ∧
      (∃ pre post result sub, Heap.Extends m pre ∧
        (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, .field (ind.lvls.toNat : F)], pre⟩ : Call F) ∈ calls ∧
        ObsFn W "KernelCheck::validate_expr_well_scoped"
          [ty, .field 0, .field (ind.lvls.toNat : F)] pre result post sub) ∧
      (∀ cl ∈ checks, cl ∈ calls) ∧
      ObsFn W "KernelCheck::check_ctor_return_type"
        [ty, .field (ind.params.toNat : F), xni, nf, .field (ind.lvls.toNat : F),
          xblk, .field (k : F)] before output after checks ∧
      Heap.Extends after next ∧ Traversal calls ind xrc xni xblk k (c + 1) next := by
  obtain ⟨r, h', cs, sub, matched⟩ := step
  match Obs.«KernelCheck::check_modeled_ctors».obs matched with
  | .n0 (op17 := op) .. =>
    have := binop_sub_eq_zero_nat (by omega) (by omega) op
    omega
  | .other (m319 := m3) (m387 := m3a) (ev49 := load) (ld43 := ld) (ev154 := address)
      (heq233 := ci) (heq261 := nl) (heq289 := np) (heq317 := safe)
      (ev331 := val) (hm395 := alloc) (ev368 := sort) (ev412 := safety) (ev442 := result)
      (ev512 := proj) (ev561 := role) (op669 := op) (ev590 := rest) (hc671 := hc) .. =>
    rw [ci, nl, np, safe] at ld
    rw [np] at result
    obtain rfl := binop_add_one_nat op
    have extra : Heap.Extends m3 m3a := by rw [alloc]; exact Heap.Extends.snoc _ _
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), load, ld,
      address.heap_extends.trans <| val.heap_extends.trans <| extra.trans <|
        sort.heap_extends.trans safety.heap_extends,
      ⟨_, _, _, _, address.heap_extends, sub _ (by rw [hc]; simp), val⟩,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), result,
      proj.heap_extends.trans role.heap_extends, _, _, _,
      fun _ hm => sub _ (by rw [hc]; simp [hm]), rest⟩

private theorem traversal_ctor_return_and_closed {calls : List (Call F)}
    {t : RoleTable} {blob : _root_.Address → Option ByteArray} {ba : Bytes.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xblk : SV} {bytes : ByteArray}
    (ht : t.check = .ok ())
    (hS : BlobCoverage calls blob) (hbd : Bounded calls) (unique : ¬ HashConflict calls)
    (hash : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = ixAddr ba)
    (hcb : Ixon.deConstantExact bytes = .ok cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {h : Heap F}, Bytes.RepAddressRef addrTy h ba xblk →
        Traversal calls ind xrc xni xblk k c h →
        ∀ j, c ≤ j → ∀ (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
          ∃ declared,
            (exprReader t blob cb id (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok declared ∧
            declared.looseBVarsBounded 0 = true ∧
            declared.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
            ct.cidx.toNat = j ∧
            Declared.Returns (ind.params.toNat + ct.fields.toNat) declared
              (keyOf t (memberAddr (ixAddr ba) k (.indc ind))) ind.lvls.toNat := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ j hj ct hct
    have hlt := (Array.getElem?_eq_some_iff.mp hct).1
    omega
  | succ rem ih =>
    intro c hc h rba ev j hj ct hct
    obtain ⟨_, _, _, _, _, _, _, _, _, _, checks, _, sub1, evc, ldc, before,
      ⟨_, _, _, _, moved, child, validate⟩, subRet, evret, tail, rest⟩ :=
      traversal_cons_sub ev (by omega) hnc56
    obtain ⟨ext1, -, -, _, cb', ms', ind', ct', blobs, _, hhB, haB, hdeB, -, hms',
      hind', hct', hhp, hld, hraw, _, _, _, _, hcit⟩ :=
      Ingress.get_ci_cprj_origin_spec (RomBound.bounded_mono hbd sub1) rba evc
    have hcb_eq : cb' = cb := by
      have eq := haB.trans owner.symm
      have same := same_bytes_of_noConflict unique (Core.hashed_mono sub1 hhB) hash eq
      rw [same] at hdeB
      exact Except.ok.inj (hdeB.symm.trans hcb)
    subst cb'
    have hms_eq := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
    subst ms'
    rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
    injection hind' with hi_mc
    injection hi_mc with hi_eq
    subst ind'
    rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936)] at hct'
    rw [hld] at ldc
    injection ldc with hv
    obtain ⟨hcnl, hcidx, hcnp, hcnf, -, tyPtr, _, _, -, -, hshape, raw⟩ := hraw
    obtain ⟨_, tyPtr', _, hcit_eq, binder⟩ := hcit
    rw [hshape] at hcit_eq hv
    simp only [Core.kciEnum, Aiur.Value.construct.injEq, List.cons.injEq] at hcit_eq
    have eqType : tyPtr' = tyPtr := hcit_eq.2.2.2.1.symm
    subst tyPtr'
    injection hv with _ _ args
    injection args with h1 args
    injection args with h2 args
    injection args with _ args
    injection args with _ args
    injection args with h5 args
    injection args with h6 args
    injection args with h7 _
    subst h2 h7
    have nlEq : ct'.lvls.toNat = ind.lvls.toNat :=
      Ingress.natCast_inj_56 (by omega) (by omega) (Aiur.Value.field.inj h1)
    have cidxEq : ct'.cidx.toNat = c :=
      Ingress.natCast_inj_56 hcidx (by omega) (Aiur.Value.field.inj h5)
    have npEq : ct'.params.toNat = ind.params.toNat :=
      Ingress.natCast_inj_56 hcnp hnp56 (Aiur.Value.field.inj h6)
    have after := ext1.trans <| before.trans <| evret.heap_extends.trans tail
    by_cases hjeq : j = c
    · subst hjeq
      have hctEq : ct = ct' := by
        rw [Array.getElem?_toList] at hct'
        exact Option.some.inj (hct.symm.trans hct')
      subst hctEq
      have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
        intro x bs mem
        obtain ⟨hashed, address⟩ := hhp (x, bs) mem
        have store := hS bs (Core.hashed_mono sub1 hashed)
        rwa [address] at store
      obtain ⟨declared, read⟩ := LoadedReads.exprReader_read_ok ht raw
        (LoadedReads.blockSelf_ok t (ixAddr ba) ms) covered
      rw [← nlEq] at validate child
      obtain ⟨_, bound, defined⟩ :=
        Assembly.validate_expr_well_scoped_spec hbd hcnl raw moved read validate child
      have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) cb
          (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat)) (blockSelf t (ixAddr ba) ms)).read ct.typ =
          .ok declared := by
        rw [Assembly.recParam_range]
        exact read
      obtain ⟨ctx, tbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) cb
        (Ix.Kernel.Reader.recParam (List.range ct.lvls.toNat)) (blockSelf t (ixAddr ba) ms)
      unfold Ix.Kernel.Reader.MemberReader.read at typed
      rw [ctx, tbl, ← List.take_length (l := cb.sharing.toList)] at typed
      obtain ⟨r, ty, _, represented, _, trace⟩ :=
        raw.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range ct.lvls.toNat)
          (by simp) (by simpa using hcnl) rfl (by simp)
          (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr ba) ms) covered
          (Nat.le_refl _) (Nat.min_le_right _ _) typed bound defined
      have rep := represented 0 ghost0
      rw [posOf_range_eq, posOf_range_eq] at rep
      have same := Ingress.applyRawBinderTrace_eraseMeta declared (trace _ binder [])
      have hbdRet : Bounded _ := RomBound.bounded_mono hbd subRet
      have huniqRet : ¬ HashConflict checks := by
        rintro ⟨b1, b2, h1, h2, hne, heq⟩
        exact unique ⟨b1, b2, Core.hashed_mono subRet h1, Core.hashed_mono subRet h2, hne, heq⟩
      have hretRaw := Declared.returnedHead hbdRet huniqRet hnl32 hk56 (by omega)
        (rep.mono before) (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans before) rba) evret ind
      exact ⟨declared, read, bound, defined, cidxEq, returns_of_eraseMeta_eq same hretRaw⟩
    · exact ih (c + 1) (by omega) (Bytes.repAddressRef_heapMono₂ addrTy after rba) rest j (by omega) ct hct

/-- **Syntactic bounds, `EndsAt`, `Returns`, and constructor closure discharge**: proves
`hends`, `hret`, `hmemLt`, `hctorLt`, `hrecLt`, and `hctorsClosed` unconditionally from
`OrdinaryGateTrace`, `Declared.ReadsBlock`, `RunStore`, `Bounded`, `t.check = .ok ()`,
`recordOf E₀ A = some c`, and `OrdinaryFamRecRecord`. -/
theorem readsBlock_syntactic_facts
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    (∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u) ∧
    (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
      Declared.Returns (m0.raw.params + ct.raw.fields) ct.raw.type m.key m0.raw.lvls) ∧
    (m0 :: dataRest).length < UInt64.size ∧
    (∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size) ∧
    es.length < UInt64.size ∧
    (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
      ct.raw.type.looseBVarsBounded 0 = true ∧
      ct.raw.type.allLevelParamsDefined (List.range ct.raw.lvls) = true) := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  have horigRows := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horigRows unique
  have hsib := siblings hbound htrace.subFam htrace.recRef
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkRec := hsib.checked unique
  obtain ⟨first', hfirst0, hmemFields, _⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, c', rs', delta, flat, entries, last, rows,
    hsrc, hmuts, hfirst, horder, hrecB, hmutsB, _, honlyR, _,
    _, _, _, _, _, hdecl, hslots, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans (hb₀ ▸ hrecA))
  subst source
  have hc'Eq : c' = crb := Option.some.inj (hrecB.symm.trans (hbRec ▸ hFamRec.record))
  subst c'
  have hrs'Eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  obtain ⟨bytesA, cA, msA, cleanA, npA, nlA, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  obtain ⟨bytesR, cR, msR, _, _, _, _, _, _, _, _, _, _, hashR, keyR, deR, mutsR, _, smallR, _⟩ := hchkRec
  have hrecR_tr : recordOf E₀ (ixAddr htrace.bRec) = some crb := by rw [htrace.recEq]; exact hFamRec.record
  have hcREq : cR = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecR_tr) hashR keyR deR
  subst cR
  have hmsREq : msR = rs := Ixon.ConstantInfo.muts.inj (mutsR.symm.trans hFamRec.muts)
  subst msR
  have hb₀Eq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  have hlenData : (m0 :: dataRest).length = members.size := by
    rw [(declaredMembers_length' hdecl).1]
    have h1 := congrArg List.length horder
    simpa [Array.length_toList] using h1.symm
  have hmemLt : (m0 :: dataRest).length < UInt64.size := by
    rw [hlenData]
    change members.size < 2 ^ 64
    omega
  have hrecLt : es.length < UInt64.size := by
    rw [atSlots_length' honlyR hslots, Array.length_toList]
    change rs.size < 2 ^ 64
    omega
  have hctorLt : ∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size := by
    intro m hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, ty, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem' hdecl hj
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
    have hchk := everyA j ind hmsJ
    have hclen : m.ctors.length = ind.ctors.size := by
      rw [hmEq]
      simp [Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxs]
    rw [hclen]
    change ind.ctors.size < 2 ^ 64
    have := hchk.2.2.2.2.2.2.1
    omega
  have hends : ∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u := by
    intro m hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, ty, xs, hindJ, hmEq, htyR, _⟩ := declaredMembers_getElem' hdecl hj
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
    have hchk := everyA j ind hmsJ
    obtain ⟨declared, _, _, _, hreadF, hbdF, hdefF, _⟩ := hchk.former ht hS.blobs hbound
    rw [hb₀Eq] at hreadF
    have htyEq : ty = declared := Except.ok.inj (htyR.symm.trans hreadF)
    subst htyEq
    obtain ⟨_, rfl, rfl, hnl, hp, hi, _, _, _, _, _, _, _, _, _, _, _,
      hashPairs, rawExpr, hadd, hext, ⟨_, htele⟩, _⟩ := hchk
    obtain ⟨_, _, rep, erased⟩ :=
      rawOfRead_stage ht hS.blobs hnl hashPairs rawExpr (hb₀Eq ▸ hreadF) hbdF hdefF
    rw [Decl.evalBinOp_add_nat _ _ hadd] at htele
    obtain ⟨u, hend⟩ := endOfFormer _ (by omega) (rep.mono hext) htele
    have hdeclEnd : EndsAt (ind.params.toNat + ind.indices.toNat) ty u :=
      EndsAt.restore (erased ▸ hend.erase)
    have hparEq : m0.raw.params = ind.params.toNat := by
      have h1 := (hmemFields m hm).2.trans hnP0.symm
      rw [hmEq] at h1
      exact h1.symm
    have hidxEq : m.raw.indices = ind.indices.toNat := by rw [hmEq]; rfl
    have hmtyEq : m.type = ty := by rw [hmEq]; rfl
    rw [hparEq, hidxEq, hmtyEq]
    exact ⟨u, hdeclEnd⟩
  have hctorBoth : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
      (ct.raw.type.looseBVarsBounded 0 = true ∧
        ct.raw.type.allLevelParamsDefined (List.range ct.raw.lvls) = true) ∧
      Declared.Returns (m0.raw.params + ct.raw.fields) ct.raw.type m.key m0.raw.lvls := by
    intro m hm ct hct
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, ty, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem' hdecl hj
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
    have hchk := everyA j ind hmsJ
    obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, base, child, constructors⟩ := hchk
    have hjLt : j < members.size := (Array.getElem?_eq_some_iff.mp hmsJ).1
    have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk j 0 _ :=
      ⟨_, _, _, child, by simpa using constructors⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hct
    have hkM : k < m.ctors.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [hmEq] at hkM hk
    simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, mapM_option_length' hxs,
      Array.length_toList] at hkM
    have hctI : ind.ctors[k]? = some (ind.ctors[k]'hkM) := Array.getElem?_eq_getElem hkM
    obtain ⟨declared, hreadC, hbdC, hdefC, _, hretC⟩ :=
      traversal_ctor_return_and_closed ht hS.blobs hbound unique hashA keyA deA mutsA hmsJ
        (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr k (Nat.zero_le k)
        (ind.ctors[k]'hkM) hctI
    obtain ⟨y, hy, hwire⟩ := mapM_option_getElem' hxs (by rwa [Array.getElem?_toList])
    simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map, hy, Option.map_some,
      Option.some.injEq] at hk
    subst hk
    unfold ctorWireAt at hwire
    rw [hb₀Eq] at hreadC
    rw [hreadC] at hwire
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
    subst hwire
    have hparEq : m0.raw.params = ind.params.toNat := by
      have h1 := (hmemFields m hm).2.trans hnP0.symm
      rw [hmEq] at h1
      exact h1.symm
    have hlvlEq : m0.raw.lvls = ind.lvls.toNat := by
      have h1 := (hmemFields m hm).1.trans hmlvl0.symm
      rw [hmEq] at h1
      exact h1.symm
    have hmKeyEq : m.key = keyOf t (memberAddr (ixAddr b₀) j (.indc ind)) := by
      rw [hmEq]; simp [Declared.fromRecord]
    rw [hparEq, hlvlEq, hmKeyEq]
    rw [hb₀Eq] at hretC
    exact ⟨⟨hbdC, hdefC⟩, hretC⟩
  exact ⟨hends, fun m hm ct hct => (hctorBoth m hm ct hct).2, hmemLt, hctorLt, hrecLt,
    fun m hm ct hct => (hctorBoth m hm ct hct).1⟩

#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_syntactic_facts [propext, Classical.choice, Quot.sound]

/-! ## Section 2: Recursor `Reads` discharge (`recReads`) -/

private theorem convExpr_param_exists {cx : Ix.Kernel.Reader.Ctx .anon}
    {src : Ixon.Constant} {p₁ p₂ : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {tbl₁ tbl₂ : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))}
    (hlen : tbl₁.size = tbl₂.size)
    (htbl : ∀ i (h1 : i < tbl₁.size) (h2 : i < tbl₂.size) (v₁ : Expr .anon),
      tbl₁[i]'h1 = .ok v₁ → ∃ v₂, tbl₂[i]'h2 = .ok v₂) :
    ∀ (e : Ixon.Expr) (v₁ : Expr .anon),
      Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₁), self⟩ tbl₁ e = .ok v₁ →
      ∃ v₂,
        Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ tbl₂ e = .ok v₂ := by
  intro e
  induction e with
  | sort u =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    cases hu : src.univs[u.toNat]? with
    | none => simp [hu, Ix.Kernel.Reader.ECx.level, Ix.Kernel.Reader.malformed] at h
    | some uu =>
      simp only [Ix.Kernel.Reader.ECx.level, Array.getElem?_map, hu, Option.map_some,
        bind, Except.bind, pure, Except.pure] at h ⊢
      exact ⟨_, rfl⟩
  | var i =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    exact ⟨_, rfl⟩
  | ref i us =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨k, hk, hrest⟩ := exceptBind_ok h
    have hk' : (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
        Ix.Kernel.Reader.ECx .anon).keyAt i = .ok k := hk
    obtain ⟨ls₁, hls₁, _⟩ := exceptBind_ok hrest
    have hmapU : ∀ (usL : List UInt64) (ls : List Level),
        usL.mapM (fun u => (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₁), self⟩ :
          Ix.Kernel.Reader.ECx .anon).level u) = .ok ls →
        ∃ ls', usL.mapM (fun u => (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
          Ix.Kernel.Reader.ECx .anon).level u) = .ok ls' := by
      intro usL
      induction usL with
      | nil => intro _ _; exact ⟨[], rfl⟩
      | cons u rest ih =>
        intro ls hm
        rw [List.mapM_cons] at hm ⊢
        obtain ⟨l, hl, hm⟩ := exceptBind_ok hm
        obtain ⟨ls', hls', _⟩ := exceptBind_ok hm
        obtain ⟨ls2, hls2⟩ := ih ls' hls'
        cases hu : src.univs[u.toNat]? with
        | none => simp [hu, Ix.Kernel.Reader.ECx.level, Ix.Kernel.Reader.malformed] at hl
        | some uu =>
          rw [hls2]
          simp only [Ix.Kernel.Reader.ECx.level, Array.getElem?_map, hu, Option.map_some,
            bind, Except.bind, pure, Except.pure]
          exact ⟨_, rfl⟩
    obtain ⟨ls₂, hls₂⟩ := hmapU us.toList ls₁ hls₁
    have hls₂' : (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
        Ix.Kernel.Reader.ECx .anon).levels us = .ok ls₂ := hls₂
    simp only [hk', hls₂', bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | recur i us =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    cases hself : self i.toNat with
    | none => simp [hself, Ix.Kernel.Reader.malformed] at h
    | some nm =>
      simp only [hself] at h ⊢
      obtain ⟨k, hk, hrest⟩ := exceptBind_ok h
      obtain ⟨ls₁, hls₁, _⟩ := exceptBind_ok hrest
      have hmapU : ∀ (usL : List UInt64) (ls : List Level),
          usL.mapM (fun u => (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₁), self⟩ :
            Ix.Kernel.Reader.ECx .anon).level u) = .ok ls →
          ∃ ls', usL.mapM (fun u => (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
            Ix.Kernel.Reader.ECx .anon).level u) = .ok ls' := by
        intro usL
        induction usL with
        | nil => intro _ _; exact ⟨[], rfl⟩
        | cons u rest ih =>
          intro ls hm
          rw [List.mapM_cons] at hm ⊢
          obtain ⟨l, hl, hm⟩ := exceptBind_ok hm
          obtain ⟨ls', hls', _⟩ := exceptBind_ok hm
          obtain ⟨ls2, hls2⟩ := ih ls' hls'
          cases hu : src.univs[u.toNat]? with
          | none => simp [hu, Ix.Kernel.Reader.ECx.level, Ix.Kernel.Reader.malformed] at hl
          | some uu =>
            rw [hls2]
            simp only [Ix.Kernel.Reader.ECx.level, Array.getElem?_map, hu, Option.map_some,
              bind, Except.bind, pure, Except.pure]
            exact ⟨_, rfl⟩
      obtain ⟨ls₂, hls₂⟩ := hmapU us.toList ls₁ hls₁
      have hls₂' : (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
          Ix.Kernel.Reader.ECx .anon).levels us = .ok ls₂ := hls₂
      simp only [hk, hls₂', bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  | str i =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    exact ⟨v₁, h⟩
  | nat i =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    exact ⟨v₁, h⟩
  | app f a ihf iha =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨vf₁, hf₁, h⟩ := exceptBind_ok h
    obtain ⟨va₁, ha₁, _⟩ := exceptBind_ok h
    obtain ⟨vf₂, hf₂⟩ := ihf vf₁ hf₁
    obtain ⟨va₂, ha₂⟩ := iha va₁ ha₁
    simp only [hf₂, ha₂, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | lam t b iht ihb =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨vt₁, ht₁, h⟩ := exceptBind_ok h
    obtain ⟨vb₁, hb₁, _⟩ := exceptBind_ok h
    obtain ⟨vt₂, ht₂⟩ := iht vt₁ ht₁
    obtain ⟨vb₂, hb₂⟩ := ihb vb₁ hb₁
    simp only [ht₂, hb₂, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | all t b iht ihb =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨vt₁, ht₁, h⟩ := exceptBind_ok h
    obtain ⟨vb₁, hb₁, _⟩ := exceptBind_ok h
    obtain ⟨vt₂, ht₂⟩ := iht vt₁ ht₁
    obtain ⟨vb₂, hb₂⟩ := ihb vb₁ hb₁
    simp only [ht₂, hb₂, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | letE nonDep _ t v b iht ihv ihb =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨vt₁, ht₁, h⟩ := exceptBind_ok h
    obtain ⟨vv₁, hv₁, h⟩ := exceptBind_ok h
    obtain ⟨vb₁, hb₁, _⟩ := exceptBind_ok h
    obtain ⟨vt₂, ht₂⟩ := iht vt₁ ht₁
    obtain ⟨vv₂, hv₂⟩ := ihv vv₁ hv₁
    obtain ⟨vb₂, hb₂⟩ := ihb vb₁ hb₁
    simp only [ht₂, hv₂, hb₂, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | prj i idx e ihe =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    obtain ⟨k, hk, h⟩ := exceptBind_ok h
    have hk' : (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩ :
        Ix.Kernel.Reader.ECx .anon).keyAt i = .ok k := hk
    obtain ⟨ve₁, he₁, _⟩ := exceptBind_ok h
    obtain ⟨ve₂, he₂⟩ := ihe ve₁ he₁
    simp only [hk', he₂, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | share i =>
    intro v₁ h
    unfold Ix.Kernel.Reader.convExpr at h ⊢
    cases hget1 : tbl₁[i.toNat]? with
    | none => rw [hget1] at h; cases h
    | some r1 =>
      rw [hget1] at h
      have hi1 : i.toNat < tbl₁.size := (Array.getElem?_eq_some_iff.mp hget1).1
      have hi2 : i.toNat < tbl₂.size := hlen ▸ hi1
      have h1Eq : tbl₁[i.toNat]'hi1 = .ok v₁ := by
        have := Option.some.inj ((Array.getElem?_eq_getElem hi1).symm.trans hget1)
        exact this.trans h
      obtain ⟨v₂, h2Eq⟩ := htbl i.toNat hi1 hi2 v₁ h1Eq
      rw [Array.getElem?_eq_getElem hi2]
      exact ⟨v₂, h2Eq⟩

/-- Changing the universe parameter map `param` in `exprReader` preserves `.ok`. -/
theorem exprReader_param_exists {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {p₁ p₂ : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v₁ : Expr .anon}
    (h : (exprReader t blob src p₁ self).read e = .ok v₁) :
    ∃ v₂, (exprReader t blob src p₂ self).read e = .ok v₂ := by
  let ecx₁ : Ix.Kernel.Reader.ECx .anon := ⟨readCtx t blob, src, src.univs.map (Ix.Kernel.Reader.convUniv p₁), self⟩
  let ecx₂ : Ix.Kernel.Reader.ECx .anon := ⟨readCtx t blob, src, src.univs.map (Ix.Kernel.Reader.convUniv p₂), self⟩
  have hinv : ∀ (entries : List Ixon.Expr)
      (t₁ t₂ : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      t₁.size = t₂.size →
      (∀ i (h1 : i < t₁.size) (h2 : i < t₂.size) v₁,
        t₁[i]'h1 = .ok v₁ → ∃ v₂, t₂[i]'h2 = .ok v₂) →
      let r₁ := Ingress.buildShareTblGo ecx₁ t₁ entries
      let r₂ := Ingress.buildShareTblGo ecx₂ t₂ entries
      r₁.size = r₂.size ∧
      ∀ i (h1 : i < r₁.size) (h2 : i < r₂.size) v₁,
        r₁[i]'h1 = .ok v₁ → ∃ v₂, r₂[i]'h2 = .ok v₂ := by
    intro entries
    induction entries with
    | nil => intro t₁ t₂ hlen hrel; exact ⟨hlen, hrel⟩
    | cons entry rest ih =>
      intro t₁ t₂ hlen hrel
      simp only [Ingress.buildShareTblGo]
      apply ih
      · simp [hlen]
      · intro i h1 h2 v₁ hv₁
        simp only [Array.size_push] at h1 h2
        by_cases hlt : i < t₁.size
        · have hlt2 : i < t₂.size := hlen ▸ hlt
          rw [Array.getElem_push_lt hlt] at hv₁
          rw [Array.getElem_push_lt hlt2]
          exact hrel i hlt hlt2 v₁ hv₁
        · have hi1 : i = t₁.size := by omega
          have hi2 : i = t₂.size := by omega
          subst hi1
          rw [Array.getElem_push_eq] at hv₁
          have hv2 : (t₂.push (Ix.Kernel.Reader.convExpr ecx₂ t₂ entry))[t₁.size]'(by omega) =
              Ix.Kernel.Reader.convExpr ecx₂ t₂ entry := by
            simp [hi2]
          rw [hv2]
          exact convExpr_param_exists hlen hrel entry v₁ hv₁
  obtain ⟨hctx₁, htbl₁⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src p₁ self
  obtain ⟨hctx₂, htbl₂⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src p₂ self
  unfold exprReader Ix.Kernel.Reader.MemberReader.read at h ⊢
  rw [hctx₁, htbl₁] at h
  rw [hctx₂, htbl₂]
  unfold Ingress.buildShareTbl at h ⊢
  obtain ⟨hlen, htbl⟩ := hinv src.sharing.toList #[] #[] rfl (fun i h1 _ _ _ => absurd h1 (by simp))
  exact convExpr_param_exists hlen htbl e v₁ h

private theorem last_binder_dom_rawTm_ord {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ {k : Nat} {R E : KExpr} {x r : SV} {h h' : Heap F} {cs : List (Call F)},
      Decl.RawTm κ 0 Γ h k R E x →
      ObsFn W "KernelModeled::last_binder_dom" [x] h r h' cs →
      h' = h ∧ ∃ k' Rlast Elast, lastBinderDom R = some Rlast ∧ Decl.RawTm κ 0 Γ h k' Rlast Elast r := by
  have hmain : ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelModeled::last_binder_dom" →
      ∀ (x : SV) (k : Nat) (R E : KExpr),
        args = [x] → Decl.RawTm κ 0 Γ h k R E x →
        h' = h ∧ ∃ k' Rlast Elast, lastBinderDom R = some Rlast ∧
          Decl.RawTm κ 0 Γ h k' Rlast Elast r :=
    ObsFn.strong_induction (world := W)
      (fun fname args h r h' cs => fname = "KernelModeled::last_binder_dom" →
        ∀ (x : SV) (k : Nat) (R E : KExpr),
          args = [x] → Decl.RawTm κ 0 Γ h k R E x →
          h' = h ∧ ∃ k' Rlast Elast, lastBinderDom R = some Rlast ∧
            Decl.RawTm κ 0 Γ h k' Rlast Elast r)
      (fun fname args h r h' cs ev ih hfn x k R E hargs hR => by
        subst hfn hargs
        match Obs.«KernelModeled::last_binder_dom».obs ev with
        | .Forall (x_d := xd) (x_b := xb) (cs76 := cs76)
            (ld12 := ld12) (ld47 := ld47) (ev78 := evRec) (hc87 := hc) .. =>
          obtain ⟨Rt, Rb, mR, _, _, _, rfl, -, _, hRb, -⟩ := hR.forallE_of_load ld12
          obtain ⟨Rt2, Rb2, mR2, _, _, _, rfl, -, _, _, -⟩ := hRb.forallE_of_load ld47
          have hlt : cs76.length < cs.length := by rw [hc]; simp
          obtain ⟨hh, k', Rlast, Elast, hlast, hRlast⟩ :=
            ih _ _ _ _ _ _ hlt evRec rfl xb (k + 1) _ _ rfl hRb
          exact ⟨hh, k', Rlast, Elast, by simpa [lastBinderDom] using hlast, hRlast⟩
        | .other (x_d := xd) (x_b := xb)
            (ld12 := ld12) (ld47 := ld47) (hne88 := hne) (he93 := hr) (he94 := hh) .. =>
          subst hr hh
          obtain ⟨Rt, Rb, mR, T, _, _, rfl, -, hRt, hRb, -⟩ := hR.forallE_of_load ld12
          have hlast : lastBinderDom (.forallE Rt Rb mR) = some Rt := by
            cases hRb with
            | forallE cell _ _ _ =>
              rw [loadValue_enum_cell cell] at ld47
              exact (hne [_, _, _] rfl (Except.ok.inj ld47).symm).elim
            | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _
            | lam _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ =>
              rfl
          exact ⟨rfl, k, Rt, T, hlast, hRt⟩)
  intro k R E x r h h' cs hR ev
  exact hmain _ _ _ _ _ _ ev rfl x k R E rfl hR

private theorem peel_n_foralls_rawTm_ord {κ : _root_.Address → Core.KKey} {d : Nat}
    {Γ : Nat → Core.KExpr} :
    ∀ (m : Nat) {n : F} {x_e r : SV} {h h' : Heap F} {calls : List (Call F)}
      {k : Nat} {R E : Core.KExpr},
      ZMod.val n = m →
      Decl.RawTm κ d Γ h k R E x_e →
      ObsFn Obs.W "KernelCheck::peel_n_foralls" [x_e, .field n] h r h' calls →
      h' = h ∧ ∃ (rbs : List (Core.KExpr × Ix.Kernel.BinderMeta)) (rbody ebody : Core.KExpr),
        R.stripPis m = some (rbs, rbody) ∧ Decl.RawTm κ d Γ h (k + m) rbody ebody r := by
  intro m
  induction m with
  | zero =>
    intro n x_e r h h' calls k R E hval hR ev
    have hn0 : n = 0 := (ZMod.val_eq_zero n).mp hval
    subst hn0
    cases Obs.«KernelCheck::peel_n_foralls».obs ev with
    | n0 _ hr hh _ =>
      subst hr hh
      exact ⟨rfl, [], R, E, rfl, by simpa using hR⟩
    | other _ _ _ _ _ hne19 _ _ _ _ =>
      exact (hne19 rfl).elim
  | succ m ih =>
    intro n x_e r h h' calls k R E hval hR ev
    have hn0 : n ≠ 0 := by
      intro e; subst e; simp at hval
    cases Obs.«KernelCheck::peel_n_foralls».obs ev with
    | n0 hv14 _ _ _ =>
      exact (hn0 (Aiur.Value.field.inj hv14)).elim
    | other w42 x_body w43 cs62 v66 _ ld34 op87 ev64 _ =>
      obtain ⟨Rt, Rb, mR, T0, B0, ℓ, rfl, rfl, -, hB0, -⟩ := hR.forallE_of_load ld34
      have hv66 : v66 = .field (n - 1) := by
        simp only [Aiur.evalBinOp, Except.ok.injEq] at op87
        exact op87.symm
      subst hv66
      have hval' : ZMod.val (n - 1) = m := by
        have hs := IxVM.Refinement.Lib.val_sub_one hn0
        omega
      obtain ⟨rfl, rbs, rbody, ebody, hstrip, hB⟩ := ih hval' hB0 ev64
      refine ⟨rfl, (Rt, mR) :: rbs, rbody, ebody, ?_, ?_⟩
      · simp [Ix.Kernel.Expr.stripPis, hstrip]
      · rwa [show k + (m + 1) = k + 1 + m by omega]

private theorem headKey_eq_of_eraseMeta {a b : KExpr} (h : a.eraseMeta = b.eraseMeta) :
    headKey a = headKey b := by
  unfold headKey
  have hg : a.getAppFn.eraseMeta = b.getAppFn.eraseMeta := by
    rw [← eraseMeta_getAppFn, ← eraseMeta_getAppFn, h]
  cases ha : a.getAppFn <;> cases hb : b.getAppFn <;> rw [ha, hb] at hg <;> simp [Expr.eraseMeta] at hg ⊢
  exact hg.1

private theorem lastBinderDom_forallE_ne_none (t : KExpr) :
    ∀ (b : KExpr) (m : BinderMeta), lastBinderDom (.forallE t b m) ≠ none
  | .forallE t' b' m', _ => lastBinderDom_forallE_ne_none t' b' m'
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .proj _ _ _, _ => by simp [lastBinderDom]

private theorem lastBinderDom_of_eraseMeta :
    ∀ {a b : KExpr}, a.eraseMeta = b.eraseMeta →
      (lastBinderDom a = none ∧ lastBinderDom b = none) ∨
      ∃ da db, lastBinderDom a = some da ∧ lastBinderDom b = some db ∧ da.eraseMeta = db.eraseMeta
  | .forallE t1 b1 _, .forallE t2 b2 _, h => by
    simp only [Expr.eraseMeta, Expr.forallE.injEq] at h
    rcases lastBinderDom_of_eraseMeta h.2.1 with ⟨h1, h2⟩ | ⟨da, db, h1, h2, heq⟩
    · refine Or.inr ⟨t1, t2, ?_, ?_, h.1⟩
      · cases b1 with
        | forallE t' b' m' => exact absurd h1 (lastBinderDom_forallE_ne_none t' b' m')
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | proj _ _ _ => rfl
      · cases b2 with
        | forallE t' b' m' => exact absurd h2 (lastBinderDom_forallE_ne_none t' b' m')
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | proj _ _ _ => rfl
    · refine Or.inr ⟨da, db, ?_, ?_, heq⟩
      · cases b1 <;> simp [lastBinderDom] at h1 ⊢; exact h1
      · cases b2 <;> simp [lastBinderDom] at h2 ⊢; exact h2
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h
  | .forallE _ _ _, .const _ _, h | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h
  | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .bvar _, .forallE _ _ _, h | .fvar _ _, .forallE _ _ _, h | .sort _, .forallE _ _ _, h
  | .const _ _, .forallE _ _ _, h | .app _ _, .forallE _ _ _, h | .lam _ _ _, .forallE _ _ _, h
  | .letE _ _ _ _, .forallE _ _ _, h | .lit _, .forallE _ _ _, h | .proj _ _ _, .forallE _ _ _, h => by
    simp [Expr.eraseMeta] at h
  | .bvar _, .bvar _, _ | .bvar _, .fvar _ _, _ | .bvar _, .sort _, _ | .bvar _, .const _ _, _
  | .bvar _, .app _ _, _ | .bvar _, .lam _ _ _, _ | .bvar _, .letE _ _ _ _, _ | .bvar _, .lit _, _ | .bvar _, .proj _ _ _, _
  | .fvar _ _, .bvar _, _ | .fvar _ _, .fvar _ _, _ | .fvar _ _, .sort _, _ | .fvar _ _, .const _ _, _
  | .fvar _ _, .app _ _, _ | .fvar _ _, .lam _ _ _, _ | .fvar _ _, .letE _ _ _ _, _ | .fvar _ _, .lit _, _ | .fvar _ _, .proj _ _ _, _
  | .sort _, .bvar _, _ | .sort _, .fvar _ _, _ | .sort _, .sort _, _ | .sort _, .const _ _, _
  | .sort _, .app _ _, _ | .sort _, .lam _ _ _, _ | .sort _, .letE _ _ _ _, _ | .sort _, .lit _, _ | .sort _, .proj _ _ _, _
  | .const _ _, .bvar _, _ | .const _ _, .fvar _ _, _ | .const _ _, .sort _, _ | .const _ _, .const _ _, _
  | .const _ _, .app _ _, _ | .const _ _, .lam _ _ _, _ | .const _ _, .letE _ _ _ _, _ | .const _ _, .lit _, _ | .const _ _, .proj _ _ _, _
  | .app _ _, .bvar _, _ | .app _ _, .fvar _ _, _ | .app _ _, .sort _, _ | .app _ _, .const _ _, _
  | .app _ _, .app _ _, _ | .app _ _, .lam _ _ _, _ | .app _ _, .letE _ _ _ _, _ | .app _ _, .lit _, _ | .app _ _, .proj _ _ _, _
  | .lam _ _ _, .bvar _, _ | .lam _ _ _, .fvar _ _, _ | .lam _ _ _, .sort _, _ | .lam _ _ _, .const _ _, _
  | .lam _ _ _, .app _ _, _ | .lam _ _ _, .lam _ _ _, _ | .lam _ _ _, .letE _ _ _ _, _ | .lam _ _ _, .lit _, _ | .lam _ _ _, .proj _ _ _, _
  | .letE _ _ _ _, .bvar _, _ | .letE _ _ _ _, .fvar _ _, _ | .letE _ _ _ _, .sort _, _ | .letE _ _ _ _, .const _ _, _
  | .letE _ _ _ _, .app _ _, _ | .letE _ _ _ _, .lam _ _ _, _ | .letE _ _ _ _, .letE _ _ _ _, _ | .letE _ _ _ _, .lit _, _ | .letE _ _ _ _, .proj _ _ _, _
  | .lit _, .bvar _, _ | .lit _, .fvar _ _, _ | .lit _, .sort _, _ | .lit _, .const _ _, _
  | .lit _, .app _ _, _ | .lit _, .lam _ _ _, _ | .lit _, .letE _ _ _ _, _ | .lit _, .lit _, _ | .lit _, .proj _ _ _, _
  | .proj _ _ _, .bvar _, _ | .proj _ _ _, .fvar _ _, _ | .proj _ _ _, .sort _, _ | .proj _ _ _, .const _ _, _
  | .proj _ _ _, .app _ _, _ | .proj _ _ _, .lam _ _ _, _ | .proj _ _ _, .letE _ _ _ _, _ | .proj _ _ _, .lit _, _ | .proj _ _ _, .proj _ _ _, _ =>
    Or.inl ⟨rfl, rfl⟩

private theorem familyKey_eq_of_eraseMeta_ord {rc : Ixon.Recursor} {a b : KExpr}
    (h : a.eraseMeta = b.eraseMeta) : familyKey rc a = familyKey rc b := by
  unfold familyKey binderDom
  rcases stripPis_of_eraseMeta rc.params.toNat h with ⟨h1, h2⟩ | ⟨_, body, _, body', h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases body <;> cases body' <;> simp [Expr.eraseMeta] at h3 ⊢
    case forallE.forallE t1 _ _ t2 _ _ =>
      dsimp only [Option.bind]
      rcases lastBinderDom_of_eraseMeta h3.1 with ⟨hl1, hl2⟩ | ⟨da, db, hl1, hl2, heq⟩
      · rw [hl1, hl2]
      · rw [hl1, hl2]; exact headKey_eq_of_eraseMeta heq

private theorem majorKey_eq_of_eraseMeta_ord {rc : Ixon.Recursor} {a b : KExpr}
    (h : a.eraseMeta = b.eraseMeta) : majorKey rc a = majorKey rc b := by
  unfold majorKey binderDom
  rcases stripPis_of_eraseMeta (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat) h with
    ⟨h1, h2⟩ | ⟨_, body, _, body', h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases body <;> cases body' <;> simp [Expr.eraseMeta] at h3 ⊢
    case forallE.forallE t1 _ _ t2 _ _ =>
      exact headKey_eq_of_eraseMeta h3.1

private theorem check_carriers_familyKey_ord {t : RoleTable} {rc : Ixon.Recursor}
    {B : _root_.Address} {a0 : Bytes.Address} {restAs : List Bytes.Address}
    {tyP R E : KExpr} {x_ty xtA r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hnp_lt : rc.params.toNat < 72057594037927936)
    (herase : R.eraseMeta = tyP.eraseMeta)
    (hR : Decl.RawTm (Core.keyOf t) 0 ghost0 h 0 R E x_ty)
    (htA : RepList addrListEnum (Bytes.RepAddressRef addrTy) h (a0 :: restAs) xtA)
    (ha0 : ixAddr a0 = Core.iprjAddr B 0)
    (ev : ObsFn W "KernelModeled::check_carriers" [x_ty, .field (rc.params.toNat : F), xtA]
      h r h' cs) :
    familyKey rc tyP = some (Core.keyOf t (Core.iprjAddr B 0)) := by
  have hnp_val : ZMod.val (rc.params.toNat : F) = rc.params.toNat :=
    ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
  match Obs.«KernelModeled::check_carriers».obs ev with
  | .run (ev20 := evPeel) (ev6 := evGo) .. =>
    obtain ⟨hh, rbs, rbody, ebody, hstrip, hbody⟩ :=
      peel_n_foralls_rawTm_ord rc.params.toNat hnp_val hR evPeel
    subst hh
    match Obs.«KernelModeled::check_carriers_go».obs evGo with
    | .Nil (ld12 := ldNil) .. =>
      exact absurd (Lib.rep_nil_of_load htA ldNil) (List.cons_ne_nil _ _)
    | .Cons (x_c := x_c) (m78 := m78) (ld12 := ld12) (ld53 := ld53) (ev103 := evLast)
        (ev90 := evSp) (ld137 := ld137) (ev180 := evEq) (heq203 := heq1) .. =>
      subst heq1
      obtain ⟨a0', _, hcons, ha0_ref, -⟩ := Lib.rep_cons_of_load htA ld12
      injection hcons with ha_eq _; subst ha_eq
      obtain ⟨Rd, Rb, mR, _, _, _, rfl, -, hRd, -, -⟩ := hbody.forallE_of_load ld53
      obtain ⟨hhLast, _, Rlast, Elast, hlast, hRlast⟩ := last_binder_dom_rawTm_ord hRd evLast
      subst hhLast
      obtain ⟨hd, sp, Rh, Eh, Ras, Eas, htup, hRh, -, -, hRlast_eq, -, -⟩ :=
        Decl.collect_spine_rawTm_spec hRlast evSp
      injection htup with h1; injection h1 with hhd h1; injection h1 with hsp _; subst hhd hsp
      have hconst : ∃ ac us, Rh = .const (Core.keyOf t (ixAddr ac)) us ∧
          Bytes.RepAddressRef addrTy m78 ac x_c := by
        cases hRh with
        | const cell rac _ _ =>
          obtain ⟨-, hxs⟩ := load_cell cell ld137
          injection hxs with hcx _
          subst hcx
          exact ⟨_, _, rfl, rac⟩
        | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _ | lam cell _ _ _
        | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _ | litStr cell _ _
        | proj cell _ _ =>
          exact (load_cell_ne cell ld137 (by decide)).elim
      obtain ⟨ac, us, rfl, hrac⟩ := hconst
      have ha0_m78 := Bytes.repAddressRef_heapMono₂ addrTy evSp.heap_extends ha0_ref
      have hbeq := (Lib.address_eq_spec evEq hrac ha0_m78).1
      have hac_eq : ac = a0 := by
        by_contra hne
        rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at hbeq
        exact absurd (Aiur.Value.field.inj hbeq) one_ne_zero
      subst hac_eq
      have hhead : headKey Rlast = some (Core.keyOf t (Core.iprjAddr B 0)) := by
        unfold headKey
        rw [hRlast_eq, Expr.getAppFn_mkAppN, ha0]; rfl
      have hfamR : familyKey rc R = some (Core.keyOf t (Core.iprjAddr B 0)) := by
        unfold familyKey binderDom
        rw [hstrip]
        simp only [Option.bind_some]
        rw [hlast]
        exact hhead
      exact (familyKey_eq_of_eraseMeta_ord herase.symm).trans hfamR

private theorem rec_major_pins_majorKey_and_getCi {t : RoleTable} {rc : Ixon.Recursor}
    {tyP R E : KExpr} {x_ty target actualLevels pins : SV} {h h' : Heap F} {cs : List (Call F)}
    (hmI_lt : rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat <
      18446744069414584321)
    (herase : R.eraseMeta = tyP.eraseMeta)
    (hR : Decl.RawTm (Core.keyOf t) 0 ghost0 h 0 R E x_ty)
    (ev : ObsFn W "KernelModeled::rec_major_pins"
      [x_ty, .field ((rc.params.toNat + rc.motives.toNat + rc.minors.toNat : Nat) : F),
        .field (rc.indices.toNat : F)]
      h (.tuple [target, actualLevels, pins]) h' cs) :
    ∃ (aIndM : Bytes.Address) (mPre mCi : Heap F) (pCi : SV) (csCi : List (Call F))
      (w1 w2 w3 w4 w5 w6 w7 w8 : SV),
      Bytes.RepAddressRef addrTy mPre aIndM target ∧
      Bytes.RepAddressRef addrTy h' aIndM target ∧
      (∀ cl ∈ csCi, cl ∈ cs) ∧
      ObsFn W "Ingress::get_ci" [target] mPre pCi mCi csCi ∧
      loadValue mCi pCi = .ok (.construct Core.kciEnum "Induct" [w1, w2, w3, w4, w5, w6, w7, w8]) ∧
      majorKey rc tyP = some (Core.keyOf t (ixAddr aIndM)) := by
  let mI := rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (v16 := v16) (m77 := m77) (op37 := opMi) (ev14 := evP) (ld51 := ldFa)
      (ev89 := evSp) (ld122 := ldC) (ev157 := evCi1) (ld151 := ldInd) (ev270 := evL1)
      (ev324 := evD1) (ev309 := evA1) (he359 := hrR) (ev399 := evT1) (ev385 := evLo1)
      (he423 := hhR) (hc424 := hcs) .. =>
    subst hhR
    injection hrR with hl; injection hl with hi1 _; subst hi1
    have hv16 : v16 = .field (mI : F) := by
      simp only [Aiur.evalBinOp, Except.ok.injEq] at opMi
      rw [← opMi]; simp [mI, Nat.cast_add]
    rw [hv16] at evP
    have hmi_val : ZMod.val (mI : F) = mI := ZMod.val_natCast_of_lt hmI_lt
    obtain ⟨hhP, _, _, _, hstripP, hbodyP⟩ := peel_n_foralls_rawTm_ord mI hmi_val hR evP
    subst hhP
    obtain ⟨Rt, _, _, _, _, _, rfl, -, hRt, -, -⟩ := hbodyP.forallE_of_load ldFa
    obtain ⟨_, _, Rh, _, _, _, htupSp, hRh, -, -, hRt_eq, -, -⟩ :=
      Decl.collect_spine_rawTm_spec hRt evSp
    injection htupSp with h1; injection h1 with hhd _; subst hhd
    have hconst : ∃ a us, Rh = .const (Core.keyOf t (ixAddr a)) us ∧
        Bytes.RepAddressRef addrTy m77 a target := by
      cases hRh with
      | const cell ra _ _ =>
        obtain ⟨-, hxs⟩ := load_cell cell ldC; injection hxs with hcx _; subst hcx
        exact ⟨_, _, rfl, ra⟩
      | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _ | lam cell _ _ _
      | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _ | litStr cell _ _
      | proj cell _ _ => exact (load_cell_ne cell ldC (by decide)).elim
    obtain ⟨aIndM, us, rfl, haIndM⟩ := hconst
    have ext_77_rmp := evCi1.heap_extends.trans <| evL1.heap_extends.trans <|
      evD1.heap_extends.trans <| evA1.heap_extends.trans <| evT1.heap_extends.trans evLo1.heap_extends
    refine ⟨aIndM, m77, _, _, _, _, _, _, _, _, _, _, _,
      haIndM, Bytes.repAddressRef_heapMono₂ addrTy ext_77_rmp haIndM,
      fun cl hcl => by rw [hcs]; simp [hcl], evCi1, ldInd, ?_⟩
    have hmajR : majorKey rc R = some (Core.keyOf t (ixAddr aIndM)) := by
      unfold majorKey binderDom headKey
      rw [hstripP]; simp only [Option.bind_some]; rw [hRt_eq, Expr.getAppFn_mkAppN]; rfl
    exact (majorKey_eq_of_eraseMeta_ord herase.symm).trans hmajR

private def ExprKeysInOrd (P : Key .anon → Prop) : Expr .anon → Prop
  | .bvar _ => True
  | .fvar _ ty => ExprKeysInOrd P ty
  | .sort _ => True
  | .const k _ => P k
  | .lit _ => True
  | .app f a => ExprKeysInOrd P f ∧ ExprKeysInOrd P a
  | .lam t b _ => ExprKeysInOrd P t ∧ ExprKeysInOrd P b
  | .forallE t b _ => ExprKeysInOrd P t ∧ ExprKeysInOrd P b
  | .letE t x b _ => ExprKeysInOrd P t ∧ ExprKeysInOrd P x ∧ ExprKeysInOrd P b
  | .proj _ _ e => ExprKeysInOrd P e

private theorem convExpr_keysIn_ord {ecx : Ix.Kernel.Reader.ECx .anon}
    {tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))}
    {P : Key .anon → Prop} {I : Nat → Prop}
    (hkey : ∀ i : UInt64, I i.toNat → ∀ k, ecx.keyAt i = .ok k → P k)
    (hself : ∀ j m k, ecx.self j = some m → m = .ok k → P k)
    (htbl : ∀ m ∈ tbl.toList, ∀ v, m = .ok v → ExprKeysInOrd P v) :
    ∀ (ie : Ixon.Expr), (∀ i ∈ exprRefIdxs ie, I i) → ∀ {v : Expr .anon},
      Ix.Kernel.Reader.convExpr ecx tbl ie = .ok v → ExprKeysInOrd P v
  | .var _, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr, pure, Except.pure, Except.ok.injEq] at h
    subst v; rw [Expr.mkBvar_eq]; trivial
  | .sort _, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v; trivial
  | .ref i _, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨k, hk, h⟩ := exceptBind_ok h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    exact hkey i (hI i.toNat (List.mem_singleton.mpr rfl)) k hk
  | .recur i _, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    cases hs : ecx.self i.toNat with
    | none => simp [hs, Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some m =>
      simp only [hs] at h
      obtain ⟨k, hk, h⟩ := exceptBind_ok h
      obtain ⟨_, _, h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
      exact hself _ m k hs hk
  | .prj _ _ x, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain ⟨ev, hv, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    change ExprKeysInOrd P ev
    exact convExpr_keysIn_ord hkey hself htbl x (fun j hj => hI j (List.mem_cons_of_mem _ hj)) hv
  | .str _, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨bytes, _, h⟩ := exceptBind_ok h
    cases hs : String.fromUTF8? bytes with
    | none => simp [hs, Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some _ => simp only [hs, pure, Except.pure, Except.ok.injEq] at h; subst v; trivial
  | .nat _, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v; trivial
  | .app f a, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨ef, hf, h⟩ := exceptBind_ok h
    obtain ⟨ea, ha, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    exact ⟨convExpr_keysIn_ord hkey hself htbl f (fun j hj => hI j (List.mem_append_left _ hj)) hf,
      convExpr_keysIn_ord hkey hself htbl a (fun j hj => hI j (List.mem_append_right _ hj)) ha⟩
  | .lam t b, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨et, ht, h⟩ := exceptBind_ok h
    obtain ⟨eb, hb, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    exact ⟨convExpr_keysIn_ord hkey hself htbl t (fun j hj => hI j (List.mem_append_left _ hj)) ht,
      convExpr_keysIn_ord hkey hself htbl b (fun j hj => hI j (List.mem_append_right _ hj)) hb⟩
  | .all t b, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨et, ht, h⟩ := exceptBind_ok h
    obtain ⟨eb, hb, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    exact ⟨convExpr_keysIn_ord hkey hself htbl t (fun j hj => hI j (List.mem_append_left _ hj)) ht,
      convExpr_keysIn_ord hkey hself htbl b (fun j hj => hI j (List.mem_append_right _ hj)) hb⟩
  | .letE _ _ t x b, hI, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨et, ht, h⟩ := exceptBind_ok h
    obtain ⟨ex, hx, h⟩ := exceptBind_ok h
    obtain ⟨eb, hb, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst v
    exact ⟨convExpr_keysIn_ord hkey hself htbl t
        (fun j hj => hI j (List.mem_append_left _ (List.mem_append_left _ hj))) ht,
      convExpr_keysIn_ord hkey hself htbl x
        (fun j hj => hI j (List.mem_append_left _ (List.mem_append_right _ hj))) hx,
      convExpr_keysIn_ord hkey hself htbl b (fun j hj => hI j (List.mem_append_right _ hj)) hb⟩
  | .share i, _, v, h => by
    simp only [Ix.Kernel.Reader.convExpr] at h
    cases hget : tbl[i.toNat]? with
    | none => simp [hget, Ix.Kernel.Reader.malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some r =>
      simp only [hget] at h
      exact htbl r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)) v h

private theorem memberReader_read_keysIn_ord {cx : Ix.Kernel.Reader.Ctx .anon} {src : Ixon.Constant}
    {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {P : Key .anon → Prop}
    (hkey : ∀ i ∈ usedRefIdxs src, ∀ x, src.refs[i]? = some x → ∀ k, cx.keyAt x = .ok k → P k)
    (hself : ∀ j m k, self j = some m → m = .ok k → P k)
    {ie : Ixon.Expr} (hI : ∀ i ∈ exprRefIdxs ie, i ∈ usedRefIdxs src)
    {v : Expr .anon}
    (h : (Ix.Kernel.Reader.MemberReader.mk' cx src param self).read ie = .ok v) :
    ExprKeysInOrd P v := by
  let ecx : Ix.Kernel.Reader.ECx .anon :=
    ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
  have hkeyE : ∀ i : UInt64, i.toNat ∈ usedRefIdxs src → ∀ k, ecx.keyAt i = .ok k → P k := by
    intro i hi k hk
    unfold Ix.Kernel.Reader.ECx.keyAt at hk
    dsimp only [ecx] at hk
    cases hget : src.refs[i.toNat]? with
    | none => simp [hget, Ix.Kernel.Reader.malformed] at hk
    | some x => simp only [hget] at hk; exact hkey i.toNat hi x hget k hk
  have hinv : ∀ (entries : List Ixon.Expr)
      (tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      (∀ entry ∈ entries, ∀ i ∈ exprRefIdxs entry, i ∈ usedRefIdxs src) →
      (∀ m ∈ tbl.toList, ∀ u, m = .ok u → ExprKeysInOrd P u) →
      ∀ m ∈ (Ingress.buildShareTblGo ecx tbl entries).toList,
        ∀ u, m = .ok u → ExprKeysInOrd P u := by
    intro entries
    induction entries with
    | nil => intro tbl _ ht; exact ht
    | cons entry rest ih =>
      intro tbl hen ht
      simp only [Ingress.buildShareTblGo]
      apply ih _ (fun e he => hen e (List.mem_cons_of_mem _ he))
      intro m hm u hu
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ht m hm u hu
      · exact convExpr_keysIn_ord hkeyE hself ht entry (hen entry List.mem_cons_self) hu
  obtain ⟨hctxEq, htblEq⟩ := Ingress.memberReader_mk'_eq cx src param self
  unfold Ix.Kernel.Reader.MemberReader.read at h
  rw [hctxEq, htblEq] at h
  unfold Ingress.buildShareTbl at h
  refine convExpr_keysIn_ord hkeyE hself ?_ ie hI h
  exact hinv src.sharing.toList #[]
    (fun entry hen _ hi => List.mem_append_left _ (List.mem_flatMap.mpr ⟨entry, hen, hi⟩))
    (fun m hm => by simp at hm)

private theorem keysIn_of_majorKey {P : Key .anon → Prop} {rc : Ixon.Recursor} {tyP : Expr .anon}
    {k : Key .anon} (h : ExprKeysInOrd P tyP) (hm : majorKey rc tyP = some k) :
    P k := by
  have hstrip : ∀ (n : Nat) {e body : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      ExprKeysInOrd P e → e.stripPis n = some (bs, body) →
      ExprKeysInOrd P body := by
    intro n
    induction n with
    | zero =>
      intro e body bs he hs
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.2]; exact he
    | succ n ih =>
      intro e body bs he hs
      cases e <;> simp only [Expr.stripPis] at hs <;> try cases hs
      obtain ⟨⟨_, _⟩, hs1, hp⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨_, rfl⟩ := Prod.mk.inj hp
      exact ih he.2 hs1
  have hfn : ∀ {e : Expr .anon}, ExprKeysInOrd P e →
      ExprKeysInOrd P e.getAppFn := by
    intro e
    induction e with
    | app f a ihf _ => intro h; exact ihf h.1
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => intro h; exact h
  unfold majorKey binderDom headKey at hm
  cases hs : tyP.stripPis (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat) with
  | none => rw [hs] at hm; cases hm
  | some p =>
    rcases p with ⟨bs, body⟩
    rw [hs] at hm
    cases body with
    | forallE d b m =>
      simp only [Option.bind_some] at hm
      have hd : ExprKeysInOrd P d := (hstrip _ h hs).1
      have hdg := hfn hd
      cases hg : d.getAppFn <;> rw [hg] at hm hdg <;> try cases hm
      exact hdg
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | proj _ _ _ => cases hm

private theorem usedRef_of_rec_majorKey {t : RoleTable} {E₀ : Ixon.Env} {rb a : _root_.Address}
    {crb c_ip : Ixon.Constant} {rs : Array Ixon.MutConst} {j : Nat} {r : Ixon.Recursor}
    {tyP : Expr .anon} {ip : Ixon.InductiveProj}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hrj : rs[j]? = some (.recr r))
    (hread : (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP)
    (hmaj : majorKey r tyP = some (keyOf t a))
    (hrecA : recordOf E₀ a = some c_ip) (hinfo : c_ip.info = .iPrj ip) :
    UsedRef E₀ rb a := by
  let P : Key .anon → Prop := fun k =>
    (∃ i ∈ usedRefIdxs crb, ∃ x, crb.refs[i]? = some x ∧ k = keyOf t x) ∨
    (∃ idx m, rs[idx]? = some m ∧ k = keyOf t (memberAddr rb idx m))
  have hI : ∀ i ∈ exprRefIdxs r.typ, i ∈ usedRefIdxs crb := by
    intro i hi
    have hmr : i ∈ mutRefIdxs (.recr r) := List.mem_append_left _ hi
    unfold usedRefIdxs
    rw [hFamRec.muts]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨.recr r, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hrj), hmr⟩)
  have hkeys : ExprKeysInOrd P tyP := by
    refine memberReader_read_keysIn_ord
      (cx := readCtx t (fun x => E₀.blobs.get? x)) (src := crb) (param := id)
      (self := blockSelf t rb rs) ?_ ?_ hI hread
    · intro i hi x hx k hk
      have hkeq : k = keyOf t x := LoadedReads.readCtx_keyAt_inv ht _ x k hk
      exact Or.inl ⟨i, hi, x, hx, hkeq⟩
    · intro idx m k hm hk
      unfold blockSelf at hm
      cases hget : rs[idx]? with
      | none => rw [hget] at hm; cases hm
      | some mc =>
        rw [hget] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        subst hm
        obtain rfl := Except.ok.inj hk
        exact Or.inr ⟨idx, mc, hget, rfl⟩
  rcases keysIn_of_majorKey hkeys hmaj with ⟨i, hi, x, hx, hkEq⟩ | ⟨idx, mc, hmc, hkEq⟩
  · have hxa : a = x := Core.keyOf_inj htwf hkEq
    subst hxa
    exact ⟨crb, i, hFamRec.record, hi, hx⟩
  · exfalso
    have haddr : a = memberAddr rb idx mc := Core.keyOf_inj htwf hkEq
    have hrecM := hFamRec.members idx mc hmc
    rw [haddr] at hrecA
    have hcEq := Option.some.inj (hrecA.symm.trans hrecM)
    obtain ⟨r', rfl⟩ := hFamRec.recs mc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmc))
    have hinf := congrArg Ixon.Constant.info hcEq
    rw [hinfo] at hinf
    exact nomatch hinf

private theorem inLogic_of_not_outsideLogicAt {E₀ : Ixon.Env} {a : _root_.Address}
    {c_ip cb : Ixon.Constant} {ip : Ixon.InductiveProj}
    (hS : ∀ x, Ix.Cert.recordAt E₀ x = recordOf E₀ x)
    (hrec : recordOf E₀ a = some c_ip) (hinfo : c_ip.info = .iPrj ip)
    (hblk : recordOf E₀ ip.block = some cb)
    (hnout : ¬ OutsideLogicAt E₀ a) : InLogic cb := by
  by_contra hnot
  apply hnout
  refine ⟨c_ip, (hS a).trans hrec, Or.inr ⟨cb, ?_, hnot⟩⟩
  have hown : Ix.Cert.ownerOf a c_ip = ip.block := by simp [Ix.Cert.ownerOf, hinfo]
  rw [hown]
  exact (hS ip.block).trans hblk

private theorem hashedRecord_in_store {calls : List (Call F)} {E₀ : Ixon.Env}
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    {bytes : ByteArray} {c : Ixon.Constant}
    (hh : Hashed calls bytes) (hsz : bytes.size < 4294967296)
    (hde : Ixon.deConstantExact bytes = .ok c) :
    recordOf E₀ (_root_.Address.blake3Pure bytes) = some c := by
  have hde' : Ixon.deConstant bytes = .ok c := by
    unfold Ixon.deConstantExact Ixon.runGetExact at hde
    unfold Ixon.deConstant Ixon.runGet
    cases hr : EStateM.run Ixon.getConstant { idx := 0, bytes } with
    | error e s => rw [hr] at hde; cases hde
    | ok a s =>
      rw [hr] at hde
      dsimp only at hde ⊢
      split at hde
      · exact hde
      · cases hde
  obtain ⟨lc, hget, hraw, _⟩ := hcov bytes c hh hsz hde' hde
  simp only [recordOf, hget, Option.bind_some, hraw, hde]
  rfl

private theorem rawConvExpr_nil_to_any {refs recurAddrs : List _root_.Address}
    {univs : List Ixon.Univ} {sharing : List Ixon.Expr}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F}
    {bound : Nat} {e : Ixon.Expr} {kp : SV}
    (r : Ingress.RawConvExpr refs [] univs sharing blobs h bound e kp) :
    Ingress.RawConvExpr refs recurAddrs univs sharing blobs h bound e kp := by
  induction r with
  | var hidx cell => exact .var hidx cell
  | sort huIdx hu rl cell => exact .sort huIdx hu rl cell
  | ref hrIdx href hd ra hls rls cell => exact .ref hrIdx href hd ra hls rls cell
  | recur _ hrec _ _ _ _ _ => simp at hrec
  | prj htIdx hfIdx href hd ra _ cell ih => exact .prj htIdx hfIdx href hd ra ih cell
  | str hbIdx href hmem rbs hs cell => exact .str hbIdx href hmem rbs hs cell
  | nat hbIdx href hmem hcanon rlimbs hlast hval cell =>
    exact .nat hbIdx href hmem hcanon rlimbs hlast hval cell
  | app _ _ cell ihf iha => exact .app ihf iha cell
  | lam rl _ _ cell iht ihb => exact .lam rl iht ihb cell
  | all rl _ _ cell iht ihb => exact .all rl iht ihb cell
  | letE _ _ _ cell iht ihv ihb => exact .letE iht ihv ihb cell
  | share hidx hsh _ ih => exact .share hidx hsh ih

private theorem get_ci_iprj_blk_size_lt {a : Bytes.Address} {x_addr r : SV}
    {h h' : Heap F} {cs : List (Call F)} {raw : ByteArray} {c : Ixon.Constant} {ip : Ixon.InductiveProj}
    (unique : ¬ HashConflict cs)
    (ha : Bytes.RepAddressRef addrTy h a x_addr)
    (ev : ObsFn W "Ingress::get_ci" [x_addr] h r h' cs)
    (hhRaw : Hashed cs raw) (hkeyRaw : _root_.Address.blake3Pure raw = ixAddr a)
    (hdeRaw : Ixon.deConstantExact raw = .ok c) (hinfoC : c.info = .iPrj ip) :
    raw.size < 4294967296 ∧
    ∃ (blk : ByteArray) (cb : Ixon.Constant),
      blk.size < 4294967296 ∧ Hashed cs blk ∧ _root_.Address.blake3Pure blk = ip.block ∧
      Ixon.deConstantExact blk = .ok cb := by
  have contraInfo : ∀ {cs12 : List (Call F)} {m2 : Heap F} {res : SV}
      (ev14 : ObsFn W "Ingress::load_verified_constant" [x_addr] h res m2 cs12)
      (_ : ∀ cl ∈ cs12, cl ∈ cs)
      (hnot : ∀ c₀, Ingress.RepConstant m2 c₀ res → c₀.info ≠ .iPrj ip), False := by
    intro cs12 m2 res ev14 hsub12 hnot
    obtain ⟨_, rawL, c₀, hhash0, haddr0, hexact0, _, _, _, _, _, _, cRep0⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    have hsame := same_bytes_of_noConflict unique (Core.hashed_mono hsub12 hhash0) hhRaw (haddr0.trans hkeyRaw.symm)
    rw [hsame] at hexact0
    have hcEq := Except.ok.inj (hexact0.symm.trans hdeRaw)
    subst hcEq
    exact hnot c₀ cRep0 hinfoC
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (ev14 := ev14) (hc423 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .Axio (ev14 := ev14) (hc515 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .Quot (ev14 := ev14) (hc606 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .Recr (ev14 := ev14) (hc1071 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .DPrj (ev14 := ev14) (hc675 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .CPrj (ev14 := ev14) (hc851 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .RPrj (ev14 := ev14) (hc926 := hc) .. =>
    exfalso; apply contraInfo ev14 (fun cl h => by rw [hc]; simp [h])
    intro c₀ ⟨_, _, _, _, _, hceq, hinf, _, _, _, _⟩ h
    have htag := (List.cons.inj (Aiur.Value.construct.inj hceq).2.2).1
    rw [← htag, h] at hinf; obtain ⟨_, hEq, _⟩ := hinf; simp at hEq
  | .IPrj (cs12 := cs12) (cs718 := cs718) (ev14 := ev14) (ev741 := ev741) (ev720 := ev720) (hc750 := hc) .. =>
    obtain ⟨_, rawL, c₀, hsz0, hhash0, haddr0, hexact0, _, _, _, _, _, _, cRep0⟩ :=
      Ingress.load_verified_constant_decode_bounded ha ev14
    have hsub12 : ∀ cl ∈ cs12, cl ∈ cs := fun cl h => by rw [hc]; simp [h]
    have hsameRaw := same_bytes_of_noConflict unique (Core.hashed_mono hsub12 hhash0) hhRaw (haddr0.trans hkeyRaw.symm)
    have hrawSz : raw.size < 4294967296 := by rw [← hsameRaw]; simpa [ByteArray.size] using hsz0
    rw [hsameRaw] at hexact0
    have hcEq := Except.ok.inj (hexact0.symm.trans hdeRaw)
    subst hcEq
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo0, _, _, _, _⟩ := cRep0
    have hinfoEq := (List.cons.inj (Aiur.Value.construct.inj hc_eq).2.2).1
    subst hinfoEq
    obtain ⟨ip', hci, _, hblkIx⟩ := Ingress.repConstantInfo_iPrj_inv hinfo0
    have hipEq := Ixon.ConstantInfo.iPrj.inj (hci.symm.trans hinfoC)
    subst hipEq
    obtain ⟨b, hbEq, hbRep⟩ := Ingress.repIxonAddressRef_to_core_ing hblkIx
    have hbRep' := Bytes.repAddressRef_heapMono₂ addrTy ev741.heap_extends hbRep
    match Obs.«Ingress::get_ci_iprj».obs ev720 with
    | .run (cs12 := csBlk) (ev14 := evBlk) (hc283 := hcBlk) .. =>
      obtain ⟨_, blkL, cb, hszB, hhashB, haddrB, hexactB, _, _, _, _, _, _, _⟩ :=
        Ingress.load_verified_constant_decode_bounded hbRep' evBlk
      have hsubBlk : ∀ cl ∈ csBlk, cl ∈ cs := fun cl h => by
        rw [hc]; simp [show cl ∈ cs718 by rw [hcBlk]; simp [h]]
      exact ⟨hrawSz, ⟨blkL.toArray⟩, cb, by simpa [ByteArray.size] using hszB,
        Core.hashed_mono hsubBlk hhashB, haddrB.trans hbEq, hexactB⟩

/-- **Complete discharge of `OrdinaryFamilyStageHooks.recReads`**: proves that every
`ConstAddrOf rb crb x` reads to its corresponding recursor entry in
`Declared.block (m0 :: dataRest) es` (`IxVM.Consistency.Reads` / `RecReads`).
Original member slots `j < members.size` have their target projection `ip` matched
unconditionally via `OriginalPrefix`; auxiliary nested-container slots `j ≥ members.size`
use `hauxTargetAgree` (agreement of `reconstruct_flat`'s auxiliary slot `ip` with the
recursor type's major-premise projection `ipM`). -/
theorem declaredBlock_reads_rec
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (husedRecLogic : ∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x)
    (hauxTargetAgree : ∀ (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV)
        (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
      (m0 :: dataRest).length ≤ j →
      rs[j]? = some (.recr r) →
      Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
      entries[j]? = some item →
      Declared.Target calls last item r ip →
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
      majorKey r tyP = some (keyOf t aM) →
      recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
      ip = ipM)
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    ∀ x, ConstAddrOf rb crb x →
      ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀ := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  obtain ⟨tr⟩ := extractStageFamilyTrace htrace.obsFam
  have hsib := siblings hbound htrace.subFam htrace.recRef
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  obtain ⟨source, members, first, inds, c', rs', delta, flat, entries, last, rows,
    hsrc, hmuts, hfirst, horder, hrecB, hmutsB, _, honlyR, hdelta,
    hgen, horigPref, _, hpins, _, hdecl, hslots, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans (hb₀ ▸ hrecA))
  subst source
  have hc'Eq : c' = crb := Option.some.inj (hrecB.symm.trans (hbRec ▸ hFamRec.record))
  subst c'
  have hrs'Eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  have hlenData : (m0 :: dataRest).length = members.size := by
    rw [(declaredMembers_length' hdecl).1]
    have h1 := congrArg List.length horder
    simpa [Array.length_toList] using h1.symm
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hrecR_tr : recordOf E₀ (ixAddr htrace.bRec) = some crb := by rw [htrace.recEq]; exact hFamRec.record
  obtain ⟨_, cR, msR, _, _, _, _, _, _, _, _, _, _, _,
    hashR, keyR, deR, mutsR, _, smallR, _⟩ := hsib
  have hcREq : cR = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecR_tr) hashR keyR deR
  subst cR
  have hmsREq : msR = rs := Ixon.ConstantInfo.muts.inj (mutsR.symm.trans hFamRec.muts)
  subst msR
  -- Extract `RepList` for `tr.originals` (with `a0` at `iprjAddr A 0`)
  have htr_orig : ∃ (a0 : ByteAddr) (restO : List ByteAddr),
      RepList addrListEnum AddressRef tr.h₇ (a0 :: restO) tr.originals ∧
      ixAddr a0 = Core.iprjAddr A 0 := by
    have haddr2 := Bytes.repAddressRef_heapMono₂ addrTy
      (htrace.locExt.trans (tr.ext₁.trans tr.ext₂)) htrace.ownerRef
    obtain ⟨_, bsO, cO, _, hashO, keyO, deO, _, _, _, _, _, _, repO⟩ :=
      Ingress.load_verified_constant_decode_bounded haddr2 tr.obsLoad
    have hcOEq : cO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono (fun cl h => htrace.subFam cl (tr.subLoad cl h)) hashO) keyO deO
    subst cO
    obtain ⟨_, _, _, _, _, ciO, infoO, _⟩ := repO
    have headO := (List.cons.inj (Aiur.Value.construct.inj ciO).2.2).1
    rw [← headO] at infoO
    obtain ⟨msO, shapeO, rowsO⟩ := Ingress.repConstantInfo_muts_inv infoO
    have hmsOEq : msO = members := Ixon.ConstantInfo.muts.inj (shapeO.symm.trans hmuts)
    subst msO
    have hmemO := membersRep_of_repMutConstList rowsO
    have ext36 : Heap.Extends tr.h₃ tr.h₆ := tr.ext₄.trans (tr.ext₅.trans tr.ext₆)
    have hmem6 := repList_heapMono₂ _ (fun _ _ _ _ _ p => p) ext36 hmemO
    have haddr6 := Bytes.repAddressRef_heapMono₂ addrTy (tr.ext₃.trans ext36) haddr2
    obtain ⟨_, xsO, repXsO, namesO⟩ := Ingress.build_recur_addrs_spec hmem6 haddr6 tr.obsOrigAddrs
    have hlenO : xsO.length = members.size := by
      have h1 := congrArg List.length namesO
      simp only [List.length_map, List.length_mapIdx, Array.length_toList] at h1
      exact h1
    have hpos : 0 < xsO.length := by
      rw [hlenO]
      exact (Array.getElem?_eq_some_iff.mp hfirst).1
    cases hxsEq : xsO with
    | nil => rw [hxsEq] at hpos; cases hpos
    | cons a0 restO =>
      rw [hxsEq] at repXsO namesO
      have ha0Eq : ixAddr a0 = Core.iprjAddr A 0 := by
        have h0 := congrArg (fun l => l[0]?) namesO
        simp only [List.getElem?_map, List.getElem?_cons_zero, Option.map_some, List.getElem?_mapIdx,
          Array.getElem?_toList, hfirst, Option.some.injEq] at h0
        rw [h0, htrace.ownerEq]
        rfl
      exact ⟨a0, restO, repXsO, ha0Eq⟩
  -- Extract `RepList` for `tr.recs` matching `rs`
  have htr_recs : ∃ (xsRec : List ByteAddr),
      RepList addrListEnum AddressRef tr.h₁₁ xsRec tr.recs ∧
      xsRec.length = rs.size ∧
      (∀ i m, rs[i]? = some m → Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo rb i m, #[], #[], #[], #[]⟩)) ∧
      xsRec.map ixAddr = (rs.toList.mapIdx fun i m =>
        Core.projAddr (Core.Specs.Callees.memberProjInfo rb i m)) := by
    have hrowsR := checkedRows hbound (fun cl h => htrace.subFam cl (tr.subFamilyRecs cl h))
      (Bytes.repAddressRef_heapMono₂ addrTy (tr.extToOriginals.trans tr.ext₁₀) htrace.recRef) tr.obsFamilyRecs
    rcases hrowsR with hsing | ⟨bsR2, cR2, msR2, xsR2, hhR2, hkR2, deR2, shR2, _, _, hprojR2, hrepR2, hlenR2, hnamesR2⟩
    · exfalso
      have hlen1 : tr.n = .field (1 : F) := by
        have hlenSpec := Lib.Lists.length_spec
          (by rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact tr.obsLenRecs)
          (by rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
              exact repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
                (tr.ext₁₂.trans (tr.ext₁₃.trans (tr.ext₁₄.trans tr.ext₁₅))) hsing)
        simpa using hlenSpec.1
      have hlt1 := tr.obsLt1
      rw [hlen1] at hlt1
      exact absurd ((Lib.less_than_fields_field hlt1).2.2.1.mp rfl) (Nat.lt_irrefl _)
    · have hcR2Eq : cR2 = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecR_tr) hhR2 hkR2 deR2
      subst cR2
      have hmsR2Eq : msR2 = rs := Ixon.ConstantInfo.muts.inj (shR2.symm.trans hFamRec.muts)
      subst msR2
      rw [htrace.recEq] at hprojR2 hnamesR2
      exact ⟨xsR2, hrepR2, hlenR2, hprojR2, hnamesR2⟩
  -- Extract `OriginalPrefix` for `tr.flat` (matching original slots `j < members.size`)
  have htr_flat_orig : ∃ (entriesTr : List SV) (hFlatEnd : Heap F),
      Heap.Extends hFlatEnd tr.h₂₄ ∧
      FlatValues hFlatEnd entriesTr tr.flat ∧
      OriginalPrefix calls htrace.b₀ hFlatEnd members.size entriesTr := by
    have haddr2 := Bytes.repAddressRef_heapMono₂ addrTy
      (htrace.locExt.trans (tr.ext₁.trans tr.ext₂)) htrace.ownerRef
    obtain ⟨_, bsO, cO, _, hashO, keyO, deO, _, _, _, _, _, _, repO⟩ :=
      Ingress.load_verified_constant_decode_bounded haddr2 tr.obsLoad
    have hcOEq : cO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
      (Core.hashed_mono (fun cl h => htrace.subFam cl (tr.subLoad cl h)) hashO) keyO deO
    subst cO
    obtain ⟨_, _, _, _, _, ciO, infoO, _⟩ := repO
    have headO := (List.cons.inj (Aiur.Value.construct.inj ciO).2.2).1
    rw [← headO] at infoO
    obtain ⟨msO, shapeO, _⟩ := Ingress.repConstantInfo_muts_inv infoO
    have hmsOEq : msO = members := Ixon.ConstantInfo.muts.inj (shapeO.symm.trans hmuts)
    subst msO
    have hsmallO : members.size < 2 ^ 39 := by
      have horig := originalRows hbound htrace.subFam
        (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
      obtain ⟨bs1, c1, ms1, _, _, _, _, _, _, _, _, _, hh1, hk1, de1, sh1, _, sm1, _⟩ := horig
      have hc1Eq : c1 = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hh1 hk1 de1
      subst c1
      have hms1Eq : ms1 = members := Ixon.ConstantInfo.muts.inj (sh1.symm.trans hmuts)
      subst ms1
      exact sm1
    have honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind := by
      intro m hm; rw [horder] at hm; obtain ⟨ind, _, rfl⟩ := List.mem_map.mp hm; exact ⟨ind, rfl⟩
    match Obs.«KernelModeled::check_nested_aux».obs tr.obsNestedAux with
    | .run _ _ csRF _ _ _ _ _ _ _ _ _ obsRecFlat e1 e2 _ e3 _ hrFlat hhFlat hcsN =>
      subst hrFlat hhFlat
      have hsubRF : ∀ cl ∈ csRF, cl ∈ calls := fun cl h =>
        htrace.subFam cl (tr.subNestedAux cl (by rw [hcsN]; simp [h]))
      have ext0_12 : Heap.Extends htrace.hBlkStart tr.h₁₂ :=
        htrace.locExt.trans (tr.extToOriginals.trans (tr.ext₁₀.trans (tr.ext₁₁.trans tr.ext₁₂)))
      obtain ⟨entriesTr, hfvTr, hprefTr⟩ := generatedPrefix unique
        (Core.hashed_mono (fun cl h => htrace.subFam cl (tr.subLoad cl h)) hashO)
        keyO deO hmuts hsmallO honlyI hsubRF
        (Bytes.repAddressRef_heapMono₂ addrTy ext0_12 htrace.ownerRef) obsRecFlat
      have extMid : Heap.Extends _ tr.h₁₃ :=
        e1.heap_extends.trans (e2.heap_extends.trans e3.heap_extends)
      have ext13_24 : Heap.Extends tr.h₁₃ tr.h₂₄ :=
        tr.ext₁₄.trans <| tr.ext₁₅.trans <| tr.ext₁₆.trans <| tr.ext₁₇.trans <| tr.ext₁₈.trans <|
          tr.ext₁₈'.trans <| tr.ext₁₉.trans <| tr.ext₂₀.trans <| tr.ext₂₁.trans <| tr.ext₂₂.trans <|
          tr.ext₂₃.trans tr.ext₂₄
      exact ⟨entriesTr, _, extMid.trans ext13_24, hfvTr, hprefTr⟩
  obtain ⟨a0, restO, hrepO7, ha0Eq⟩ := htr_orig
  obtain ⟨xsRec, hrepRec11, hxsRecLen, hprojRecHashed, hxsRecNames⟩ := htr_recs
  obtain ⟨entriesTr, hFlatEnd, extFlat24, hfvTr, hprefTr⟩ := htr_flat_orig
  -- Walk `tr.obsGenRecs` to extract per-slot `get_ci`, `check_generated_header`, `lookup`, `check_generated_major`
  have hslotObs : ∀ (todoXs : List ByteAddr) (k : Nat) (todo form rOut : SV)
      (hS0 hE0 : Heap F) (csG : List (Call F)),
      RepList addrListEnum AddressRef hS0 todoXs todo →
      FlatValues hS0 entriesTr tr.flat →
      (∀ cl ∈ csG, cl ∈ calls) →
      ObsFn W "KernelModeled::check_generated_recs"
        [tr.clean, htrace.ptrBlk, htrace.locator, tr.originals, tr.flat, tr.own,
          tr.recs, todo, tr.n, tr.np, tr.bnl, tr.off, .field (k : F), form]
        hS0 rOut hE0 csG →
      ∀ i a, todoXs[i]? = some a →
        ∃ (ptr ci rHdr expected aux args levels rMaj : SV)
          (h1 h2 h3 h4 h5 : Heap F) (csCi csHdr csMaj : List (Call F)),
          Heap.Extends hS0 h1 ∧
          AddressRef h1 a ptr ∧
          (∀ cl ∈ csCi, cl ∈ calls) ∧
          ObsFn W "Ingress::get_ci" [ptr] h1 ci h2 csCi ∧
          (∃ vCi, loadValue h2 ci = .ok vCi ∧
            (∀ cl ∈ csHdr, cl ∈ calls) ∧
            ObsFn W "KernelModeled::check_generated_header"
              [tr.clean, htrace.ptrBlk, htrace.locator, tr.originals, tr.recs,
                ptr, tr.n, tr.np, tr.bnl, tr.off, .field ((k + i : Nat) : F), vCi]
              h2 rHdr h3 csHdr ∧
            (k + i < 72057594037927936 →
              entriesTr[k + i]? = some (.tuple [expected, aux, args, levels])) ∧
            Heap.Extends h3 h4 ∧
            (∃ nl ty rp ni nm nn rules kb uns owner slot,
              vCi = .construct Core.kciEnum "Rec"
                [nl, ty, rp, ni, nm, nn, rules, kb, uns, owner, slot] ∧
              (∀ cl ∈ csMaj, cl ∈ calls) ∧
              ObsFn W "KernelModeled::check_generated_major"
                [ty, tr.np, nm, nn, ni, expected, aux, args, levels] h4 rMaj h5 csMaj)) := by
    intro todoXs
    induction todoXs with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hi; cases hi
    | cons a rest ih =>
      intro k todo form rOut hS0 hE0 csG hrep hfv hsubG evG i b hi
      match Obs.«KernelModeled::check_generated_recs».obs evG with
      | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load hrep nil
      | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap)
          (cs_bgubmney := csCi0) (cs_mkaushvk := csHdr0) (cs_pmyjqkpi := csMaj0)
          (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
          (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
          (ev_fcjknpdw := parent) (sg_oilrznoi := branch) (ev_ioyfqqok := build)
          (ev_gkizwbda := canonical) (op_oytmuboa := inc) (ev_edzjiadz := later)
          (hc_gtnunfxa := children) .. =>
        obtain ⟨_, _, same, addrRef, tailRef⟩ := Lib.rep_cons_of_load hrep cons
        injection same with he ht; subst he ht
        have extra : Heap.Extends parentHeap levelHeap := by
          match branch with
          | .n1 (hm_nylvawtz := alloc) .. | .other (hm_gkuczwro := alloc) .. =>
            rw [alloc]; exact Heap.Extends.snoc _ _
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          have hsubLoad : ∀ cl ∈ csCi0, cl ∈ calls := fun cl hc => hsubG cl (by rw [children]; simp [hc])
          have hsubCheck : ∀ cl ∈ csHdr0, cl ∈ calls := fun cl hc => hsubG cl (by rw [children]; simp [hc])
          have hsubMajor : ∀ cl ∈ csMaj0, cl ∈ calls := fun cl hc => hsubG cl (by rw [children]; simp [hc])
          refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            Heap.Extends.refl _, addrRef, hsubLoad, load,
            _, held, hsubCheck, by simpa using check,
            fun hlt => FlatValues.atIndex (FlatValues.mono (load.heap_extends.trans check.heap_extends) hfv)
              (by simpa using hlt) selected,
            selected.heap_extends,
            _, _, _, _, _, _, _, _, _, _, _, rfl, hsubMajor, major⟩
        | succ i' =>
          have extStep := load.heap_extends.trans <| check.heap_extends.trans <|
            selected.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans <|
            extra.trans <| build.heap_extends.trans canonical.heap_extends
          simp only [Aiur.evalBinOp, Except.ok.injEq] at inc
          rw [← inc, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
          rw [show k + (i' + 1) = k + 1 + i' by omega]
          obtain ⟨ptr, ci, rHdr, expected, aux, args, levels, rMaj,
            h1, h2, h3, h4, h5, csCi, csHdr, csMaj,
            extLater, restOut⟩ :=
            ih (k + 1) _ _ _ _ _ _
              (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extStep tailRef)
              (FlatValues.mono extStep hfv)
              (fun cl hc => hsubG cl (by rw [children]; simp [hc])) later i' b (by simpa using hi)
          exact ⟨ptr, ci, rHdr, expected, aux, args, levels, rMaj,
            h1, h2, h3, h4, h5, csCi, csHdr, csMaj,
            extStep.trans extLater, restOut⟩
  have hlogRb : InLogic crb := by
    unfold InLogic
    rw [hFamRec.muts]
    intro m hm
    obtain ⟨r, rfl⟩ := hFamRec.recs m hm
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hm
    rw [Array.getElem?_toList] at hidx
    exact (hpins.1 idx r hidx).1
  have hIndKeyFirst : IndKeyAt t (recordOf E₀) (keyOf t (memberAddr A 0 (.indc first))) A 0 first := by
    have hproj0 := (hmembersA members hmuts 0 (.indc first) hfirst).1
    exact ⟨memberAddr A 0 (.indc first), memberProjection A 0 (.indc first),
      ⟨0, A⟩, c, members, rfl, hproj0, rfl, rfl, rfl,
      hrecA, hmuts, hfirst, rfl, rfl, hlogA⟩
  intro x hx
  rcases hx with ⟨_, hstand⟩ | ⟨ms, j, m, hms, hmj, hmem | ⟨ind, k, rfl, _, _⟩⟩
  · unfold Standalone at hstand
    rw [hFamRec.muts] at hstand
    rcases hstand with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · have hmsEq : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hFamRec.muts)
    subst ms
    obtain ⟨r, rfl⟩ := hFamRec.recs m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmj))
    subst hmem
    have hmjList : rs.toList[j]? = some (.recr r) := by rwa [Array.getElem?_toList]
    obtain ⟨e, heAt, hrecIn⟩ := hslots.2 j r hmjList
    have hmemBlock : ConstantInfo.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2 ∈
        Declared.block (m0 :: dataRest) es := by
      unfold Declared.block
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? heAt))
    obtain ⟨heKey, heRaw, heParams, heTyR, item, ip, hitemAt, hTarget, hRules⟩ := hrecIn
    rw [hbRec] at heKey heTyR
    refine ⟨_, hmemBlock, heKey, memberProjection rb j (.recr r), hFamRec.members j (.recr r) hmj, ?_⟩
    have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hmj).1
    have hjU64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    show ReadsRecord t (recordOf E₀) (fun z => E₀.blobs.get? z) (memberAddr rb j (.recr r))
      (memberProjection rb j (.recr r))
      (.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2)
      (.rPrj ⟨j.toUInt64, rb⟩)
    refine ⟨crb, rs, r, ⟨hFamRec.record, hFamRec.muts, by simpa [hjU64] using hmj,
      by simp [memberProjection, hjU64], by simp [memberAddr, hjU64], hlogRb⟩, ?_⟩
    obtain ⟨tyP, htyP⟩ := exprReader_param_exists (p₂ := id) heTyR
    have hrepRec24 : RepList addrListEnum AddressRef tr.h₂₄ xsRec tr.recs :=
      repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (tr.ext₁₂.trans <| tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans <|
          tr.ext₁₆.trans <| tr.ext₁₇.trans <| tr.ext₁₈.trans <| tr.ext₁₈'.trans <| tr.ext₁₉.trans <|
          tr.ext₂₀.trans <| tr.ext₂₁.trans <| tr.ext₂₂.trans <| tr.ext₂₃.trans tr.ext₂₄) hrepRec11
    have hjXs : j < xsRec.length := hxsRecLen.symm ▸ hjLt
    obtain ⟨ptr, ci, rHdr, expected, aux, args, levels, rMaj,
      h1, h2, h3, h4, h5, csCi, csHdr, csMaj,
      ext24_1, haddr1, hsubCi, evCi, vCi, hldCi, hsubHdr, evHdr, htrAtJ, ext3_4,
      nlV, tyV, rpV, niV, nmV, nnV, rulesV, kbV, unsV, ownerV, slotV, hvCiEq, hsubMaj, evMaj⟩ :=
      hslotObs xsRec 0 tr.recs (.field 0) _ tr.h₂₄ htrace.hFamEnd tr.csGenRecs
        hrepRec24 (FlatValues.mono extFlat24 hfvTr)
        (fun cl h => htrace.subFam cl (tr.subGenRecs cl h)) tr.obsGenRecs
        j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs)
    -- Pin `evCi` to `(crb, rs, j, r)`
    obtain ⟨_, dataCi, cCi, _, hhCi, hkeyCi, hdeCi, _, _, hpCi, hrawCi⟩ :=
      Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCi) haddr1 evCi
    have haddrJ : ixAddr (xsRec[j]'hjXs) =
        _root_.Address.blake3Pure (Ixon.serConstant ⟨.rPrj ⟨j.toUInt64, rb⟩, #[], #[], #[], #[]⟩) := by
      have h1 := congrArg (fun l => l[j]?) hxsRecNames
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjXs, Option.map_some,
        List.getElem?_mapIdx, Array.getElem?_toList, hmj, Option.some.injEq] at h1
      exact h1
    have hprojJHashed : Hashed calls (Ixon.serConstant ⟨.rPrj ⟨j.toUInt64, rb⟩, #[], #[], #[], #[]⟩) :=
      hprojRecHashed j (.recr r) hmj
    have hsameCi := same_bytes_of_noConflict unique (Core.hashed_mono hsubCi hhCi) hprojJHashed
      (hkeyCi.trans haddrJ)
    subst dataCi
    have hprojWf : (⟨.rPrj ⟨j.toUInt64, rb⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF := by
      refine ⟨?_, by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
        by simp, by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
      rw [← htrace.recEq]; exact htrace.bRec.size_toArray
    have hcCiEq := Except.ok.inj (hdeCi.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWf))
    subst cCi
    simp only [Ingress.GetCIRawResult] at hrawCi
    obtain ⟨-, payloadB, cB, msB, rB, vB, inCallB, keyB, deB, _, infoB, memB, actB, repB⟩ := hrawCi
    have hcBEq : cB = crb := hS.record_eq (hS.recordOf_eq_recordAt _ ▸ hFamRec.record)
      (Core.hashed_mono hsubCi inCallB) keyB deB
    subst cB
    have hmsBEq : msB = rs := Ixon.ConstantInfo.muts.inj (infoB.symm.trans hFamRec.muts)
    subst msB
    rw [hjU64, Array.getElem?_toList, hmj] at memB
    have hrBEq := Ixon.MutConst.recr.inj (Option.some.inj memB)
    subst rB
    have hvBEq := Except.ok.inj (actB.symm.trans hldCi)
    subst vB
    obtain ⟨hrLvls, hrParams, hrIndices, hrMotives, hrMinors, _,
      tyPtrB, _, _, _, _, _, hshapeB, hrawTyB, _⟩ := repB
    rw [hvCiEq] at hshapeB
    have hfB := (Aiur.Value.construct.inj hshapeB).2.2
    simp only [List.cons.injEq] at hfB
    obtain ⟨hnlV, htyV, hrpV, hniV, hnmV, hnnV, _⟩ := hfB
    subst hnlV htyV hrpV hniV hnmV hnnV
    have hhdrSc : ∃ (rC : SV) (hPreC hEndC : Heap F) (csC : List (Call F))
        (hPreW hEndW : Heap F) (rW : SV) (csW : List (Call F)),
        tr.np = .field (r.params.toNat : F) ∧
        Heap.Extends h2 hPreC ∧
        ObsFn W "KernelModeled::check_carriers" [tyV, .field (r.params.toNat : F), tr.originals]
          hPreC rC hEndC csC ∧
        Heap.Extends h2 hPreW ∧
        (⟨"KernelCheck::validate_expr_well_scoped", [tyV, .field 0, .field (r.lvls.toNat : F)], hPreW⟩ : Call F) ∈ calls ∧
        ObsFn W "KernelCheck::validate_expr_well_scoped"
          [tyV, .field 0, .field (r.lvls.toNat : F)] hPreW rW hEndW csW := by
      match Obs.«KernelModeled::check_generated_header».obs (hvCiEq ▸ evHdr) with
      | .run (m_szntdslr := hPreW0) (hv_zoyjsilb := hshH) (ev_fwmeaddx := oEq)
          (ev_szazyqwh := fAddr) (ev_tafvrboq := tEq) (heq_zznrrnfa := rpEq)
          (ev_iiwjbhsh := mChk) (ev_fsttmrab := cChk) (ev_wpzdvuuy := wChk)
          (hc_sgljalbe := hcsH) .. =>
        have hfH := (Aiur.Value.construct.inj hshH).2.2
        simp only [List.cons.injEq] at hfH
        obtain ⟨hnlH, htyH, hrpH, _⟩ := hfH
        have hnpEq : tr.np = .field (r.params.toNat : F) := rpEq.symm.trans hrpH.symm
        rw [← rpEq, ← htyH, ← hrpH] at cChk
        rw [← htyH, ← hnlH] at wChk
        have extC := oEq.heap_extends.trans <| fAddr.heap_extends.trans <|
          tEq.heap_extends.trans mChk.heap_extends
        have hcallW' : (⟨"KernelCheck::validate_expr_well_scoped",
            [tyV, .field 0, .field (r.lvls.toNat : F)], hPreW0⟩ : Call F) ∈ calls := by
          rw [← htyH, ← hnlH] at hcsH
          exact hsubHdr _ (by rw [hcsH]; simp)
        exact ⟨_, _, _, _, _, _, _, _, hnpEq, extC, cChk,
          extC.trans cChk.heap_extends, hcallW', wChk⟩
    obtain ⟨_, hPreC, hEndC, csC, hPreW, hEndW, rW, csW,
      htrNpEq, ext2_C, evCarriers, ext2_W, hcallW, evW⟩ := hhdrSc
    have htyP_bRec : (exprReader t (fun x => E₀.blobs.get? x) crb id
        (blockSelf t (ixAddr bRec) rs)).read r.typ = .ok tyP := hbRec.symm ▸ htyP
    have hrawTyB' : Ingress.RawConvExpr crb.refs.toList
        (Ingress.blockRecurAddrs (ixAddr bRec) rs.toList)
        crb.univs.toList crb.sharing.toList _ h2 4294967295 r.typ tyV :=
      rawConvExpr_nil_to_any hrawTyB
    obtain ⟨_, hbdTyP, hdefTyP⟩ :=
      Assembly.validate_expr_well_scoped_spec hbound hrLvls hrawTyB' ext2_W htyP_bRec evW hcallW
    obtain ⟨Rty, Ety, hrawTmEx, heraseTy⟩ :=
      rawOfRead_stage ht hS.blobs hrLvls (Ingress.HashedPairs.sub hsubCi hpCi)
        hrawTyB' htyP_bRec hbdTyP hdefTyP
    have hrawTm : Decl.RawTm (Core.keyOf t) 0 ghost0 h2 0 Rty Ety tyV := hrawTmEx.toRawTm
    -- 1. `familyKey`
    have ext7_C : Heap.Extends tr.h₇ hPreC :=
      (tr.ext₈.trans <| tr.ext₉.trans <| tr.ext₁₀.trans <| tr.ext₁₁.trans <| tr.ext₁₂.trans <|
        tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans <| tr.ext₁₆.trans <| tr.ext₁₇.trans <|
        tr.ext₁₈.trans <| tr.ext₁₈'.trans <| tr.ext₁₉.trans <| tr.ext₂₀.trans <| tr.ext₂₁.trans <|
        tr.ext₂₂.trans <| tr.ext₂₃.trans tr.ext₂₄).trans (ext24_1.trans (evCi.heap_extends.trans ext2_C))
    have hrepO_C := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext7_C hrepO7
    have hfamKey : familyKey r tyP = some (keyOf t (memberAddr A 0 (.indc first))) := by
      have h := check_carriers_familyKey_ord hrParams heraseTy (hrawTm.mono ext2_C) hrepO_C ha0Eq evCarriers
      simpa [Core.iprjAddr, Core.projAddr, memberAddr, memberProjection, LoadedReads.keyOf_eq] using h
    -- 2. `majorKey` + `IndKeyAt` via `check_generated_major` / `rec_major_pins`
    have hmajStep : ∃ (aIndM : Bytes.Address) (ipM : Ixon.InductiveProj) (c_ipM cbM : Ixon.Constant)
        (msM : Array Ixon.MutConst) (indM : Ixon.Inductive) (hTar : Heap F),
        Heap.Extends h4 hTar ∧
        majorKey r tyP = some (keyOf t (ixAddr aIndM)) ∧
        IndKeyAt t (recordOf E₀) (keyOf t (ixAddr aIndM)) ipM.block ipM.idx.toNat indM ∧
        recordOf E₀ (ixAddr aIndM) = some c_ipM ∧ c_ipM.info = .iPrj ipM ∧
        (∀ aExp, Bytes.RepAddressRef addrTy hTar aExp expected → aIndM = aExp) := by
      match Obs.«KernelModeled::check_generated_major».obs (htrNpEq ▸ evMaj) with
      | .run (op_crowbjhf := add1) (op_nysfanhj := add2) (ev_qayclaln := evPins)
          (ev_lsutwlwt := evEqT) (heq_fqzdfvrt := okT) (hc_sgljalbe := hcsM) .. =>
        have hadd1 := Decl.evalBinOp_add_nat r.params.toNat r.motives.toNat add1
        rw [hadd1] at add2
        have hadd2 := Decl.evalBinOp_add_nat (r.params.toNat + r.motives.toNat) r.minors.toNat add2
        rw [hadd2] at evPins
        have ext2_4 : Heap.Extends h2 h4 := evHdr.heap_extends.trans ext3_4
        obtain ⟨aIndM, mPre, mCi, pCi, csCiM, _, _, _, _, _, _, _, _,
          haPre, haPinsEnd, hsubCiP, evGetInd, ldInd, hmajK⟩ :=
          rec_major_pins_majorKey_and_getCi (by omega) heraseTy (hrawTm.mono ext2_4) evPins
        have hsubCiM : ∀ cl ∈ csCiM, cl ∈ calls := fun cl hc =>
          hsubMaj cl (by rw [hcsM]; simp [hsubCiP cl hc])
        obtain ⟨_, rawM, c_ipM, _, hhRawM, hkeyRawM, hdeRawM, _, htvRawM, _, hrawResM⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCiM) haPre evGetInd
        obtain ⟨_, _, rawT, cT, ipM, _, _, _, _, _, hdigT, hhRawT, hdeRawT, hinfoT, _⟩ :=
          targetParent (RomBound.bounded_mono hbound hsubCiM) evGetInd ldInd
        have hrawEq : rawM = rawT := same_bytes_of_noConflict unique
          (Core.hashed_mono hsubCiM hhRawM) (Core.hashed_mono hsubCiM hhRawT)
          (hkeyRawM.trans (hdigT.eq haPre).symm)
        subst rawT
        have hcTEq := Except.ok.inj (hdeRawM.symm.trans hdeRawT)
        subst cT
        have huniqCiM : ¬ HashConflict csCiM := fun ⟨b1, b2, h1, h2, hne, heq⟩ =>
          unique ⟨b1, b2, Core.hashed_mono hsubCiM h1, Core.hashed_mono hsubCiM h2, hne, heq⟩
        obtain ⟨hszRawM, blkSz, _, hszBlkM, hhBlkSz, hkeyBlkSz, _⟩ :=
          get_ci_iprj_blk_size_lt huniqCiM haPre evGetInd hhRawM hkeyRawM hdeRawM hinfoT
        simp only [Ingress.GetCIRawResult, hinfoT] at hrawResM
        obtain ⟨-, payM, cbM, msM, indM, _, inCallM, keyBlkM, deBlkM, _, infoBlkM, memBlkM, _, _⟩ := hrawResM
        have hpayEq : payM = blkSz := same_bytes_of_noConflict unique
          (Core.hashed_mono hsubCiM inCallM) (Core.hashed_mono hsubCiM hhBlkSz)
          (keyBlkM.trans hkeyBlkSz.symm)
        subst payM
        have hrecIpM : recordOf E₀ (ixAddr aIndM) = some c_ipM := by
          rw [← hkeyRawM]
          exact hashedRecord_in_store hcov (Core.hashed_mono hsubCiM hhRawM) hszRawM hdeRawM
        have hrecBlkM : recordOf E₀ ipM.block = some cbM := by
          rw [← keyBlkM]
          exact hashedRecord_in_store hcov (Core.hashed_mono hsubCiM inCallM) hszBlkM deBlkM
        obtain ⟨hcanC, hcanA⟩ := LoadedReads.iprj_canonical indM hdeRawM htvRawM hinfoT
        have haddrCan : ixAddr aIndM = memberAddr ipM.block ipM.idx.toNat (.indc indM) :=
          hkeyRawM.symm.trans hcanA
        have husedA : UsedRef E₀ rb (ixAddr aIndM) :=
          usedRef_of_rec_majorKey ht htwf hFamRec hmj htyP hmajK hrecIpM hinfoT
        have hlogCbM : InLogic cbM :=
          inLogic_of_not_outsideLogicAt (fun z => (hS.recordOf_eq_recordAt z).symm)
            hrecIpM hinfoT hrecBlkM (husedRecLogic _ husedA)
        have hIndKeyM : IndKeyAt t (recordOf E₀) (keyOf t (ixAddr aIndM)) ipM.block ipM.idx.toNat indM :=
          ⟨ixAddr aIndM, c_ipM, ipM, cbM, msM, rfl, hrecIpM, hinfoT, rfl, rfl,
            hrecBlkM, infoBlkM, by rwa [← Array.getElem?_toList], hcanC, haddrCan, hlogCbM⟩
        refine ⟨aIndM, ipM, c_ipM, cbM, msM, indM, _, evPins.heap_extends,
          hmajK, hIndKeyM, hrecIpM, hinfoT, fun aExp haExp => ?_⟩
        rw [okT] at evEqT
        have heq := (Lib.address_eq_spec evEqT haPinsEnd haExp).1
        by_contra hne
        rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at heq
        exact absurd (Aiur.Value.field.inj heq) one_ne_zero
    obtain ⟨aIndM, ipM, c_ipM, cbM, msM, indM, hTar, ext4_Tar, hmajK, hIndKeyM,
      hrecIpM, hinfoIpM, htarEqExp⟩ := hmajStep
    -- 3. Identify `ip = ipM` (unconditional for original slots `j < members.size`; via `hauxTargetAgree` for aux slots)
    have hipEq : ip = ipM := by
      by_cases hjOrig : j < members.size
      · -- Original slot `j < members.size`: both `horigPref` and `hprefTr` pin `expected` to `memberAddr A j`!
        obtain ⟨xs1, aux1, hE1, hL1, hOrig1, _⟩ := horigPref
        have hj1 : j < xs1.length := hL1 ▸ hjOrig
        have hitem1 : entries[j]? = xs1[j]? := by rw [hE1, List.getElem?_append_left hj1]
        have hxs1At : xs1[j]? = some item := hitem1.symm.trans hitemAt
        obtain ⟨exp1, _, _, a1, hitemEq1, haRef1, ha1Dig, hhProj1⟩ := hOrig1 j item hxs1At
        obtain ⟨aT, expT, _, _, _, _, rawT, cT, _, _, _, hitemEqT, haRefT, hhRawT,
          hkeyT, hdeT, hinfT, _⟩ := hTarget
        have htu := hitemEq1.symm.trans hitemEqT
        injection htu with hls; injection hls with hexpEq _
        subst hexpEq
        have ha1EqT : a1 = aT := IxVMRep.repAddressRef_det U32.Goldilocks.compatible haRef1 haRefT
        subst ha1EqT
        have hsameT : rawT = Ixon.serConstant ⟨.iPrj ⟨j.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩ :=
          same_bytes_of_noConflict unique hhRawT hhProj1 (hkeyT.trans ha1Dig)
        subst rawT
        have hprojWfT : (⟨.iPrj ⟨j.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
          ⟨b₀.size_toArray, by change 0 < UInt64.size; decide, by simp,
           by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
           by simp, Ixon.bindersWireWF_empty⟩
        have hcTEq := Except.ok.inj (hdeT.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWfT))
        subst cT
        have hip_orig : ip = ⟨j.toUInt64, A⟩ := by
          have h1 := Ixon.ConstantInfo.iPrj.inj hinfT.symm
          rw [hb₀] at h1; exact h1
        -- Similarly for `entriesTr[j]` via `hprefTr`!
        obtain ⟨xs2, aux2, hE2, hL2, hOrig2, _⟩ := hprefTr
        have hj2 : j < xs2.length := hL2 ▸ hjOrig
        have htrJ : entriesTr[j]? = some (.tuple [expected, aux, args, levels]) := by
          simpa using htrAtJ (by omega)
        have hxs2At : xs2[j]? = some (.tuple [expected, aux, args, levels]) := by
          rw [hE2, List.getElem?_append_left hj2] at htrJ
          exact htrJ
        obtain ⟨exp2, _, _, a2, hitemEq2, haRef2, ha2Dig, hhProj2⟩ := hOrig2 j _ hxs2At
        injection hitemEq2 with hls2; injection hls2 with hexpEq2 _
        subst hexpEq2
        have extFlatTar : Heap.Extends hFlatEnd hTar :=
          extFlat24.trans (ext24_1.trans (evCi.heap_extends.trans (evHdr.heap_extends.trans
            (ext3_4.trans ext4_Tar))))
        have haIndEq2 : aIndM = a2 := htarEqExp a2 (Bytes.repAddressRef_heapMono₂ addrTy extFlatTar haRef2)
        subst haIndEq2
        have hprojWf2 : (⟨.iPrj ⟨j.toUInt64, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
          ⟨htrace.b₀.size_toArray, by change 0 < UInt64.size; decide, by simp,
           by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
           by simp, Ixon.bindersWireWF_empty⟩
        have hc2Eq : (⟨.iPrj ⟨j.toUInt64, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant) = c_ipM :=
          hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecIpM) hhProj2 ha2Dig.symm
            (Ixon.Verify.deConstantExact_serConstant _ hprojWf2)
        have hipM_orig : ipM = ⟨j.toUInt64, A⟩ := by
          have h1 := congrArg Ixon.Constant.info hc2Eq
          rw [hinfoIpM] at h1
          have h2 := Ixon.ConstantInfo.iPrj.inj h1.symm
          rw [htrace.ownerEq] at h2; exact h2
        exact hip_orig.trans hipM_orig.symm
      · exact hauxTargetAgree j r ip ipM entries last flat delta item tyP (ixAddr aIndM) c_ipM
          (by rw [hlenData]; omega) hmj hgen hitemAt hTarget htyP hmajK hrecIpM hinfoIpM
    subst hipEq
    -- 4. Assemble `RecReads`!
    have hlvlsEq : r.lvls.toNat = first.lvls.toNat + delta := (hpins.1 j r hmj).2.2.2.2.1
    have hdecEq : decide (r.lvls.toNat = first.lvls.toNat + 1) = (delta == 1) := by
      have hd : delta = 0 ∨ delta = 1 := by omega
      rcases hd with rfl | rfl <;> simp [hlvlsEq]
    have hpsEq : e.params = Ix.Kernel.Reader.recLps
        (decide (r.lvls.toNat = first.lvls.toNat + 1)) (List.range first.lvls.toNat) := by
      rw [heParams, hdecEq]; rfl
    have hszRules : r.rules.size = indM.ctors.size := by
      obtain ⟨_, _, _, _, _, bytesT, _, _, cbT, msT, indT,
        _, _, _, _, _, _, hhBlkT, hkeyBlkT, hdeBlkT, hmutsT, hindT, _, hmapFields⟩ := hTarget
      obtain ⟨_, _, _, cbM', msM', _, _, _, _, _, hrecBM, hmutsM, hmsM, _, _, _⟩ := hIndKeyM
      have hcbEq : cbT = cbM' :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecBM) hhBlkT hkeyBlkT hdeBlkT
      subst cbT
      have hmsEq := Ixon.ConstantInfo.muts.inj (hmutsT.symm.trans hmutsM)
      subst msT
      have hindEq := Ixon.MutConst.indc.inj (Option.some.inj (hindT.symm.trans hmsM))
      subst indT
      have hlen := congrArg List.length hmapFields
      simpa [Array.length_toList] using hlen
    have hsplitEq : ConstantInfo.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2 =
        ConstantInfo.recInfo ⟨keyOf t (memberAddr rb j (.recr r)), e.params, e.type⟩
          (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
          (r.params.toNat + r.motives.toNat + r.minors.toNat) e.rules := by
      simp [Eliminator.split, heKey, heRaw, Ix.Kernel.Reader.recRecordOf]
    unfold RecReads
    refine ⟨tyP, e.type, keyOf t (memberAddr A 0 (.indc first)), keyOf t (ixAddr aIndM),
      A, ip.block, 0, ip.idx.toNat, first, indM, e.params, e.rules,
      htyP, hfamKey, hIndKeyFirst, hmajK, hIndKeyM, hpsEq,
      by rw [heParams]; exact heTyR, hszRules,
      by rw [heParams]; simpa [hbRec] using hRules, hsplitEq⟩
  · exfalso
    obtain ⟨r, hr⟩ := hFamRec.recs (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? (by
      have hmsEq : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hFamRec.muts)
      subst ms; exact hmj)))
    cases hr

#guard_kernel_axioms IxVM_A.Ordinary.exprReader_param_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declaredBlock_reads_rec [propext, Classical.choice, Quot.sound]

/-! ## Section 3: Classical oracle pin soundness (`emptyOraclePins_sound`) -/

/-- Empty oracle pins delegate to `mkCtorsOracle` and `mkRecsOracle`'s built-in classical
`rulesJ` fallbacks and discharge all five oracle-pin soundness fields trivially. -/
theorem emptyOraclePins_sound :
    let annPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon) := fun _ _ _ => none
    let infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon) := fun _ _ _ => none
    let srtPinC : Env .anon → Nat → Expr .anon → Option Level := fun _ _ _ => none
    let annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon) := fun _ _ _ => none
    (∀ env' d e e', annPinC env' d e = some e' → rulesJ.annot env' d e e') ∧
    (∀ env' d e ty, infPinC env' d e = some ty → rulesJ.infer env' d e ty) ∧
    (∀ env' d e ty, infPinC env' d e = some ty → ∃ u, rulesJ.sort env' d ty u) ∧
    (∀ env' d ty u, srtPinC env' d ty = some u → rulesJ.sort env' d ty u) ∧
    (∀ env' d e e', annPinR env' d e = some e' → rulesJ.annot env' d e e') := by
  dsimp only
  exact ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h),
    (fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h),
    (fun _ _ _ _ h => nomatch h)⟩

#guard_kernel_axioms IxVM_A.Ordinary.emptyOraclePins_sound [propext, Classical.choice, Quot.sound]

/-- `ExtractFormers.canonBinderAnn` agrees with `LoadedReads.canonAnn` at `List.range nl`. -/
theorem canonAnn_of_canonBinderAnn {src : Ixon.Constant} {nl : Nat} {root : F}
    {e : Ixon.Expr} {E_rd E' : Expr .anon}
    (h : canonBinderAnn src nl root e E_rd = some E') :
    LoadedReads.canonAnn src (List.range nl) root e E_rd = some E' := by
  classical
  unfold canonBinderAnn at h
  split at h
  · next hex =>
    unfold LoadedReads.canonAnn LoadedReads.canonTree
    rw [dite_eq_left hex]
    exact h
  · cases h

/-- Canonical sort of member `m0`'s former telescope (`EndsAt`). -/
noncomputable def ordFormerSort (m0 : Member) : Level :=
  open Classical in
  if h : ∃ u, EndsAt (m0.raw.params + m0.raw.indices) m0.type u then
    Classical.choose h
  else .zero

theorem ordFormerSort_eq {m0 : Member} {u : Level}
    (h : EndsAt (m0.raw.params + m0.raw.indices) m0.type u) :
    ordFormerSort m0 = u := by
  classical
  have huniq : ∀ {n : Nat} {e : Expr .anon} {u₁ u₂ : Level}, EndsAt n e u₁ → EndsAt n e u₂ → u₁ = u₂ := by
    intro n e u₁ u₂ h₁ h₂
    induction h₁ generalizing u₂ with
    | sort => cases h₂; rfl
    | pi _ ih => cases h₂ with | pi h₂' => exact ih h₂'
  have hex : ∃ u', EndsAt (m0.raw.params + m0.raw.indices) m0.type u' := ⟨u, h⟩
  unfold ordFormerSort
  rw [dite_eq_left hex]
  exact huniq (Classical.choose_spec hex) h

/-- A constructor's canonical binder annotation matching raw expression `e` at depth 0. -/
def CtorCanonMatch (E₀ : Ixon.Env) (B : _root_.Address) (data : List Member)
    (env : Env .anon) (e e' : Expr .anon) : Prop :=
  rulesJ.annot env 0 e e' ∧
  ∃ (src : Ixon.Constant) (ms : Array Ixon.MutConst)
    (i : Nat) (hi : i < data.length) (ind : Ixon.Inductive)
    (j : Nat) (hj : j < (data[i]'hi).shape.ctors.length) (ct : Ixon.Constructor),
    Ix.Cert.recordAt E₀ B = some src ∧
    src.info = .muts ms ∧
    ms[i]? = some (.indc ind) ∧
    ind.ctors[j]? = some ct ∧
    ((data[i]'hi).shape.ctors[j]'hj).1.type = e ∧
    canonBinderAnn src ct.lvls.toNat
      (((Ingress.mutsRootOffset ms.toList i : Nat) : F) + 1 + (j : F))
      ct.typ e = some e'

/-- Constructor annotation oracle pin returning the block record's canonical binder annotation
whenever one exists and satisfies `rulesJ.annot`. -/
noncomputable def canonCtorAnnPin (E₀ : Ixon.Env) (B : _root_.Address) (data : List Member) :
    Env .anon → Nat → Expr .anon → Option (Expr .anon) :=
  fun env d e =>
    open Classical in
    if h : d = 0 ∧ ∃ e', CtorCanonMatch E₀ B data env e e' then
      some (Classical.choose h.2)
    else none

/-- Two-tier sort-minimizing type inference pin: prefers a type reducing to `Prop` (`eval = 0`),
then a type reducing to a level `≤ u0`, falling back to `none`. -/
noncomputable def bestSortInfPin (u0 : Level) :
    Env .anon → Nat → Expr .anon → Option (Expr .anon) :=
  fun env d e =>
    open Classical in
    if h0 : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u = 0) then
      some (Classical.choose h0)
    else if hle : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ u0) then
      some (Classical.choose hle)
    else none

/-- Two-tier sort-minimizing `ensureSort` pin matching `bestSortInfPin u0`. -/
noncomputable def bestSortSrtPin (u0 : Level) :
    Env .anon → Nat → Expr .anon → Option Level :=
  fun env d t =>
    open Classical in
    if h0 : ∃ u, rulesJ.sort env d t u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u = 0) then
      some (Classical.choose h0)
    else if hle : ∃ u, rulesJ.sort env d t u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ u0) then
      some (Classical.choose hle)
    else none

/-- Canonical constructor-stage oracle table for ordinary family `(E₀, A, m0 :: dataRest)`. -/
noncomputable def ordCtorsOracle (E₀ : Ixon.Env) (A : _root_.Address)
    (m0 : Member) (dataRest : List Member) : OracleTables :=
  mkCtorsOracle (m0 :: dataRest)
    (canonCtorAnnPin E₀ A (m0 :: dataRest))
    (bestSortInfPin (ordFormerSort m0))
    (bestSortSrtPin (ordFormerSort m0))

theorem ordOraclePins_sound (E₀ : Ixon.Env) (A : _root_.Address)
    (m0 : Member) (dataRest : List Member) :
    let annPinC := canonCtorAnnPin E₀ A (m0 :: dataRest)
    let infPinC := bestSortInfPin (ordFormerSort m0)
    let srtPinC := bestSortSrtPin (ordFormerSort m0)
    let annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon) := fun _ _ _ => none
    (∀ env' d e e', annPinC env' d e = some e' → rulesJ.annot env' d e e') ∧
    (∀ env' d e ty, infPinC env' d e = some ty → rulesJ.infer env' d e ty) ∧
    (∀ env' d e ty, infPinC env' d e = some ty → ∃ u, rulesJ.sort env' d ty u) ∧
    (∀ env' d ty u, srtPinC env' d ty = some u → rulesJ.sort env' d ty u) ∧
    (∀ env' d e e', annPinR env' d e = some e' → rulesJ.annot env' d e e') := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ h => nomatch h⟩
  · intro env' d e e' h
    unfold canonCtorAnnPin at h
    split at h
    · next hcond =>
      obtain ⟨hd, hex⟩ := hcond
      have heq := Option.some.inj h
      rw [← heq]
      subst hd
      exact (Classical.choose_spec hex).1
    · cases h
  · intro env' d e ty h
    unfold bestSortInfPin at h
    split at h
    · next h0 =>
      rw [← Option.some.inj h]
      exact (Classical.choose_spec (Classical.choose_spec h0)).1
    · split at h
      · next hle =>
        rw [← Option.some.inj h]
        exact (Classical.choose_spec (Classical.choose_spec hle)).1
      · cases h
  · intro env' d e ty h
    unfold bestSortInfPin at h
    split at h
    · next h0 =>
      rw [← Option.some.inj h]
      exact ⟨_, (Classical.choose_spec (Classical.choose_spec h0)).2.1⟩
    · split at h
      · next hle =>
        rw [← Option.some.inj h]
        exact ⟨_, (Classical.choose_spec (Classical.choose_spec hle)).2.1⟩
      · cases h
  · intro env' d ty u h
    unfold bestSortSrtPin at h
    split at h
    · next h0 =>
      rw [← Option.some.inj h]
      exact (Classical.choose_spec h0).1
    · split at h
      · next hle =>
        rw [← Option.some.inj h]
        exact (Classical.choose_spec hle).1
      · cases h

private theorem ordCtorsOracle_field_sort {E₀ : Ixon.Env} {A : _root_.Address}
    {m0 : Member} {dataRest : List Member} {env₁ : Env .anon}
    {isProp large : Bool} {resSort : Level} {nP nF : Nat}
    {xFvs idxArgs : List (Expr .anon)} {sorts : List Level}
    (hresEq : ∀ φ : LevelParam → Nat, Level.eval φ resSort = Level.eval φ (ordFormerSort m0))
    (hfs : FieldSortsJ rulesJ env₁ isProp large resSort nP xFvs idxArgs nF sorts)
    {k : Nat} (hk : k < nF) {fv : Expr .anon} {u : Level}
    (hfv : xFvs[k]? = some fv) (hu : sorts[k]? = some u) :
    let T_ctors := ordCtorsOracle E₀ A m0 dataRest
    ∃ ty u',
      T_ctors.inf env₁ (nP + k) fv.fvarTypeD = some ty ∧
      T_ctors.srt env₁ (nP + k) ty = some u' ∧
      (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ resSort) ∧
      (isProp = true → large = true →
        (∀ φ : LevelParam → Nat, Level.eval φ u' = 0) ∨ idxArgs.contains fv = true) := by
  classical
  dsimp only
  obtain ⟨fv₀, ty₀, u₀, hfv₀, hu₀, hinf₀, hsrt₀, hdata₀, hprop₀⟩ := hfs.2 k hk
  have hfvEq : fv₀ = fv := Option.some.inj (hfv₀.symm.trans hfv)
  have huEq : u₀ = u := Option.some.inj (hu₀.symm.trans hu)
  subst fv₀ u₀
  set u0 := ordFormerSort m0
  by_cases h0 : ∃ ty u', rulesJ.infer env₁ (nP + k) fv.fvarTypeD ty ∧
      rulesJ.sort env₁ (nP + k) ty u' ∧ (∀ φ : LevelParam → Nat, Level.eval φ u' = 0)
  · have hinfPin : bestSortInfPin u0 env₁ (nP + k) fv.fvarTypeD = some (Classical.choose h0) := by
      unfold bestSortInfPin; rw [dite_eq_left h0]
    have hty1 : ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose h0) u' ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u' = 0) :=
      let ⟨u', _, hs, hz⟩ := Classical.choose_spec h0
      ⟨u', hs, hz⟩
    have hsrtPin : bestSortSrtPin u0 env₁ (nP + k) (Classical.choose h0) = some (Classical.choose hty1) := by
      unfold bestSortSrtPin; rw [dite_eq_left hty1]
    have hz' : ∀ φ : LevelParam → Nat, Level.eval φ (Classical.choose hty1) = 0 :=
      (Classical.choose_spec hty1).2
    refine ⟨Classical.choose h0, Classical.choose hty1, ?_, ?_, ?_, ?_⟩
    · simp only [ordCtorsOracle, mkCtorsOracle, u0, hinfPin]
    · simp only [ordCtorsOracle, mkCtorsOracle, u0, hsrtPin]
    · intro _ φ; rw [hz' φ]; exact Nat.zero_le _
    · intro _ _; exact Or.inl hz'
  · by_cases hle : ∃ ty u', rulesJ.infer env₁ (nP + k) fv.fvarTypeD ty ∧
        rulesJ.sort env₁ (nP + k) ty u' ∧ (∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ u0)
    · have hinfPin : bestSortInfPin u0 env₁ (nP + k) fv.fvarTypeD = some (Classical.choose hle) := by
        unfold bestSortInfPin; rw [dite_eq_right h0, dite_eq_left hle]
      have hty1_le : ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose hle) u' ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ u0) :=
        let ⟨u', _, hs, hle'⟩ := Classical.choose_spec hle
        ⟨u', hs, hle'⟩
      have hty1_not0 : ¬ ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose hle) u' ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u' = 0) := by
        intro ⟨u', hs, hz⟩
        have hinf1 : rulesJ.infer env₁ (nP + k) fv.fvarTypeD (Classical.choose hle) :=
          (Classical.choose_spec (Classical.choose_spec hle)).1
        exact h0 ⟨Classical.choose hle, u', hinf1, hs, hz⟩
      have hsrtPin : bestSortSrtPin u0 env₁ (nP + k) (Classical.choose hle) = some (Classical.choose hty1_le) := by
        unfold bestSortSrtPin; rw [dite_eq_right hty1_not0, dite_eq_left hty1_le]
      have hle' : ∀ φ : LevelParam → Nat, Level.eval φ (Classical.choose hty1_le) ≤ Level.eval φ u0 :=
        (Classical.choose_spec hty1_le).2
      refine ⟨Classical.choose hle, Classical.choose hty1_le, ?_, ?_, ?_, ?_⟩
      · simp only [ordCtorsOracle, mkCtorsOracle, u0, hinfPin]
      · simp only [ordCtorsOracle, mkCtorsOracle, u0, hsrtPin]
      · intro _ φ; rw [hresEq φ]; exact hle' φ
      · intro hp hl
        rcases hprop₀ hp hl with hz | hmem
        · exact absurd ⟨ty₀, u, hinf₀, hsrt₀, hz⟩ h0
        · exact Or.inr hmem
    · have hinfPin : bestSortInfPin u0 env₁ (nP + k) fv.fvarTypeD = none := by
        unfold bestSortInfPin; rw [dite_eq_right h0, dite_eq_right hle]
      have hexInf : ∃ ty u', rulesJ.infer env₁ (nP + k) fv.fvarTypeD ty ∧
          rulesJ.sort env₁ (nP + k) ty u' := ⟨ty₀, u, hinf₀, hsrt₀⟩
      have hty1_not0 : ¬ ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose hexInf) u' ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u' = 0) := by
        intro ⟨u', hs, hz⟩
        exact h0 ⟨Classical.choose hexInf, u', (Classical.choose_spec (Classical.choose_spec hexInf)).1, hs, hz⟩
      have hty1_notle : ¬ ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose hexInf) u' ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ u0) := by
        intro ⟨u', hs, hle'⟩
        exact hle ⟨Classical.choose hexInf, u', (Classical.choose_spec (Classical.choose_spec hexInf)).1, hs, hle'⟩
      have hsrtPin : bestSortSrtPin u0 env₁ (nP + k) (Classical.choose hexInf) = none := by
        unfold bestSortSrtPin; rw [dite_eq_right hty1_not0, dite_eq_right hty1_notle]
      have hexSrt : ∃ u', rulesJ.sort env₁ (nP + k) (Classical.choose hexInf) u' :=
        ⟨_, (Classical.choose_spec (Classical.choose_spec hexInf)).2⟩
      refine ⟨Classical.choose hexInf, Classical.choose hexSrt, ?_, ?_, ?_, ?_⟩
      · simp only [ordCtorsOracle, mkCtorsOracle, u0, hinfPin, dite_eq_left hexInf]
      · simp only [ordCtorsOracle, mkCtorsOracle, u0, hsrtPin, dite_eq_left hexSrt]
      · intro hnp
        exact absurd ⟨ty₀, u, hinf₀, hsrt₀, fun φ => by rw [← hresEq φ]; exact hdata₀ hnp φ⟩ hle
      · intro hp hl
        rcases hprop₀ hp hl with hz | hmem
        · exact absurd ⟨ty₀, u, hinf₀, hsrt₀, hz⟩ h0
        · exact Or.inr hmem

#guard_kernel_axioms IxVM_A.Ordinary.canonAnn_of_canonBinderAnn [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordOraclePins_sound [propext, Classical.choice, Quot.sound]

/-! ## Section 4: Stage 1 discharge (`hstage1`) -/

/-- `KernelRoles::role_ctx_without_axioms` preserves `Core.RCRep t lim`. -/
theorem role_ctx_without_axioms_rcRep {t : RoleTable} {lim : Option Nat}
    {rc r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hrc : Core.RCRep t lim h rc)
    (ev : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h r h' cs) :
    Core.RCRep t lim h' r := by
  obtain ⟨tbl, ax, node, hld, hshape, htbl⟩ := hrc
  match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
  | .Mk_Nil x_tbl x_lim ld hr hh _ =>
    rw [hr, hh]
    exact ⟨tbl, ax, node, hld, hshape, htbl⟩
  | .Mk_Node x_tbl x_lim _ _ _ _ _ ld hr hh _ =>
    rw [hld] at ld
    rcases hshape with ⟨n, hlim, hlt, rfl⟩ | ⟨_, rfl⟩
    · injection ld with hv; injection hv with _ _ hxs
      injection hxs with hxt hxs1; injection hxs1 with hxl _
      subst hxt hxl
      refine ⟨tbl, _, _, by
          rw [hr, hh]
          simpa [Aiur.Value.type] using Ingress.loadValue_snoc h (.construct "KernelRoles::RoleCtxNode" "Mk"
            [tbl, .field (n : F), .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" []]),
        .inl ⟨n, hlim, hlt, rfl⟩, ?_⟩
      exact Core.TableRep.mono (by rw [hh]; exact Heap.Extends.snoc h _) htbl
    · simp at ld
  | .Assumed_Nil x_tbl ld hr hh _ =>
    rw [hr, hh]
    exact ⟨tbl, ax, node, hld, hshape, htbl⟩
  | .Assumed_Node x_tbl _ _ _ _ _ ld hr hh _ =>
    rw [hld] at ld
    rcases hshape with ⟨_, _, _, rfl⟩ | ⟨hlim, rfl⟩
    · simp at ld
    · injection ld with hv; injection hv with _ _ hxs
      injection hxs with hxt _
      subst hxt
      refine ⟨tbl, _, _, by
          rw [hr, hh]
          simpa [Aiur.Value.type] using Ingress.loadValue_snoc h (.construct "KernelRoles::RoleCtxNode" "Assumed"
            [tbl, .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" []]),
        .inr ⟨hlim, rfl⟩, ?_⟩
      exact Core.TableRep.mono (by rw [hh]; exact Heap.Extends.snoc h _) htbl
  | .MkEval _ _ _ _ ld _ _ _ | .AssumedEval _ _ _ ld _ _ _ =>
    rw [hld] at ld
    rcases hshape with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at ld

/-- **Complete discharge of `OrdinaryFamilyStageHooks`'s `hstage1` field**: extracts
`check_originals`, `peers_agree`, `RepKLevel`, `Core.RCRep`, `RepList`, `BlobCoverage`,
and member alignment directly from `OrdinaryGateTrace`, `RunStore`, `Bounded`, `t.check`,
`hfreshA`, and `Declared.ReadsBlock`. -/
theorem ordinaryStage1_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant}
    {lim : Option Nat} {env : Env .anon}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    ∀ (p₀ : BlockParts .anon),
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
        (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none) := by
  intro cS p₀ hparts hpMembers hpNP hpLps hpLarge
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  obtain ⟨tr⟩ := extractStageFamilyTrace htrace.obsFam
  have hrcMid : Core.RCRep t lim htrace.hMid htrace.rcBlk :=
    Core.RCRep.mono htrace.locExt htrace.rcRep
  have hrcClean : Core.RCRep t lim tr.h₁ tr.clean :=
    role_ctx_without_axioms_rcRep hrcMid tr.obsClean
  have ext1_8 : Heap.Extends tr.h₁ tr.h₈ :=
    tr.ext₂.trans <| tr.ext₃.trans <| tr.ext₄.trans <| tr.ext₅.trans <|
      tr.ext₆.trans <| tr.ext₇.trans tr.ext₈
  have ext1_Peers : Heap.Extends tr.h₁ tr.blockElimTrace.h₂ :=
    ext1_8.trans tr.blockElimTrace.extToPeers
  have ext1_Orig : Heap.Extends tr.h₁ tr.h₉ := ext1_8.trans tr.ext₉
  -- Extract `bytes, src, ms, xs` directly from `tr.obsLoad` and `tr.obsOrigAddrs`
  have haddr2 := Bytes.repAddressRef_heapMono₂ addrTy
    (htrace.locExt.trans (tr.ext₁.trans tr.ext₂)) htrace.ownerRef
  obtain ⟨_, bytesL, src, _, hashL, keyL, deL, _, _, _, _, _, _, repL⟩ :=
    Ingress.load_verified_constant_decode_bounded haddr2 tr.obsLoad
  have hbytesHashed : Hashed calls ⟨bytesL.toArray⟩ :=
    Core.hashed_mono (fun cl h => htrace.subFam cl (tr.subLoad cl h)) hashL
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hsrcEq : src = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
    hbytesHashed keyL deL
  subst src
  obtain ⟨_, _, _, _, _, ciL, infoL, _⟩ := repL
  have headL := (List.cons.inj (Aiur.Value.construct.inj ciL).2.2).1
  rw [← headL] at infoL
  obtain ⟨ms, hmuts, rowsL⟩ := Ingress.repConstantInfo_muts_inv infoL
  have hmemL := membersRep_of_repMutConstList rowsL
  have horig := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have horigKeep := horig
  obtain ⟨bsO, cO, msO, _, _, _, _, _, _, _, _, _, hhO, hkO, deO, shO, _, smO, _, hprojO, _⟩ := horigKeep
  have hcOEq : cO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhO hkO deO
  subst cO
  have hmsOEq : msO = ms := Ixon.ConstantInfo.muts.inj (shO.symm.trans hmuts)
  subst msO
  -- Extract `xs`, `RepList` at `tr.h₇`, `xs.length = ms.size`, `xs.map ixAddr = ...`
  have ext3_6 : Heap.Extends tr.h₃ tr.h₆ := tr.ext₄.trans (tr.ext₅.trans tr.ext₆)
  have hmem6 := repList_heapMono₂ _ (fun _ _ _ _ _ p => p) ext3_6 hmemL
  have haddr6 := Bytes.repAddressRef_heapMono₂ addrTy (tr.ext₃.trans ext3_6) haddr2
  obtain ⟨_, xs, hrepXs7, hnamesXs⟩ := Ingress.build_recur_addrs_spec hmem6 haddr6 tr.obsOrigAddrs
  have hxsLen : xs.length = ms.size := by
    have h1 := congrArg List.length hnamesXs
    simp only [List.length_map, List.length_mapIdx, Array.length_toList] at h1
    exact h1
  -- Match `hread` with `(c, ms)`
  obtain ⟨first', hfirst0, hmemFields, _⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, hfirstR, horderR, _, _, _, _, _,
    _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcREq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀ ▸ hrecA))
  subst source
  have hmsREq : members = ms := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts)
  subst members
  -- `htrace.b₀ = b₀` (since both are `ByteAddr` with `ixAddr _ = A`!)
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
  subst hb₀ByteEq
  -- Extract `ℓ0 : KLevel` and `RepKLevel tr.blockElimTrace.h₂ ℓ0 tr.blockElimTrace.lvl0`
  have hlvl0 : ∃ ℓ0 : KLevel, RepKLevel tr.blockElimTrace.h₂ ℓ0 tr.blockElimTrace.lvl0 := by
    have hchkOrig := OriginalRows.checked hbound horig unique
    obtain ⟨_, cC, msC, cleanC, npC, nlC, hhC, hkC, deC, shC, _, _, _, everyC⟩ := hchkOrig
    have hcCEq : cC = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhC hkC deC
    subst cC
    have hmsCEq : msC = ms := Ixon.ConstantInfo.muts.inj (shC.symm.trans hmuts)
    subst msC
    have hfirstChk := everyC 0 first hfirstR
    obtain ⟨declared0, _, _, _, hread0, hbd0, hdef0, _⟩ := hfirstChk.former ht hS.blobs hbound
    obtain ⟨_, rfl, rfl, hnl0, hp0, hi0, _, _, _, _, _, _, _, _, _, _, _,
      hpairs0, hraw0, hadd0, hext0, ⟨_, htele0⟩, _⟩ := hfirstChk
    obtain ⟨_, _, rep0, erased0⟩ := rawOfRead_stage ht hS.blobs hnl0 hpairs0 hraw0 hread0 hbd0 hdef0
    rw [Decl.evalBinOp_add_nat _ _ hadd0] at htele0
    obtain ⟨u0, hend0⟩ := endOfFormer _ (by omega) (rep0.mono hext0) htele0
    have hdeclEnd0 : EndsAt (first.params.toNat + first.indices.toNat) declared0 u0 :=
      EndsAt.restore (erased0 ▸ hend0.erase)
    -- Pin `tr.blockElimTrace.obsCi` (slot 0 of `xs`) to `(c, ms, 0, first)`
    have hposXs : 0 < xs.length := by rw [hxsLen]; exact (Array.getElem?_eq_some_iff.mp hfirstR).1
    cases hxsCons : xs with
    | nil => rw [hxsCons] at hposXs; cases hposXs
    | cons a0 restXs =>
      rw [hxsCons] at hrepXs7 hnamesXs
      have hrep8 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) tr.ext₈ hrepXs7
      obtain ⟨_, _, hcons, ha0Ref, _⟩ := Lib.rep_cons_of_load hrep8 tr.blockElimTrace.ldCons
      injection hcons with ht0Eq _; subst ht0Eq
      have hsubCi : ∀ cl ∈ tr.blockElimTrace.csCi, cl ∈ calls :=
        fun cl h => htrace.subFam cl (tr.subBlockElim cl (tr.blockElimTrace.subCi cl h))
      obtain ⟨_, data0, c0, _, hh0, hk0, de0, _, _, hp0', hraw0'⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCi) ha0Ref tr.blockElimTrace.obsCi
      have ha0Eq : ixAddr a0 = _root_.Address.blake3Pure
          (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩) := by
        have h0 := congrArg (fun l => l[0]?) hnamesXs
        simp only [List.getElem?_map, List.getElem?_cons_zero, Option.map_some,
          List.getElem?_mapIdx, Array.getElem?_toList, hfirstR, Option.some.injEq] at h0
        exact h0
      have hproj0H : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩) :=
        hprojO 0 (.indc first) hfirstR
      have hsame0 := same_bytes_of_noConflict unique (Core.hashed_mono hsubCi hh0) hproj0H (hk0.trans ha0Eq)
      subst data0
      have hprojWf0 : (⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
        ⟨htrace.b₀.size_toArray, by change 0 < UInt64.size; decide, by simp,
         by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
         by simp, Ixon.bindersWireWF_empty⟩
      have hc0Eq := Except.ok.inj (de0.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWf0))
      subst c0
      simp only [Ingress.GetCIRawResult] at hraw0'
      obtain ⟨-, pay0, cB0, msB0, indB0, vB0, inCall0, keyB0, deB0, _, infoB0, memB0, actB0, repB0⟩ := hraw0'
      have hcB0Eq : cB0 = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
        (Core.hashed_mono hsubCi inCall0) keyB0 deB0
      subst cB0
      have hmsB0Eq : msB0 = ms := Ixon.ConstantInfo.muts.inj (infoB0.symm.trans hmuts)
      subst msB0
      rw [Array.getElem?_toList] at memB0
      have hindB0Eq := Ixon.MutConst.indc.inj (Option.some.inj (memB0.symm.trans hfirstR))
      subst indB0
      have hvB0Eq := Except.ok.inj (actB0.symm.trans tr.blockElimTrace.ldInd)
      subst vB0
      obtain ⟨_, _, _, _, _, tyPtr0, _, _, _, _, hshape0, hrawTy0⟩ := repB0
      have hfs := (Aiur.Value.construct.inj hshape0).2.2
      simp only [List.cons.injEq] at hfs
      obtain ⟨_, hty0, hnp0, hni0, _⟩ := hfs
      have haddT := tr.blockElimTrace.hadd
      rw [hnp0, hni0] at haddT
      have haddEq := Decl.evalBinOp_add_nat first.params.toNat first.indices.toNat haddT
      have hobsLvlT := tr.blockElimTrace.obsLvl
      rw [hty0, haddEq] at hobsLvlT
      obtain ⟨_, _, repLvl, erasedLvl⟩ := rawOfRead_stage ht hS.blobs hnl0
        (Ingress.HashedPairs.sub hsubCi hp0') hrawTy0 hread0 hbd0 hdef0
      have hrepLvl' := repLvl.mono tr.blockElimTrace.ext₁'
      exact ⟨u0, endOfSort (first.params.toNat + first.indices.toNat) (by omega)
        (EndsAt.restore (erasedLvl.symm ▸ hdeclEnd0.erase)) hrepLvl' hobsLvlT⟩
  obtain ⟨ℓ0, hℓ0⟩ := hlvl0
  -- Member alignment and freshness in `env`
  obtain ⟨_, hnP0⟩ := hfirst0 m0 rfl
  have hmemAlign : ∀ j (hj : j < (m0 :: dataRest).length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr htrace.b₀) j (.indc ind)) ∧
        (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader cS.t (fun x => E₀.blobs.get? x) c id (blockSelf cS.t (ixAddr htrace.b₀) ms)).read ind.typ =
          .ok (m0 :: dataRest)[j].type := by
    intro j hj
    obtain ⟨ind, ty, xs', hindJ, hmEq, htyR, _⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hj)
    have hparEq : p₀.nP = ind.params.toNat := by
      have h1 := (hmemFields _ (List.getElem_mem hj)).2.trans hnP0.symm
      rw [hmEq] at h1
      exact hpNP.trans h1.symm
    refine ⟨ind, hindJ, hparEq, ?_, ?_, ?_⟩
    · rw [hmEq]; simp [Declared.fromRecord]; rfl
    · rw [hmEq]; rfl
    · rw [hmEq]; exact htyR
  have hfreshM : ∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none := by
    intro m hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, ty, xs', hindJ, hmEq, _, _⟩ := declaredMembers_getElem' hdeclR hj
    have hmsJ : ms[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hca : ConstAddrOf A c (memberAddr A j (.indc ind)) :=
      Or.inr ⟨ms, j, .indc ind, hmuts, hmsJ, Or.inl rfl⟩
    have hmKey : m.key = keyOf t (memberAddr A j (.indc ind)) := by
      rw [hmEq]; simp [Declared.fromRecord, hb₀]
    rw [hmKey]
    exact hfreshA _ hca
  refine ⟨tr.csOriginals, tr.blockElimTrace.csPeers,
    tr.h₉, tr.h₁₀, tr.blockElimTrace.h₂, tr.blockElimTrace.h₃,
    tr.clean, htrace.ptrBlk, tr.originals, tr.np, tr.bnl, tr.rOrig,
    tr.clean, tr.originals, tr.bnl, tr.blockElimTrace.lvl0, tr.blockElimTrace.rPeers,
    ℓ0, ⟨bytesL.toArray⟩, c, ms, inds, xs, fun x => E₀.blobs.get? x,
    Core.RCRep.mono ext1_Orig hrcClean,
    Core.RCRep.mono ext1_Peers hrcClean,
    hℓ0, hbound, unique, hS.blobs, hbytesHashed, keyL, deL, hmuts, smO, horderR, hprojO,
    Bytes.repAddressRef_heapMono₂ addrTy (htrace.locExt.trans tr.extToOriginals) htrace.ownerRef,
    repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) (tr.ext₈.trans tr.ext₉) hrepXs7,
    repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) (tr.ext₈.trans tr.blockElimTrace.extToPeers) hrepXs7,
    hxsLen, hnamesXs,
    fun cl h => htrace.subFam cl (tr.subOriginals cl h), tr.obsOriginals,
    fun cl h => htrace.subFam cl (tr.subBlockElim cl (tr.blockElimTrace.subPeers cl h)),
    tr.blockElimTrace.obsPeers,
    hmemAlign, hfreshM⟩

#guard_kernel_axioms IxVM_A.Ordinary.role_ctx_without_axioms_rcRep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage1_discharge [propext, Classical.choice, Quot.sound]

/-! ## Section 5: `Decl.AuxRootSynced` projection-table freshness -/

/-- `Decl.AuxRootSynced env` + member freshness suffices to guarantee that every projection table
`projTableName ms.cvT.name` for the current block is fresh in `env_recs` (all that
`checkBlockTables` genuinely needs; contrast `OrdinaryEndToEndHyps.hnonAux_env :
∀ ci ∈ env.consts, Decl.NonAuxKey ci.name`, which fails once any prior structure's `.projInfo`
is installed in `env`). -/
theorem projTable_fresh_of_auxRootSynced {env : Env .anon}
    {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hsync : Decl.AuxRootSynced env)
    (hnonAuxInd : ∀ cv ∈ cvTas, Decl.NonAuxKey cv.name)
    (hnonAuxCtor : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name)
    (hnonAuxRec : ∀ o ∈ out, Decl.NonAuxKey o.1.name)
    {T : Key .anon} (hTnonAux : Decl.NonAuxKey T) (hTfresh : env.find? T = none) :
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    let env_ctors := consBlockCtors p₁.nP ctorsAs env₁
    let env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p₁ 0 out env_ctors
    env_recs.find? (projTableName T) = none := by
  intro env₁ env_ctors env_recs
  have hbase : Decl.isBaseKey T = true := by
    cases T with
    | id _ => rfl
    | role _ => rfl
    | aux b s => exact absurd rfl (hTnonAux b s)
  have hfresh0 : env.find? (projTableName T) = none :=
    hsync.fresh_projTable hbase hTfresh
  have hne : ∀ k, Decl.NonAuxKey k → k ≠ projTableName T := fun k hk h => hk T .projTable h
  have hnotIn : ∀ (added : List (ConstantInfo .anon)) (e : Env .anon),
      (∀ ci ∈ added, Decl.NonAuxKey ci.name) → e.find? (projTableName T) = none →
      (⟨added ++ e.consts⟩ : Env .anon).find? (projTableName T) = none := by
    intro added e hna hf
    unfold Env.find? at hf ⊢
    rw [List.find?_append]
    have h1 : added.find? (·.name == projTableName T) = none := by
      rw [List.find?_eq_none]
      intro ci hci
      simp only [beq_iff_eq]
      exact hne ci.name (hna ci hci)
    rw [h1]; exact hf
  have hfresh1 : env₁.find? (projTableName T) = none := by
    have hadd : ∀ (l : List (ConstantVal .anon)) (b : Nat) (e : Env .anon),
        (∀ cv ∈ l, Decl.NonAuxKey cv.name) → e.find? (projTableName T) = none →
        (consBlockInds p₁ isRec l b e).find? (projTableName T) = none := by
      intro l
      induction l with
      | nil => intro _ _ _ hf; exact hf
      | cons cv rest ih =>
        intro b e hna hf
        apply ih (b + 1) _ (fun x hx => hna x (List.mem_cons_of_mem _ hx))
        exact hnotIn [_] e (fun ci hci => by
          simp only [List.mem_singleton] at hci; subst hci; exact hna cv List.mem_cons_self) hf
    exact hadd cvTas 0 env hnonAuxInd hfresh0
  have hfresh2 : env_ctors.find? (projTableName T) = none := by
    have hsum : ∀ (cs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ x ∈ cs, Decl.NonAuxKey x.1.name) → e.find? (projTableName T) = none →
        (consSumCtors p₁.nP cs e).find? (projTableName T) = none := by
      intro cs
      induction cs with
      | nil => intro _ _ hf; exact hf
      | cons x rest ih =>
        intro e hna hf
        apply ih _ (fun y hy => hna y (List.mem_cons_of_mem _ hy))
        exact hnotIn [_] e (fun ci hci => by
          simp only [List.mem_singleton] at hci; subst hci; exact hna x List.mem_cons_self) hf
    have hblk : ∀ (css : List (List (ConstantVal .anon × Nat))) (e : Env .anon),
        (∀ cs ∈ css, ∀ x ∈ cs, Decl.NonAuxKey x.1.name) → e.find? (projTableName T) = none →
        (consBlockCtors p₁.nP css e).find? (projTableName T) = none := by
      intro css
      induction css with
      | nil => intro _ _ hf; exact hf
      | cons cs rest ih =>
        intro e hna hf
        exact ih _ (fun c hc => hna c (List.mem_cons_of_mem _ hc))
          (hsum cs e (hna cs List.mem_cons_self) hf)
    exact hblk ctorsAs env₁ hnonAuxCtor hfresh1
  have hrecs : ∀ (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (b : Nat) (e : Env .anon),
      (∀ o ∈ xs, Decl.NonAuxKey o.1.name) → e.find? (projTableName T) = none →
      (consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p₁ b xs e).find? (projTableName T) = none := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hf; exact hf
    | cons o rest ih =>
      intro b e hna hf
      apply ih (b + 1) _ (fun y hy => hna y (List.mem_cons_of_mem _ hy))
      exact hnotIn [_] e (fun ci hci => by
        simp only [List.mem_singleton] at hci; subst hci; exact hna o List.mem_cons_self) hf
  exact hrecs out 0 env_ctors hnonAuxRec hfresh2

#guard_kernel_axioms IxVM_A.Ordinary.projTable_fresh_of_auxRootSynced [propext, Classical.choice, Quot.sound]

/-! ## Section 6: Stage 2–4 partial discharges & `OrdinaryStageResidual` assembly -/

/-- Stage 2 per-member bounds, `check_modeled_ctors` observation, and constructor freshness /
name-shape facts discharged directly from `OrdinaryGateTrace` and `Declared.ReadsBlock`. -/
theorem stage2_member_bounds_and_traces
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false)
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    m0.raw.lvls < 4294967296 ∧
    m0.raw.params < 72057594037927936 ∧
    ∀ idx (hidx : idx < (m0 :: dataRest).length),
      let mem := (m0 :: dataRest)[idx]'hidx
      idx < 72057594037927936 ∧
      keyOf t (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
      mem.shape.nIdx < 72057594037927936 ∧
      mem.shape.ctors.length < 72057594037927936 ∧
      (∀ ct ∈ mem.shape.ctors, reservedBasisNames.contains ct.1.name = false) ∧
      (∀ ct ∈ mem.shape.ctors, ct.1.name.isProjFnShape = false) ∧
      ∃ (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F) (csCtors : List (Call F)),
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (m0.raw.params : F), .field (mem.shape.nIdx : F),
            .field (mem.shape.ctors.length : F), .field (m0.raw.lvls : F),
            blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  have horig := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horig unique
  obtain ⟨first', hfirst0, hmemFields, _⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrc, hmuts, hfirst, horder, _, _, _, _, _,
    _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans (hb₀ ▸ hrecA))
  subst source
  obtain ⟨_, cA, msA, cleanA, npA, nlA, hhA, hkA, deA, shA, _, smA, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhA hkA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (shA.symm.trans hmuts)
  subst msA
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
  subst hb₀ByteEq
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  have hchk0 := everyA 0 first hfirst
  have hm0Eq : m0.raw = Ix.Kernel.Reader.indRecordOf first := by
    have hinds0 : inds[0]? = some first := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map] at hfirst
      obtain ⟨i, hi, heq⟩ := Option.map_eq_some_iff.mp hfirst
      cases Ixon.MutConst.indc.inj heq; exact hi
    obtain ⟨_, _, hm0At, _, _⟩ := hdecl.atMember hinds0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm0At
    rw [hm0At]; rfl
  refine ⟨by rw [hm0Eq]; exact hchk0.2.2.2.1, by rw [hm0Eq]; exact hchk0.2.2.2.2.1, ?_⟩
  intro idx hidx
  let mem := (m0 :: dataRest)[idx]'hidx
  obtain ⟨ind, ty, xs, hindJ, hmemEq, _, hxs⟩ := declaredMembers_getElem' hdecl (List.getElem?_eq_getElem hidx)
  have hmsJ : members[idx]? = some (.indc ind) := by
    rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
  have hchk := everyA idx ind hmsJ
  have hidxLt : idx < members.size := (Array.getElem?_eq_some_iff.mp hmsJ).1
  have hparEq : m0.raw.params = ind.params.toNat := by
    have h1 := (hmemFields mem (List.getElem_mem hidx)).2.trans hnP0.symm
    dsimp only [mem] at h1
    rw [hmemEq] at h1; exact h1.symm
  have hlvlEq : m0.raw.lvls = ind.lvls.toNat := by
    have h1 := (hmemFields mem (List.getElem_mem hidx)).1.trans hmlvl0.symm
    dsimp only [mem] at h1
    rw [hmemEq] at h1; exact h1.symm
  have hnIdxEq : (m0 :: dataRest)[idx].shape.nIdx = ind.indices.toNat := by rw [hmemEq]; rfl
  have hctLenEq : (m0 :: dataRest)[idx].shape.ctors.length = ind.ctors.size := by
    rw [hmemEq]; simp [Member.shape, Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxs]
  refine ⟨by omega, ?_, by rw [hnIdxEq]; exact hchk.2.2.2.2.2.1,
    by rw [hctLenEq]; exact hchk.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hmemEq]; simp [Member.shape, Declared.fromRecord, Member.cv, Core.iprjAddr, Core.projAddr, memberAddr, memberProjection]
  · intro ct hct
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    exact hresC mem (List.getElem_mem hidx) fr hfr
  · intro ct hct
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    rw [hmemEq] at hfr
    simp only [Declared.fromRecord, Declared.fieldRows, List.mem_map] at hfr
    obtain ⟨x, _, rfl⟩ := hfr
    have hna : Decl.NonAuxKey (keyOf t (ctorAddr (ixAddr htrace.b₀) (0 + idx) x.cidx)) :=
      nonAuxKey_keyOf t _
    change (keyOf t (ctorAddr (ixAddr htrace.b₀) (0 + idx) x.cidx)).isProjFnShape = false
    cases hk : keyOf t (ctorAddr (ixAddr htrace.b₀) (0 + idx) x.cidx) with
    | id _ | role _ => rfl
    | aux b s => exact absurd hk (hna b s)
  · obtain ⟨_, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hbase, hsubC, hevC⟩ := hchk
    exact ⟨cleanA, htrace.ptrBlk, _, _, _, _, hbase, hsubC, by
      simpa [hparEq, hnIdxEq, hctLenEq, hlvlEq] using hevC⟩

/-- Stage 3 `AuxClassesTrace` and canonical projection-address uniqueness discharged from
`OrdinaryGateTrace`, `RunStore`, and `LoadedReads.iprj_canonical`. -/
theorem stage3_aux_and_projUnique
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hS : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    (∃ (rc block paramsV blockLevelV entries : SV) (hAux hAux' : Heap F),
      AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux') ∧
    (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < UInt64.size →
      Ix.Cert.recordAt E₀ (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = Core.iprjAddr (ixAddr b₀) m) := by
  obtain ⟨tr⟩ := extractStageFamilyTrace htrace.obsFam
  refine ⟨⟨tr.clean, htrace.ptrBlk, tr.params, tr.blockLevel, tr.classes, tr.h₂₁, tr.h₂₂,
    extract_check_auxiliary_classes tr.obsAuxClasses⟩, ?_⟩
  intro a cm m hmLt hrecM htv hinfoM
  obtain ⟨lc, hget, hraw, hde⟩ : ∃ lc, E₀.consts.get? (ixAddr a) = some lc ∧
      Ixon.deConstantExact lc.rawBytes = .ok cm ∧ _root_.Address.blake3Pure lc.rawBytes = ixAddr a := by
    have hro : recordOf E₀ (ixAddr a) = some cm := (hS.recordOf_eq_recordAt _).trans hrecM
    unfold recordOf at hro
    cases hget : E₀.consts.get? (ixAddr a) with
    | none => rw [hget] at hro; cases hro
    | some lc =>
      rw [hget] at hro
      simp only [Option.bind_some] at hro
      cases hde : Ixon.deConstantExact lc.rawBytes with
      | error _ => rw [hde] at hro; cases hro
      | ok c' =>
        rw [hde] at hro
        have hEq := Option.some.inj hro
        subst hEq
        exact ⟨lc, rfl, hde, (hS.loaded.1 _ _ hget).2⟩
  obtain ⟨_, _, first, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hread
  have hcan := (LoadedReads.iprj_canonical first hraw htv hinfoM).2
  have hm64 : m.toUInt64.toNat = m := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hmLt
  simpa [Core.iprjAddr, Core.projAddr, memberAddr, memberProjection, hm64] using hde.symm.trans hcan

private theorem clearLim_ord {t : RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    {rc clean : SV} {h m : Heap F} {cs : List (Call F)}
    (context : Claim.RCLimRep t bAddr lim h rc)
    (strip : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h clean m cs) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs strip <;> first
      | assumption
      | rename_i last; simp_all

private theorem keyOf_ne_role_of_no_address_ord {t : RoleTable} (hchk : t.check = .ok ())
    {a : _root_.Address} (hno : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some a) :
    ∀ ro : Ix.Kernel.Role, keyOf t a ≠ .role ro := by
  intro ro heq
  unfold keyOf at heq
  cases hf : t.bound.find? (·.2 == a) with
  | none => rw [hf] at heq; cases heq
  | some p =>
    rcases p with ⟨r', a'⟩
    have hfL : t.bound.toList.find? (·.2 == a) = some (r', a') := by rwa [Array.find?_toList]
    have hmem : (r', a') ∈ t.bound.toList := List.mem_of_find?_eq_some hfL
    have ha' : a' = a := beq_iff_eq.mp (by simpa using List.find?_some hfL)
    subst ha'
    exact hno r' (Claim.addressOf_eq_some_of_mem_bound hchk hmem)

private theorem assert_no_role_spec_ord {t : RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    {rc : SV} :
    ∀ (as : List ByteAddr) {xs r : SV} {h h' : Heap F} {cs : List (Call F)},
      Claim.RCLimRep t bAddr lim h rc →
      RepList addrListEnum AddressRef h as xs →
      ObsFn W "KernelModeled::assert_no_role" [rc, xs] h r h' cs →
      ∀ a ∈ as, ∀ ro : Ix.Kernel.Role, keyOf t (ixAddr a) ≠ .role ro
  | [], _, _, _, _, _, _, _, _ => fun _ hm => nomatch hm
  | a :: rest, xs, r, h, h', cs, hrc, has, ev => by
    match Obs.«KernelModeled::assert_no_role».obs ev with
    | .Nil (ld_bolbylmd := ld) .. => cases Lib.rep_nil_of_load has ld
    | .Cons (ld_bolbylmd := ld) (ev_bpdlygwe := evIdx) (heq_qeodfzug := heq0)
        (ev_ilgjjknx := evRest) .. =>
      obtain ⟨a', rest', heq, ha, hrest⟩ := Lib.rep_cons_of_load has ld
      injection heq with h1 h2
      subst h1 h2
      obtain ⟨rfl, hres⟩ := Claim.role_index_of_lim_spec hrc ⟨a, ha, rfl⟩ evIdx
      have hno : ∀ ro, t.addressOf? ro ≠ some (ixAddr a) := by
        rcases hres with ⟨_, hn⟩ | ⟨ro, hro, _⟩
        · exact hn
        · exact absurd (Aiur.Value.field.inj (hro.symm.trans heq0)) (Core.RolesAux.roleNum_add_one_ne_zero ro)
      have hchk : t.check = .ok () := by
        obtain ⟨_, ⟨hwf, -⟩, -⟩ := hrc.cases
        exact Core.RoleClosure.check_ok_of_wf hwf
      have hhead := keyOf_ne_role_of_no_address_ord hchk hno
      have htail := assert_no_role_spec_ord rest hrc hrest evRest
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hhead
      · exact htail x hx'

private theorem reservedRecName_of_ne_role {k : Key .anon}
    (h : ∀ ro : Ix.Kernel.Role, k ≠ .role ro) :
    reservedRecName k = false := by
  cases k with
  | role ro => exact absurd rfl (h ro)
  | id a =>
    unfold reservedRecName
    simp [reservedBasisNames, litGuardNames, natOpNames, natDivModNames,
      eqName, eqReflName, eqRecName, natName, natZeroName, natSuccName, natRecName,
      punitName, punitUnitName, punitRecName, emptyName, emptyRecName,
      falseName, falseRecName, quotName, quotMkName, quotLiftName, quotIndName, quotSoundName,
      stringName, stringOfListName, listName, listNilName, listConsName, charName, charOfNatName,
      natAddName, natSubName, natMulName, natPowName, natGcdName, natBeqName, natBleName,
      natDivName, natModName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
      roleKey]
  | aux b s =>
    unfold reservedRecName
    simp [reservedBasisNames, litGuardNames, natOpNames, natDivModNames,
      eqName, eqReflName, eqRecName, natName, natZeroName, natSuccName, natRecName,
      punitName, punitUnitName, punitRecName, emptyName, emptyRecName,
      falseName, falseRecName, quotName, quotMkName, quotLiftName, quotIndName, quotSoundName,
      stringName, stringOfListName, listName, listNilName, listConsName, charName, charOfNatName,
      natAddName, natSubName, natMulName, natPowName, natGcdName, natBeqName, natBleName,
      natDivName, natModName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
      roleKey]

/-- Stage 4 `Core.RCRep`, per-slot `ScopedRecSlotFacts`, and eliminator name-shape /
non-auxiliary / unreserved / `Nodup` facts discharged from `OrdinaryGateTrace`, `OrdinaryFamRecRecord`,
`RunStore`, `Bounded`, `t.wf`, and `Declared.ReadsBlock`. -/
theorem stage4_recs_meta_and_slots
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (htwf : t.wf = true)
    (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es) :
    (∀ e ∈ es, Decl.NonAuxKey e.key ∧ e.key.isProjFnShape = false) ∧
    (∀ e ∈ es, reservedRecName e.key = false) ∧
    (es.map (·.key)).Nodup ∧
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F) (xsRec : List ByteAddr),
      Core.RCRep t lim hStart rc ∧
      xsRec.length = es.length ∧
      ∀ (j : Nat) (slotAddr : ByteAddr),
        xsRec[j]? = some slotAddr →
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd := by
  obtain ⟨_, _, _, _, c', rs', _, _, _, _, _,
    _, _, _, _, hrecB, hmutsB, _, honlyR, _, _, _, _, _, _, _, hslots, _, _, _, _⟩ := hread
  have hc'Eq : c' = crb := Option.some.inj (hrecB.symm.trans (hbRec ▸ hFamRec.record))
  subst c'
  have hrs'Eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  have hesLen : es.length = rs.size := by
    have h1 := atSlots_length' honlyR hslots
    simpa [Array.length_toList] using h1
  have hnonAux : ∀ e ∈ es, Decl.NonAuxKey e.key ∧ e.key.isProjFnShape = false := by
    intro e he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    have hjLt : j < rs.size := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨r, hr⟩ := hFamRec.recs rs[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hjLt))
    have hrsJ : rs.toList[j]? = some (.recr r) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjLt, hr]
    obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrsJ
    have heEq : e = e' := Option.some.inj (hj.symm.trans he')
    subst heEq
    have hna : Decl.NonAuxKey e.key := by
      rw [hrecIn.1]; exact nonAuxKey_keyOf t _
    refine ⟨hna, ?_⟩
    cases hk : e.key with
    | id _ | role _ => rfl
    | aux b s => exact absurd hk (hna b s)
  have hnodup : (es.map (·.key)).Nodup := by
    have hsib := siblings hbound htrace.subFam htrace.recRef
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
    obtain ⟨_, cR, msR, _, _, _, _, _, _, _, _, _, _, _,
      hashR, keyR, deR, mutsR, _, smallR, _⟩ := hsib
    have hrecR_tr : recordOf E₀ (ixAddr htrace.bRec) = some crb := by rw [htrace.recEq]; exact hFamRec.record
    have hcREq : cR = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecR_tr) hashR keyR deR
    subst cR
    have hmsREq : msR = rs := Ixon.ConstantInfo.muts.inj (mutsR.symm.trans hFamRec.muts)
    subst msR
    have hkeyAt : ∀ (j : Nat) (e : Eliminator), es[j]? = some e →
        ∃ r, rs[j]? = some (.recr r) ∧ e.key = keyOf t (memberAddr rb j (.recr r)) := by
      intro j e hj
      have hjLt : j < rs.size := by
        have := (List.getElem?_eq_some_iff.mp hj).1; omega
      obtain ⟨r, hr⟩ := hFamRec.recs rs[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hjLt))
      have hrsJ : rs.toList[j]? = some (.recr r) := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjLt, hr]
      obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrsJ
      have heEq : e = e' := Option.some.inj (hj.symm.trans he')
      subst heEq
      exact ⟨r, by rwa [← Array.getElem?_toList], hbRec ▸ hrecIn.1⟩
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.getElem_map] at hij
    have hiEs : i < es.length := by simpa using hi
    have hjEs : j < es.length := by simpa using hj
    obtain ⟨ri, hri, hki⟩ := hkeyAt i (es[i]'hiEs) (List.getElem?_eq_getElem hiEs)
    obtain ⟨rj, hrj, hkj⟩ := hkeyAt j (es[j]'hjEs) (List.getElem?_eq_getElem hjEs)
    rw [hki, hkj] at hij
    have haddrEq : memberAddr rb i (.recr ri) = memberAddr rb j (.recr rj) :=
      Core.keyOf_inj htwf hij
    have hrecI := hFamRec.members i (.recr ri) hri
    have hrecJ := hFamRec.members j (.recr rj) hrj
    rw [haddrEq] at hrecI
    have hprojEq := Option.some.inj (hrecI.symm.trans hrecJ)
    have hinfEq := congrArg Ixon.Constant.info hprojEq
    simp only [memberProjection] at hinfEq
    have hrpEq := Ixon.ConstantInfo.rPrj.inj hinfEq
    have hidxEq := congrArg Ixon.RecursorProj.idx hrpEq
    have hi64 : i.toUInt64.toNat = i := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have : i = j := by
      have h1 := congrArg UInt64.toNat hidxEq
      rwa [hi64, hj64] at h1
    exact Fin.ext this
  obtain ⟨tr⟩ := extractStageFamilyTrace htrace.obsFam
  have hrcClean : Core.RCRep t lim tr.h₁ tr.clean :=
    role_ctx_without_axioms_rcRep (Core.RCRep.mono htrace.locExt htrace.rcRep) tr.obsClean
  have ext1_24 : Heap.Extends tr.h₁ tr.h₂₄ :=
    tr.ext₂.trans <| tr.ext₃.trans <| tr.ext₄.trans <| tr.ext₅.trans <| tr.ext₆.trans <|
      tr.ext₇.trans <| tr.ext₈.trans <| tr.ext₉.trans <| tr.ext₁₀.trans <| tr.ext₁₁.trans <|
      tr.ext₁₂.trans <| tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans <| tr.ext₁₆.trans <|
      tr.ext₁₇.trans <| tr.ext₁₈.trans <| tr.ext₁₈'.trans <| tr.ext₁₉.trans <| tr.ext₂₀.trans <|
      tr.ext₂₁.trans <| tr.ext₂₂.trans <| tr.ext₂₃.trans tr.ext₂₄
  have hrowsR := checkedRows hbound (fun cl h => htrace.subFam cl (tr.subFamilyRecs cl h))
    (Bytes.repAddressRef_heapMono₂ addrTy (tr.extToOriginals.trans tr.ext₁₀) htrace.recRef) tr.obsFamilyRecs
  rcases hrowsR with hsing | ⟨_, cR2, msR2, xsRec, hhR2, hkR2, deR2, shR2, _, _, _, hrepR2, hlenR2, haddrsR2⟩
  · exfalso
    have hlen1 : tr.n = .field (1 : F) := by
      have hlenSpec := Lib.Lists.length_spec
        (by rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact tr.obsLenRecs)
        (by rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
            exact repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
              (tr.ext₁₂.trans (tr.ext₁₃.trans (tr.ext₁₄.trans tr.ext₁₅))) hsing)
      simpa using hlenSpec.1
    have hlt1 := tr.obsLt1
    rw [hlen1] at hlt1
    exact absurd ((Lib.less_than_fields_field hlt1).2.2.1.mp rfl) (Nat.lt_irrefl _)
  · have hrecR_tr : recordOf E₀ (ixAddr htrace.bRec) = some crb := by rw [htrace.recEq]; exact hFamRec.record
    have hcR2Eq : cR2 = crb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecR_tr) hhR2 hkR2 deR2
    subst cR2
    have hmsR2Eq : msR2 = rs := Ixon.ConstantInfo.muts.inj (shR2.symm.trans hFamRec.muts)
    subst msR2
    have hcleanEq : tr.clean = htrace.rcBlk :=
      clearLim_ord (htrace.rcLimRep.mono htrace.locExt) tr.obsClean
    have extMid_16 : Heap.Extends htrace.hMid tr.h₁₆ :=
      tr.extToOriginals.trans <| tr.ext₁₀.trans <| tr.ext₁₁.trans <| tr.ext₁₂.trans <|
        tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans tr.ext₁₆
    have hrcLim16 : Claim.RCLimRep t htrace.bAddr lim tr.h₁₆ tr.clean := by
      rw [hcleanEq]; exact htrace.rcLimRep.mono (htrace.locExt.trans extMid_16)
    have hrep16 : RepList addrListEnum AddressRef tr.h₁₆ xsRec tr.recs :=
      repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (tr.ext₁₂.trans <| tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans tr.ext₁₆) hrepR2
    have hnoRoleXs : ∀ a ∈ xsRec, ∀ ro : Ix.Kernel.Role, keyOf t (ixAddr a) ≠ .role ro :=
      assert_no_role_spec_ord xsRec hrcLim16 hrep16 tr.obsNoRole
    have hunres : ∀ e ∈ es, reservedRecName e.key = false := by
      intro e he
      obtain ⟨j, hj⟩ := List.getElem?_of_mem he
      have hjLt : j < rs.size := by
        have := (List.getElem?_eq_some_iff.mp hj).1; omega
      obtain ⟨r, hr⟩ := hFamRec.recs rs[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hjLt))
      have hrsJ : rs.toList[j]? = some (.recr r) := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjLt, hr]
      obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrsJ
      have heEq : e = e' := Option.some.inj (hj.symm.trans he')
      subst heEq
      have hjXs : j < xsRec.length := by
        have hlenEq : xsRec.length = rs.size := by
          have h1 := congrArg List.length haddrsR2
          simpa [List.length_map, List.length_mapIdx] using h1
        omega
      have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
        have h1 := congrArg (fun l => l[j]?) haddrsR2
        rw [List.getElem?_map, List.getElem?_eq_getElem hjXs,
          List.getElem?_mapIdx, hrsJ] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [h1, htrace.recEq]
        rfl
      refine reservedRecName_of_ne_role ?_
      rw [hrecIn.1, hbRec, ← haddrJ]
      exact hnoRoleXs (xsRec[j]'hjXs) (List.getElem_mem hjXs)
    have hrep24 : RepList addrListEnum AddressRef tr.h₂₄ xsRec tr.recs :=
      repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (tr.ext₁₂.trans <| tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans <|
          tr.ext₁₆.trans <| tr.ext₁₇.trans <| tr.ext₁₈.trans <| tr.ext₁₈'.trans <| tr.ext₁₉.trans <|
          tr.ext₂₀.trans <| tr.ext₂₁.trans <| tr.ext₂₂.trans <| tr.ext₂₃.trans tr.ext₂₄) hrepR2
    refine ⟨hnonAux, hunres, hnodup,
      tr.clean, htrace.ptrBlk, htrace.locator, tr.originals, tr.flat, tr.own,
      tr.recs, tr.n, tr.np, tr.bnl, tr.off, tr.h₂₄, htrace.hFamEnd, xsRec,
      Core.RCRep.mono ext1_24 hrcClean, by omega, ?_⟩
    intro j slotAddr hslot
    have hsc := extract_scoped_generated_recs xsRec 0 (Heap.Extends.refl _) hrep24
      (fun cl h => htrace.subFam cl (tr.subGenRecs cl h)) tr.obsGenRecs j slotAddr hslot
    simpa only [Nat.zero_add] using hsc

#guard_kernel_axioms IxVM_A.Ordinary.stage2_member_bounds_and_traces [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_aux_and_projUnique [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage4_recs_meta_and_slots [propext, Classical.choice, Quot.sound]

/-! ## Section 7: Stage 1–4 hook discharges (`hnewLoads₁`, `hstage2`, `hnewLoads₂`, `hstage3`, `hstage4`) -/

private theorem heap_extends_append_sh {h h' : Heap F} {xs : List SV}
    (hEq : h' = h ++ xs) : Heap.Extends h h' :=
  hEq ▸ Decl.heap_extends_append h xs

private theorem check_originals_at {rc block np nl : SV} :
    ∀ (xs : List ByteAddr) (k : Nat) {todo r : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo →
      ObsFn W "KernelModeled::check_originals" [rc, block, todo, np, nl, .field (k : F)] h r h' cs →
      ∀ j (hj : j < xs.length),
        ∃ (addr ptr ty ni nc owner rCtors : SV) (h_j h_j1 h_ctors h_ctors' : Heap F)
          (csCi csCtors : List (Call F)),
          Heap.Extends h h_j ∧
          Heap.Extends h_j h_ctors ∧
          AddressRef h_j (xs[j]'hj) addr ∧
          ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
          loadValue h_j1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
            [nl, ty, np, ni, nc, .field 0, owner, .field ((k + j : Nat) : F)]) ∧
          ObsFn W "KernelCheck::check_modeled_ctors"
            [rc, np, ni, nc, nl, block, .field ((k + j : Nat) : F), .field 0, .field 0]
            h_ctors rCtors h_ctors' csCtors ∧
          (∀ cl ∈ csCi, cl ∈ cs) ∧
          (∀ cl ∈ csCtors, cl ∈ cs)
  | [], _, _, _, _, _, _, _, _, j, hj => nomatch hj
  | a :: rest, k, todo, r, h, h', cs, hrep, ev, j, hj => by
    match Obs.«KernelModeled::check_originals».obs ev with
    | .Nil (ld_bolbylmd := ldNil) .. => exact absurd (Lib.rep_nil_of_load hrep ldNil) (by simp)
    | .Cons (ld_bolbylmd := ldCons) (ev_fnvkiccg := obsCi) (ld_gyhswifc := ldInd)
        (heq_pdkjesxg := huns) (ev_rvcqomfz := obsEq) (heq_cqbgafzc := hidx)
        (heq_rgvolmzh := hlvls) (heq_tlokrjpg := hparams)
        (ev_fbxzdwvt := obsTele) (ev_kzyivdxy := obsVal) (ev_jcxcojvb := obsSafe)
        (hm_qxedgbhr := allocNil) (ev_asbdmulf := obsSort)
        (hm_iqzrxzhm := allocBlkCons) (hm_swlyrxuf := allocBlkNil)
        (ev_qmjzqkug := obsMent) (ev_ysquujws := obsCtors)
        (sg_vbxpmimf := segProj) (op_htzqleeg := hnext) (ev_faltyxdt := obsRest)
        (hc_gtnunfxa := hcs) .. =>
      subst huns hidx hlvls hparams
      obtain ⟨a', rest', heq, haRef, hrestRep⟩ := Lib.rep_cons_of_load hrep ldCons
      injection heq with h1 h2
      subst h1 h2
      have extToCtors : Heap.Extends h _ :=
        obsCi.heap_extends.trans <| obsEq.heap_extends.trans <| obsTele.heap_extends.trans <|
        obsVal.heap_extends.trans <| obsSafe.heap_extends.trans <|
        (heap_extends_append_sh allocNil).trans <| obsSort.heap_extends.trans <|
        (heap_extends_append_sh allocBlkNil).trans <| (heap_extends_append_sh allocBlkCons).trans
        obsMent.heap_extends
      cases j with
      | zero =>
        exact ⟨_, _, _, _, _, _, _, h, _, _, _, _, _,
          Heap.Extends.refl h, extToCtors, haRef, obsCi,
          by simpa only [Nat.add_zero] using ldInd,
          by simpa only [Nat.add_zero] using obsCtors,
          fun cl hcl => by rw [hcs]; simp [hcl],
          fun cl hcl => by rw [hcs]; simp [hcl]⟩
      | succ j' =>
        rw [Decl.evalBinOp_add_nat k 1 hnext] at obsRest
        have extProj :=
          match segProj with
          | .n0 (ev_ygsjtnpe := obsElig) (he_qllqglyh := hh) .. =>
            hh ▸ obsElig.heap_extends
          | .other (ev_ygsjtnpe := obsElig) (ev_pqtrfmfj := obsCprj)
              (hm_tddqkgta := allocNilP) (ev_mvvqyiar := obsPeel)
              (hm_egumkyxv := allocHead) (ev_liybnola := obsLvls)
              (ev_iltcicfd := obsApp) (ev_araovobk := obsLift) (hm_mpxjauon := allocCtx)
              (ev_usrarglk := obsProj) .. =>
            obsElig.heap_extends.trans <| obsCprj.heap_extends.trans <|
              (heap_extends_append_sh allocNilP).trans <| obsPeel.heap_extends.trans <|
              obsLvls.heap_extends.trans <| (heap_extends_append_sh allocHead).trans <|
              obsApp.heap_extends.trans <| obsLift.heap_extends.trans <|
              (heap_extends_append_sh allocCtx).trans obsProj.heap_extends
        have extStep : Heap.Extends h _ := extToCtors.trans (obsCtors.heap_extends.trans extProj)
        have hrest9 : RepList addrListEnum AddressRef _ rest _ :=
          repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extStep hrestRep
        obtain ⟨addr', ptr', ty', ni', nc', owner', rCtors', hj0, hj1, hct, hct', csCi', csCtors',
          e1, e2, ha', oci', hld', oct', sCi', sCt'⟩ :=
          check_originals_at rest (k + 1) hrest9 obsRest j' (Nat.lt_of_succ_lt_succ hj)
        have hidxEq : k + 1 + j' = k + (j' + 1) := by omega
        exact ⟨addr', ptr', ty', ni', nc', owner', rCtors', hj0, hj1, hct, hct', csCi', csCtors',
          extStep.trans e1, e2, ha', oci',
          by simpa only [hidxEq] using hld',
          by simpa only [hidxEq] using oct',
          fun cl hcl => by rw [hcs]; simp [sCi' cl hcl],
          fun cl hcl => by rw [hcs]; simp [sCt' cl hcl]⟩

private theorem peers_agree_go_at {rc members nl0 lvl0 : SV} :
    ∀ (xs : List ByteAddr) {todo r : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo →
      ObsFn W "KernelModeled::peers_agree_go" [rc, members, todo, nl0, lvl0] h r h' cs →
      ∀ j (hj : j < xs.length),
        ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
          (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
          Heap.Extends h h_j ∧
          Heap.Extends h_j h_j1 ∧
          Heap.Extends h_j1 h_guards ∧
          AddressRef h_j (xs[j]'hj) addr ∧
          ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
          loadValue h_j1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
            [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
          ObsFn W "KernelModeled::check_modeled_ctor_guards"
            [rc, mblk, iidx, nctors, .field 0, members, nl0, np, ty, lvl0, isUnsafe]
            h_guards rGuards h_guards' csGuards ∧
          (∀ cl ∈ csCi, cl ∈ cs) ∧
          (∀ cl ∈ csGuards, cl ∈ cs)
  | [], _, _, _, _, _, _, _, j, hj => nomatch hj
  | a :: rest, todo, r, h, h', cs, hrep, ev, j, hj => by
    match Obs.«KernelModeled::peers_agree_go».obs ev with
    | .Nil (ld_bolbylmd := ldNil) .. => exact absurd (Lib.rep_nil_of_load hrep ldNil) (by simp)
    | .Cons (ld_bolbylmd := ldCons) (ev_rytawere := obsCi) (ld_pcpcqjsk := ldInd)
        (heq_zjaynyah := hnl) (sg_vbasjlfs := segParam)
        (hm_ukgrkazl := allocNil) (ev_uibjrdri := obsLvl) (ev_mltlktaf := obsEq)
        (ev_jkruzzis := obsGuards) (ev_grkdadky := obsRest)
        (hc_gtnunfxa := hcs) .. =>
      subst hnl
      obtain ⟨a', rest', heq, haRef, hrestRep⟩ := Lib.rep_cons_of_load hrep ldCons
      injection heq with h1 h2
      subst h1 h2
      have ext1_4 :=
        match segParam with
        | .n0 (he_abakbkzs := hh) .. =>
          hh ▸ (heap_extends_append_sh allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_n0 (he_qparyclv := hh) .. =>
          hh ▸ (heap_extends_append_sh allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)
        | .other_other (ev_ctkfgwgg := obsIprj) (ev_doyvwzir := obsAgr) .. =>
          obsIprj.heap_extends.trans (obsAgr.heap_extends.trans
            ((heap_extends_append_sh allocNil).trans (obsLvl.heap_extends.trans obsEq.heap_extends)))
      cases j with
      | zero =>
        exact ⟨_, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _,
          Heap.Extends.refl h, obsCi.heap_extends, ext1_4, haRef, obsCi, ldInd, obsGuards,
          fun cl hcl => by rw [hcs]; simp [hcl],
          fun cl hcl => by rw [hcs]; simp [hcl]⟩
      | succ j' =>
        have extStep : Heap.Extends h _ := obsCi.heap_extends.trans (ext1_4.trans obsGuards.heap_extends)
        have hrest5 : RepList addrListEnum AddressRef _ rest _ :=
          repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extStep hrestRep
        obtain ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG', e1, e2, e3, ha', oci', hld', og', sCi', sG'⟩ :=
          peers_agree_go_at rest hrest5 obsRest j' (Nat.lt_of_succ_lt_succ hj)
        exact ⟨addr', ptr', ty', np', ni', nc', isu', mblk', iidx', rG',
          hj0, hj1, hg, hg', csCi', csG',
          extStep.trans e1, e2, e3, ha', oci', hld', og',
          fun cl hcl => by rw [hcs]; simp [sCi' cl hcl],
          fun cl hcl => by rw [hcs]; simp [sG' cl hcl]⟩

private theorem peers_agree_at {rc typeAddrs nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    {xs : List ByteAddr}
    (hrep : RepList addrListEnum AddressRef h xs typeAddrs)
    (ev : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h r h' cs)
    (j : Nat) (hj : j < xs.length) :
    ∃ (addr ptr ty np ni nctors isUnsafe mblk iidx rGuards : SV)
      (h_j h_j1 h_guards h_guards' : Heap F) (csCi csGuards : List (Call F)),
      Heap.Extends h h_j ∧
      Heap.Extends h_j h_j1 ∧
      Heap.Extends h_j1 h_guards ∧
      AddressRef h_j (xs[j]'hj) addr ∧
      ObsFn W "Ingress::get_ci" [addr] h_j ptr h_j1 csCi ∧
      loadValue h_j1 ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
      ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, mblk, iidx, nctors, .field 0, typeAddrs, nl0, np, ty, lvl0, isUnsafe]
        h_guards rGuards h_guards' csGuards ∧
      (∀ cl ∈ csCi, cl ∈ cs) ∧
      (∀ cl ∈ csGuards, cl ∈ cs) := by
  match Obs.«KernelModeled::peers_agree».obs ev with
  | .run (ev_cwpfahgn := obsGo) (hc_sgljalbe := hcs) .. =>
    obtain ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og, sCi, sG⟩ := peers_agree_go_at xs hrep obsGo j hj
    exact ⟨addr, ptr, ty, np, ni, nc, isu, mblk, iidx, rG, hj0, hj1, hg, hg', csCi, csG,
      e1, e2, e3, ha, oci, hld, og,
      fun cl hcl => by rw [hcs]; simp [sCi cl hcl],
      fun cl hcl => by rw [hcs]; simp [sG cl hcl]⟩

private theorem endsAt_unique {n : Nat} {e : Expr .anon} {u₁ u₂ : Level}
    (h₁ : EndsAt n e u₁) (h₂ : EndsAt n e u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | sort => cases h₂; rfl
  | pi _ ih => cases h₂ with | pi h₂' => exact ih h₂'

private theorem stripPis_sort_unique :
    ∀ {n : Nat} {e : Expr .anon} {bs₁ bs₂ : List (Expr .anon × BinderMeta)} {u₁ u₂ : Level},
      e.stripPis n = some (bs₁, .sort u₁) → e.stripPis n = some (bs₂, .sort u₂) → u₁ = u₂ := by
  intro n e bs₁ bs₂ u₁ u₂ h₁ h₂
  have he := Option.some.inj (h₁.symm.trans h₂)
  exact Expr.sort.inj (Prod.mk.inj he).2

private theorem annotates_endsAt_stripPis :
    ∀ {n : Nat} {e₁ e₂ : Expr .anon} {bs₁ : List (Expr .anon × BinderMeta)} {u₁ u₂ : Level},
      EndsAt n e₂ u₂ → Annotates e₁ e₂ → e₁.stripPis n = some (bs₁, .sort u₁) → u₁ = u₂
  | 0, _, _, _, _, _, .sort, hann, hst => by
    cases hann with
    | sort =>
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
      exact Expr.sort.inj hst.2.symm
  | n + 1, _, _, _, _, _, .pi hend, hann, hst => by
    cases hann with
    | forallE _ hb =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁', r₁⟩, hst', he⟩ := hst
      obtain ⟨_, rfl⟩ := Prod.mk.inj he
      exact annotates_endsAt_stripPis hend hb hst'

private theorem checkConstantVal_judged_inv {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (hJ : OpsJudged ops rulesJ)
    (h : checkConstantVal ops env cv = .ok cvA) :
    cvA.name = cv.name ∧
    cvA.levelParams = cv.levelParams ∧
    LevelParam.nodup cvA.levelParams = true ∧
    cvA.type.constsResolve env = true ∧
    Annotates cvA.type cv.type := by
  unfold checkConstantVal at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; swap; · cases h
  rename_i hnd
  split at h; swap; · cases h
  rename_i hlbb
  split at h; · cases h
  rename_i hfv
  cases hann : ops.annotate env 0 cv.type with
  | error _ => rw [hann] at h; cases h
  | ok tyA =>
    rw [hann] at h; dsimp only at h
    split at h; swap; · cases h
    split at h; swap; · cases h
    rename_i hres
    cases hinf : ops.inferType env 0 tyA with
    | error _ => rw [hinf] at h; cases h
    | ok st =>
      rw [hinf] at h; dsimp only at h
      cases hsrt : ops.ensureSort env 0 st with
      | error _ => rw [hsrt] at h; cases h
      | ok u =>
        rw [hsrt] at h
        have hcvEq : { cv with type := tyA } = cvA := Except.ok.inj h
        subst hcvEq
        have hfvF : cv.type.hasFvar = false := by
          cases hf : cv.type.hasFvar
          · rfl
          · exact absurd hf hfv
        exact ⟨rfl, rfl, hnd, hres, annotates_of_annot (hJ.annot env 0 cv.type tyA hann) hlbb hfvF⟩

private theorem annotates_endsAt_stripPis_exists {e' e : Expr .anon} {n : Nat} {u : Level}
    (hend : EndsAt n e u) (hann : Annotates e' e) :
    ∃ bs, e'.stripPis n = some (bs, .sort u) := by
  induction hend generalizing e' with
  | sort =>
    cases hann
    exact ⟨[], rfl⟩
  | pi _ ih =>
    cases hann with
    | @forallE ty' _ b' _ m' _ _ hb =>
      obtain ⟨bs, hbs⟩ := ih hb
      exact ⟨(ty', m') :: bs, by simp [Expr.stripPis, hbs]⟩

private theorem applyBinderTrace_endsAt_sort (md : Core.KLevel → Ix.Kernel.BinderMeta) :
    ∀ {k : Nat} {e e' : Expr .anon} {levels rest : List Core.KLevel}
      {bs : List (Expr .anon × BinderMeta)} {u s : Level},
      Ingress.applyBinderTrace md e levels = some (e', rest) →
      EndsAt k e u →
      e'.stripPis k = some (bs, .sort s) →
      s = u
  | 0, _, _, _, _, _, _, _, hap, hend, hst => by
    cases hend
    simp only [Ingress.applyBinderTrace, Option.some.injEq, Prod.mk.injEq] at hap
    rcases hap with ⟨rfl, _⟩
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq, Expr.sort.injEq] at hst
    exact hst.2.symm
  | k + 1, .forallE dom body _, _, levels, _, _, _, s, hap, hend, hst => by
    cases hend with
    | pi hbody =>
      cases levels with
      | nil => simp [Ingress.applyBinderTrace] at hap
      | cons lv rem =>
        cases h1 : Ingress.applyBinderTrace md dom rem with
        | none => simp [Ingress.applyBinderTrace, h1] at hap
        | some r1 =>
          cases h2 : Ingress.applyBinderTrace md body r1.2 with
          | none => simp [Ingress.applyBinderTrace, h1, h2] at hap
          | some r2 =>
            simp only [Ingress.applyBinderTrace, h1, h2, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hap
            rcases hap with ⟨rfl, _⟩
            simp only [Expr.stripPis] at hst
            cases hs : r2.1.stripPis k with
            | none => simp [hs] at hst
            | some p =>
              obtain ⟨bs', body'⟩ := p
              simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
              have hbodyEq : body' = .sort s := hst.2
              exact applyBinderTrace_endsAt_sort md h2 hbody (hbodyEq ▸ hs)
  | _ + 1, .bvar _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .fvar _ _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .sort _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .const _ _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .app _ _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .lam _ _ _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .lit _, _, _, _, _, _, _, _, hend, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, _, hend, _ => by cases hend

private theorem canonBinderAnn_endsAt_sort {src : Ixon.Constant} {nl : Nat} {root : F}
    {e : Ixon.Expr} {E_rd E' : Expr .anon} {k : Nat} {bs : List (Expr .anon × BinderMeta)}
    {u s : Level}
    (h : canonBinderAnn src nl root e E_rd = some E')
    (hend : EndsAt k E_rd u)
    (hst : E'.stripPis k = some (bs, .sort s)) : s = u := by
  classical
  unfold canonBinderAnn at h
  split at h
  · next hex =>
    cases hp : Ingress.binderRootPlan (Classical.choose hex) src.sharing.toList root e with
    | none => simp [hp] at h
    | some plan =>
      simp only [hp, Option.bind_some] at h
      cases ha : Ingress.applyBinderTrace
          (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level)) E_rd plan with
      | none => simp [ha] at h
      | some p =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        subst h
        exact applyBinderTrace_endsAt_sort _ ha hend hst
  · cases h

private theorem blockTeleRunJ_endsAt_sort_of_formerAligned
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {env : Env .anon} {nP : Nat} {cvTas : List (ConstantVal .anon)} {cvTa0 : ConstantVal .anon}
    {s0 u0 : Level}
    (hS : LoadedReads.RunStore calls E₀)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hcv0 : cvTas[0]? = some cvTa0)
    (htele : BlockTeleRunJ rulesJ env nP m0.shape cvTa0 s0)
    (hend : EndsAt (nP + m0.shape.nIdx) m0.type u0) : s0 = u0 := by
  obtain ⟨src, members, first, _, _, _, _, _, _, _, _, hsrcR, hmutsR, hfirstR, _⟩ := hread
  have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some src :=
    (hS.recordOf_eq_recordAt _).symm.trans hsrcR
  have hcvPos : 0 < cvTas.length := (List.getElem?_eq_some_iff.mp hcv0).1
  have hcvEq : cvTas[0]'hcvPos = cvTa0 :=
    Option.some.inj ((List.getElem?_eq_getElem hcvPos).symm.trans hcv0)
  have hcan := hformerAligned src members hrecAt hmutsR 0 (Nat.zero_lt_succ _) hcvPos first hfirstR
  rw [hcvEq] at hcan
  obtain ⟨_, bs, _, _, _, hst⟩ := htele
  exact canonBinderAnn_endsAt_sort hcan hend hst

private theorem ctor_names_flatMap_eq (ms : List Member) :
    (((ms.flatMap (·.ctors)).map FieldRow.split |>.map
        fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name)) =
      (ms.map fun m => m.shape.ctors.map (·.1.name)).flatten := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons, ih]
    congr 1
    simp [Member.shape, FieldRow.split, List.map_map, Function.comp_def, ConstantInfo.name,
      ConstantInfo.toConstantVal]

private theorem constantValCheckJ_basic_inv {J : Judgements .anon}
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (h : ConstantValCheckJ J env cv cvA) :
    cvA.name = cv.name ∧
    cvA.levelParams = cv.levelParams ∧
    LevelParam.nodup cvA.levelParams = true ∧
    cvA.type.constsResolve env = true := by
  obtain ⟨-, -, -, hnd, -, -, _, -, -, -, -, hres, -, -, rfl⟩ := h.inv
  exact ⟨rfl, rfl, hnd, hres⟩

private theorem fresh_of_consBlockInds_not_mem {p₁ : BlockShape .anon} {isRec : Bool}
    {env : Env .anon} {k : Key .anon} :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat),
      env.find? k = none → (∀ cv ∈ cvTas, cv.name ≠ k) →
      (consBlockInds p₁ isRec cvTas i env).find? k = none
  | [], _, hf, _ => hf
  | cv :: rest, i, hf, hne => by
    apply fresh_of_consBlockInds_not_mem rest (i + 1) _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    rw [Env.find?_cons]
    have hne0 : cv.name ≠ k := hne cv List.mem_cons_self
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne0] using hf

private theorem fresh_of_consSumCtors_not_mem {nP : Nat} {env : Env .anon} {k : Key .anon} :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      env.find? k = none → (∀ x ∈ cs, x.1.name ≠ k) →
      (consSumCtors nP cs env).find? k = none
  | [], hf, _ => hf
  | x :: rest, hf, hne => by
    apply fresh_of_consSumCtors_not_mem rest _ (fun y hy => hne y (List.mem_cons_of_mem _ hy))
    rw [Env.find?_cons]
    have hne0 : x.1.name ≠ k := hne x List.mem_cons_self
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne0] using hf

private theorem fresh_of_consBlockCtors_not_mem {nP : Nat} {env : Env .anon} {k : Key .anon} :
    ∀ (css : List (List (ConstantVal .anon × Nat))),
      env.find? k = none → (∀ cs ∈ css, ∀ x ∈ cs, x.1.name ≠ k) →
      (consBlockCtors nP css env).find? k = none
  | [], hf, _ => hf
  | cs :: rest, hf, hne =>
    fresh_of_consBlockCtors_not_mem rest
      (fresh_of_consSumCtors_not_mem cs hf (hne cs List.mem_cons_self))
      (fun cs' hcs' => hne cs' (List.mem_cons_of_mem _ hcs'))

private theorem envExt_consBlockCtors {nP : Nat} {env : Env .anon} :
    ∀ (css : List (List (ConstantVal .anon × Nat))),
      (∀ cs ∈ css, ∀ x ∈ cs, env.find? x.1.name = none) →
      (∀ cs ∈ css, ∀ x ∈ cs, Decl.NonAuxKey x.1.name) →
      ((css.map (·.map (·.1.name))).flatten).Nodup →
      EnvExt env (consBlockCtors nP css env) := by
  intro css hfr hna hnd
  have hsum : ∀ (cs : List (ConstantVal .anon × Nat)) (e : Env .anon),
      (∀ x ∈ cs, e.find? x.1.name = none) → (∀ x ∈ cs, Decl.NonAuxKey x.1.name) →
      (cs.map (·.1.name)).Nodup →
      EnvExt e (consSumCtors nP cs e) := by
    intro cs
    induction cs with
    | nil => intro e _ _ _; exact EnvExt.refl e
    | cons x rest ih =>
      intro e hf hna' hnd'
      obtain ⟨hnotIn, hndRest⟩ := List.nodup_cons.mp hnd'
      have hext1 : EnvExt e ⟨.ctorInfo x.1 nP x.2 :: e.consts⟩ :=
        ⟨fun {k ci} hfk => by
          rw [Env.find?_cons]
          have hne : x.1.name ≠ k := fun heq => by
            subst heq; rw [hf x List.mem_cons_self] at hfk; exact nomatch hfk
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne] using hfk,
         fun {T _ _} _ => by
          rw [Env.find?_cons]
          have hne : x.1.name ≠ projTableName T := fun h => hna' x List.mem_cons_self T .projTable h
          simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]⟩
      have hfRest : ∀ y ∈ rest, (⟨.ctorInfo x.1 nP x.2 :: e.consts⟩ : Env .anon).find? y.1.name = none := by
        intro y hy
        rw [Env.find?_cons]
        have hne : x.1.name ≠ y.1.name := fun heq => hnotIn (by dsimp only; rw [heq]; exact List.mem_map_of_mem hy)
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne] using hf y (List.mem_cons_of_mem _ hy)
      exact hext1.trans (ih _ hfRest (fun y hy => hna' y (List.mem_cons_of_mem _ hy)) hndRest)
  have hblk : ∀ (css' : List (List (ConstantVal .anon × Nat))) (e : Env .anon),
      (∀ cs ∈ css', ∀ x ∈ cs, e.find? x.1.name = none) →
      (∀ cs ∈ css', ∀ x ∈ cs, Decl.NonAuxKey x.1.name) →
      ((css'.map (·.map (·.1.name))).flatten).Nodup →
      EnvExt e (consBlockCtors nP css' e) := by
    intro css'
    induction css' with
    | nil => intro e _ _ _; exact EnvExt.refl e
    | cons cs rest ih =>
      intro e hf hna' hnd'
      simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hnd'
      obtain ⟨hndCs, hndRest, hdisj⟩ := hnd'
      have hext1 := hsum cs e (hf cs List.mem_cons_self) (hna' cs List.mem_cons_self) hndCs
      have hfRest : ∀ cs' ∈ rest, ∀ x ∈ cs', (consSumCtors nP cs e).find? x.1.name = none := by
        intro cs' hcs' x hx
        refine fresh_of_consSumCtors_not_mem cs (hf cs' (List.mem_cons_of_mem _ hcs') x hx) ?_
        intro y hy heq
        exact hdisj y.1.name (List.mem_map_of_mem hy) x.1.name
          (List.mem_flatten.mpr ⟨cs'.map (·.1.name), List.mem_map_of_mem hcs', List.mem_map_of_mem hx⟩) heq
      exact hext1.trans (ih _ hfRest (fun cs' hcs' => hna' cs' (List.mem_cons_of_mem _ hcs')) hndRest)
  exact hblk css env hfr hna hnd

private theorem occDeep_false_of_constsResolve_fresh {env : Env .anon} {names : List (Key .anon)}
    (hfresh : ∀ m ∈ names, env.find? m = none) :
    ∀ (e : Expr .anon), e.constsResolve env = true → e.occDeep names = false
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .lit _, _ => rfl
  | .fvar _ ty, h => occDeep_false_of_constsResolve_fresh hfresh ty h
  | .const n _, h => by
    simp only [Expr.occDeep]
    cases hmem : names.contains n with
    | false => rfl
    | true =>
      obtain ⟨m, hm, heq⟩ := List.contains_iff_exists_mem_beq.mp hmem
      have hmn : m = n := (beq_iff_eq.mp heq).symm
      subst hmn
      simp only [Expr.constsResolve, hfresh m hm, Option.isSome_none] at h
      exact absurd h (by decide)
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.occDeep, occDeep_false_of_constsResolve_fresh hfresh f h.1,
      occDeep_false_of_constsResolve_fresh hfresh a h.2, Bool.or_self]
  | .lam d b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.occDeep, occDeep_false_of_constsResolve_fresh hfresh d h.1,
      occDeep_false_of_constsResolve_fresh hfresh b h.2, Bool.or_self]
  | .forallE d b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.occDeep, occDeep_false_of_constsResolve_fresh hfresh d h.1,
      occDeep_false_of_constsResolve_fresh hfresh b h.2, Bool.or_self]
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.occDeep, occDeep_false_of_constsResolve_fresh hfresh t h.1.1,
      occDeep_false_of_constsResolve_fresh hfresh v h.1.2,
      occDeep_false_of_constsResolve_fresh hfresh b h.2, Bool.or_self]
  | .proj _ _ e, h =>
    occDeep_false_of_constsResolve_fresh hfresh e ((Bool.and_eq_true _ _).mp h).2

private theorem constsResolve_instantiate1 {env : Env .anon} :
    ∀ (e v : Expr .anon) (d : Nat), e.constsResolve env = true → v.constsResolve env = true →
      (e.instantiate1 v d).constsResolve env = true
  | .bvar i, v, d, _, hv => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .sort _, _, _, h, _ => h
  | .lit _, _, _, h, _ => h
  | .const _ _, _, _, h, _ => h
  | .fvar _ _, _, _, h, _ => h
  | .app f a, v, d, h, hv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve,
      constsResolve_instantiate1 f v d h.1 hv, constsResolve_instantiate1 a v d h.2 hv, Bool.and_self]
  | .lam t b _, v, d, h, hv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve,
      constsResolve_instantiate1 t v d h.1 hv, constsResolve_instantiate1 b v (d + 1) h.2 hv, Bool.and_self]
  | .forallE t b _, v, d, h, hv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve,
      constsResolve_instantiate1 t v d h.1 hv, constsResolve_instantiate1 b v (d + 1) h.2 hv, Bool.and_self]
  | .letE t val b _, v, d, h, hv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve,
      constsResolve_instantiate1 t v d h.1.1 hv, constsResolve_instantiate1 val v d h.1.2 hv,
      constsResolve_instantiate1 b v (d + 1) h.2 hv, Bool.and_self]
  | .proj s _ e, v, d, h, hv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, h.1,
      constsResolve_instantiate1 e v d h.2 hv, Bool.and_self]

private theorem constsResolve_instPisWith {env : Env .anon} :
    ∀ (ps : List (Expr .anon)) (e r : Expr .anon),
      (∀ p ∈ ps, p.constsResolve env = true) →
      e.constsResolve env = true →
      instPisWith ps e = some r → r.constsResolve env = true
  | [], e, r, _, he, h => by simp [instPisWith] at h; subst h; exact he
  | p :: ps, .forallE _ b _, r, hps, he, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    simp only [instPisWith] at h
    exact constsResolve_instPisWith ps _ r (fun x hx => hps x (List.mem_cons_of_mem _ hx))
      (constsResolve_instantiate1 b p 0 he.2 (hps p List.mem_cons_self)) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by
    simp [instPisWith] at h

private theorem declared_ctor_cidx_and_fields
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    {members : Array Ixon.MutConst}
    (hmuts : c.info = .muts members) :
    ∀ (j : Nat) (m : Member) (ind : Ixon.Inductive) (k : Nat) (fr : FieldRow),
      (m0 :: dataRest)[j]? = some m →
      members[j]? = some (.indc ind) →
      m.ctors[k]? = some fr →
      ∃ (hk : k < ind.ctors.size),
        fr.cv.name = keyOf t (Core.cprjAddr (ixAddr b₀) j k) ∧
        fr.raw.fields = (ind.ctors[k]'hk).fields.toNat := by
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  have horig := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horig unique
  obtain ⟨_, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
  subst cA
  have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmuts)
  subst msA
  obtain ⟨source, members', _, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans (hb₀ ▸ hrecA))
  subst source
  have hmsEq : members' = members := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts)
  subst members'
  intro j m ind k fr hm hmsJ hfr
  obtain ⟨ind', _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem' hdeclR hm
  have hmsJ' : members[j]? = some (.indc ind') := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
  have hindEq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hmsJ'.symm.trans hmsJ))
  subst ind'
  have hkLt : k < ind.ctors.size := by
    have h1 := (List.getElem?_eq_some_iff.mp hfr).1
    rw [hmEq] at h1
    simpa [Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxs] using h1
  have hchk := everyA j ind hmsJ
  obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := hchk
  have hjLtM : j < members.size := (Array.getElem?_eq_some_iff.mp hmsJ).1
  have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk j 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  have hctK : ind.ctors[k]? = some (ind.ctors[k]'hkLt) := Array.getElem?_eq_getElem hkLt
  obtain ⟨_, _, _, _, hcidxEq, _⟩ :=
    traversal_ctor_return_and_closed ht hS.blobs hbound unique hashA keyA deA mutsA hmsJ
      (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr k (Nat.zero_le _)
      (ind.ctors[k]'hkLt) hctK
  obtain ⟨y, hy, hwire⟩ := mapM_option_getElem' hxs (by rwa [Array.getElem?_toList])
  rw [hmEq] at hfr
  simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map, hy, Option.map_some,
    Option.some.injEq] at hfr
  have hfrEq : fr = { key := keyOf t (ctorAddr (ixAddr b₀) (0 + j) y.cidx), raw := y } := hfr.symm
  unfold ctorWireAt at hwire
  simp only [Option.map_eq_some_iff] at hwire
  obtain ⟨tyC, _, hrecC⟩ := hwire
  refine ⟨hkLt, ?_, ?_⟩
  · rw [hfrEq, ← hrecC]
    simp [FieldRow.cv, Ix.Kernel.Reader.ctorRecordOf, hcidxEq, Core.cprjAddr, Core.projAddr,
      ctorAddr, constructorProjection]
  · rw [hfrEq, ← hrecC]; rfl

/-- **Stage 1 `NewLoads` discharge (`hnewLoads₁`)**: applies
`ScopedLiftInstances.newLoads_consBlockInds`, discharging `htwf`, `hlf`, `hstore`, `hnd`, `hcvLen`,
`hmemLt`, `hnPLt`, `hnIdxLt`, `hnCtorLt`, `hmemAddr`, `hprojInd`, `hblkRec`, `hfreshC`, `hctorAddr`,
`hresM`, `hzeroField`, and `hreloadCprj` directly from the authenticated gate and Stage 1
`BlockIndsRunJ`. -/
theorem ordinaryNewLoads1_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hlf : Core.ScopedLoadFacts (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩))
    (hheld : ∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩)
    (hmodeled : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False)
    (hnoProjAllowed : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False)
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (hnonRec : ∀ (a : Bytes.Address) (j : Nat), j < cvTas.length →
      ixAddr a = Core.iprjAddr (ixAddr b₀) j →
      Core.NonrecursiveLoad (liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)) a → blockRawRec p₀ = false)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let isRec := blockRawRec p₀
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    ∀ added : List (ConstantInfo .anon),
      env₁ = ⟨added ++ cS.env.consts⟩ →
      (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
      NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added := by
  intro cS isRec env₁
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsClosed⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨_, _, _, hresM0, _, hresC0, _⟩ := hshapeOk
  have hresC_mem : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    have hcAll : (ct.cv, ct.raw.fields) ∈ p₀.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨m.shape.ctors, List.mem_map_of_mem hms,
        List.mem_map.mpr ⟨ct, hct, rfl⟩⟩
    exact (hresC0 _ hcAll).2
  obtain ⟨_, hnP56, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hp1NP : p₁.nP = m0.raw.params := by
    rw [hp1Eq, BlockShape.withSorts_nP]; exact hpNP
  have hcvLen : cvTas.length = p₁.members.length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hp1Members, ← hpMembers]; exact h1
  have hcvLenData : cvTas.length = (m0 :: dataRest).length := by
    rw [hcvLen, hp1Members, List.length_map]
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hnd : (cvTas.map (·.name)).Nodup := by rw [hcvNamesData]; exact hmemNd
  have hreadCopy := hread
  obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  have hreadCopy := hread
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hctorKeyFields := declared_ctor_cidx_and_fields htrace hrecA hS hbound ht hb₀ hreadCopy hmutsR
  have hctorKeyFields := declared_ctor_cidx_and_fields htrace hrecA hS hbound ht hb₀ hreadCopy hmutsR
  have hmemAddr : ∀ j (hj : j < cvTas.length),
      (cvTas[j]'hj).name = keyOf cS.t (Core.iprjAddr (ixAddr b₀) j) := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    have hget := congrArg (fun l => l[j]?) hcvNamesData
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjD,
      Option.map_some, Option.some.injEq] at hget
    exact hget.trans (hmemBds j hjD).2.1.symm
  have hprojInd : ∀ j < cvTas.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS.E (Core.iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, _, _, hindJ, _, _, _⟩ := declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hrecI := (hmembersA' members hmutsR j (.indc ind) hmsJ).1
    refine ⟨memberProjection (ixAddr b₀) j (.indc ind), ?_, rfl⟩
    have h1 : Core.iprjAddr (ixAddr b₀) j = memberAddr (ixAddr b₀) j (.indc ind) := rfl
    change Ix.Cert.recordAt E₀ (Core.iprjAddr (ixAddr b₀) j) = _
    rw [h1, ← hS.recordOf_eq_recordAt]
    exact hrecI
  have hblkRec : Ix.Cert.recordAt cS.E (ixAddr b₀) = some c ∧ c.info = .muts members ∧
      ∀ j (hj : j < cvTas.length), ∃ ind : Ixon.Inductive,
        members[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ind.indices.toNat = (p₁.members[j]'(hcvLen ▸ hj)).nIdx ∧
        ind.ctors.size = (p₁.members[j]'(hcvLen ▸ hj)).ctors.length := by
    refine ⟨(hS.recordOf_eq_recordAt _).symm.trans hrecA', hmutsR, ?_⟩
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, _, xs, hindJ, hmemEq, _, hxs⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hparEq : ind.params.toNat = p₁.nP := by
      have h1 := (hmemFields _ (List.getElem_mem hjD)).2.trans hnP0.symm
      rw [hmemEq] at h1
      exact h1.trans hp1NP.symm
    have hmsAt : p₁.members[j]'(hcvLen ▸ hj) = ((m0 :: dataRest)[j]'hjD).shape := by
      have h1 : p₁.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
      rw [List.getElem?_eq_getElem (hcvLen ▸ hj)] at h1
      exact Option.some.inj h1
    refine ⟨ind, hmsJ, hparEq, ?_, ?_⟩
    · rw [hmsAt, hmemEq]; rfl
    · rw [hmsAt, hmemEq]
      simp [Member.shape, Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxs]
  have hfreshC : ∀ ms ∈ p₁.members, ∀ ct ∈ ms.ctors,
      (consBlockInds p₁ isRec cvTas 0 cS.env).find? ct.1.name = none := by
    intro ms hms ct hct
    rw [hp1Members] at hms
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem' hdeclR hj
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hfr
    obtain ⟨hkLt, hfrKey', _⟩ := hctorKeyFields j m ind k fr hj hmsJ hk
    have hfrKey : fr.cv.name = keyOf t (ctorAddr A j k) := by
      simpa [hb₀, Core.cprjAddr, Core.projAddr, ctorAddr, constructorProjection] using hfrKey'
    have hfresh0 : cS.env.find? fr.cv.name = none := by
      rw [hfrKey]
      exact hfreshA _ (Or.inr ⟨members, j, .indc ind, hmutsR, hmsJ, Or.inr ⟨ind, k, rfl, hkLt, rfl⟩⟩)
    refine fresh_of_consBlockInds_not_mem cvTas 0 hfresh0 ?_
    intro cv hcv heq
    have hcvIn : cv.name ∈ (m0 :: dataRest).map Member.key := by
      rw [← hcvNamesData]; exact List.mem_map_of_mem hcv
    obtain ⟨m', hm', hm'Eq⟩ := List.mem_map.mp hcvIn
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    have hdisj := hblockNd.1.2.2
    have h1 : m'.key ∈ ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) := by
      rw [List.map_map]; exact List.mem_map.mpr ⟨m', hm', rfl⟩
    have h2 : fr.cv.name ∈ (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
        fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
      rw [List.map_map, List.map_map]
      exact List.mem_map.mpr ⟨fr, List.mem_flatMap.mpr ⟨m, hm, hfr⟩, rfl⟩
    exact hdisj m'.key h1 fr.cv.name h2 (hm'Eq.trans heq)
  have hctorAddr : ∀ j (hj : j < p₁.members.length),
      ∀ k (hk : k < (p₁.members[j]'hj).ctors.length),
      ((p₁.members[j]'hj).ctors[k]'hk).1.name = keyOf cS.t (Core.cprjAddr (ixAddr b₀) j k) := by
    intro j hj k hk
    have hjD : j < (m0 :: dataRest).length := by rw [hp1Members, List.length_map] at hj; exact hj
    have hmsAt : p₁.members[j]'hj = ((m0 :: dataRest)[j]'hjD).shape := by
      have h1 : p₁.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some.inj h1
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hjD)
    have hkFr : k < ((m0 :: dataRest)[j]'hjD).ctors.length := by
      rw [hmsAt] at hk; simpa [Member.shape] using hk
    have hctAt : (p₁.members[j]'hj).ctors[k]'hk =
        ((((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).cv, (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).raw.fields) := by
      have h1 : (p₁.members[j]'hj).ctors[k]? =
          some ((((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).cv,
            (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr).raw.fields) := by
        rw [hmsAt]; simp [Member.shape, List.getElem?_eq_getElem hkFr]
      rw [List.getElem?_eq_getElem hk] at h1
      exact Option.some.inj h1
    rw [hctAt]
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    obtain ⟨_, hfrKey', _⟩ := hctorKeyFields j ((m0 :: dataRest)[j]'hjD) ind k
      (((m0 :: dataRest)[j]'hjD).ctors[k]'hkFr) (List.getElem?_eq_getElem hjD) hmsJ
      (List.getElem?_eq_getElem hkFr)
    exact hfrKey'
  have hresM : ∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false := by
    intro cv hcv
    have hmemN : cv.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hcvNames]; exact List.mem_map_of_mem hcv
    obtain ⟨ms, hms, hmsEq⟩ := List.mem_map.mp hmemN
    rw [← hmsEq]; exact (hresM0 ms hms).2
  have hzeroField : ∀ (b : Bytes.Address) (i : F) (hj : ZMod.val i < p₁.members.length)
      (ct : ConstantVal .anon × Nat),
      ixAddr b = ixAddr b₀ →
      (p₁.members[ZMod.val i]'hj).ctors = [ct] →
      Core.ZeroFieldCtorLoad (liftScopedCtx cS env₁) b i → ct.2 = 0 := by
    intro b i hj ct hbEq hctEq hz
    obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, v',
      hhB, haB, hexB, _, hcb', hms', hct', _, hldv, hraw⟩ :=
      Ingress.get_ci_cprj_spec hz.good.2 hz.blockRep hz.observed
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
    have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hz.good.1 blkBytes hhB haB
    have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
    subst ms'
    have hiD : ZMod.val i < (m0 :: dataRest).length := by rw [hp1Members, List.length_map] at hj; exact hj
    obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members.toList[ZMod.val i]? = some (.indc ind) := by
      rw [horderR, List.getElem?_map, hindJ]; rfl
    have hindEq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hmsI))
    subst ind'
    have hmsAt : p₁.members[ZMod.val i]'hj = ((m0 :: dataRest)[ZMod.val i]'hiD).shape := by
      have h1 : p₁.members[ZMod.val i]? = some ((m0 :: dataRest)[ZMod.val i]'hiD).shape := by
        rw [hp1Members, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some.inj h1
    have hct0_shape : ((m0 :: dataRest)[ZMod.val i]'hiD).shape.ctors[0]? = some ct := by
      rw [← hmsAt, hctEq]; rfl
    simp only [Member.shape, List.getElem?_map] at hct0_shape
    obtain ⟨fr0, hfr0, hctPair⟩ := Option.map_eq_some_iff.mp hct0_shape
    have hmsI' : members[ZMod.val i]? = some (.indc ind) := by rwa [← Array.getElem?_toList]
    obtain ⟨h0Lt, _, hnfFr⟩ := hctorKeyFields (ZMod.val i) ((m0 :: dataRest)[ZMod.val i]'hiD) ind 0 fr0
      (List.getElem?_eq_getElem hiD) hmsI' hfr0
    have hct'Eq : ct' = ind.ctors[0]'h0Lt := by
      rw [ZMod.val_zero, Array.getElem?_toList, Array.getElem?_eq_getElem h0Lt] at hct'
      exact Option.some.inj hct'.symm
    subst ct'
    have hnfEq : ct.2 = (ind.ctors[0]'h0Lt).fields.toNat := by
      have h2 := congrArg Prod.snd hctPair
      exact h2.symm.trans hnfFr
    obtain ⟨nl', ty', blk', idx', cidx', np', u', hz0⟩ := hz.zeroFields
    rw [hldv] at hz0
    obtain ⟨_, _, _, hnf56, _, _, _, _, _, _, hvC, _⟩ := hraw
    rw [hvC] at hz0
    have hv := Except.ok.inj hz0
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    have hnfField : ((ind.ctors[0]'h0Lt).fields.toNat : F) = (0 : F) :=
      Aiur.Value.field.inj hargs.2.2.2.2.2.2.1
    have hnfVal := congrArg ZMod.val hnfField
    rw [ZMod.val_natCast_of_lt (Nat.lt_trans hnf56 (by decide)), ZMod.val_zero] at hnfVal
    exact hnfEq.trans hnfVal
  have hreloadCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ → ZMod.val i < cvTas.length →
      ∃ ci₀, Core.CIPtrRep (keyOf cS.t) h' ptr ci₀ := by
    intro bp ptr i j h h' cs b ev good hb hbEq hiLt
    have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
    have horigRows := originalRows hbound htrace.subFam
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
    have hchkOrig := OriginalRows.checked hbound horigRows unique
    obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
    have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
    have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
    subst cA
    have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
    subst msA
    have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
    obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, _,
      hhB, haB, hexB, _, hcb', hms', hct', _, _, _⟩ :=
      Ingress.get_ci_cprj_spec good.2 hb ev
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
    have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
    have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
    subst ms'
    have hiD : ZMod.val i < (m0 :: dataRest).length := hcvLenData ▸ hiLt
    obtain ⟨ind, _, _, hindJ, _, _, _⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members[ZMod.val i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hindEq : ind' = ind := by
      have hmsI' : members.toList[ZMod.val i]? = some (.indc ind) := by
        rwa [Array.getElem?_toList]
      exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hmsI'))
    subst ind'
    have hctJ : ind.ctors[ZMod.val j]? = some ct' := by
      rwa [← Array.getElem?_toList]
    have hchk := everyA (ZMod.val i) ind hmsI
    obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, base, child, constructors⟩ := hchk
    have hiLtM : ZMod.val i < members.size := (Array.getElem?_eq_some_iff.mp hmsI).1
    have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk (ZMod.val i) 0 _ :=
      ⟨_, _, _, child, by simpa using constructors⟩
    obtain ⟨declared, hreadC, hbdC, hdefC, hcidxEq, _⟩ :=
      traversal_ctor_return_and_closed ht hS.blobs hbound unique hashA keyA deA mutsA hmsI
        (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr (ZMod.val j) (Nat.zero_le _)
        ct' hctJ
    rw [hb₀TrEq, ← hbEq] at hreadC
    obtain ⟨ty', _, _, hrep, _⟩ := LoadedReads.get_ci_cprj_load_canon ht good.1 good.2 hb ev
      (hbEq ▸ hrecA') hmutsR hmsI hctJ hcidxEq hreadC hbdC hdefC
    exact ⟨_, hrep⟩
  obtain ⟨_, _, _, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  have hmemberCanonFacts : ∀ j (hj : j < cvTas.length),
      ∃ (ind : Ixon.Inductive) (rawTy : Expr .anon),
        members[j]? = some (.indc ind) ∧
        (exprReader t (fun x => E₀.blobs.get? x) c id
          (blockSelf t (ixAddr b₀) members)).read ind.typ = .ok rawTy ∧
        rawTy.looseBVarsBounded 0 = true ∧
        rawTy.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
        (cvTas[j]'hj).levelParams = List.range ind.lvls.toNat ∧
        LoadedReads.canonAnn c (List.range ind.lvls.toNat)
          ((Ingress.mutsRootOffset members.toList j : Nat) : F) ind.typ rawTy =
          some (cvTas[j]'hj).type := by
    intro j hj
    have hjD : j < (m0 :: dataRest).length := hcvLenData ▸ hj
    obtain ⟨ind, indTy, xsM, hindJ, hmEq, hreadM, _⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hjD)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hmsP0 : p₀.members[j]? = some ((m0 :: dataRest)[j]'hjD).shape := by
      rw [hpMembers, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
    obtain ⟨_, cv', _, hcv', _, _, hlpsCvT, hcheck, _, _⟩ := hformInd j _ hmsP0
    have hcvEq : cv' = cvTas[j]'hj := Option.some.inj (hcv'.symm.trans (List.getElem?_eq_getElem hj))
    subst cv'
    have hbasic := constantValCheckJ_basic_inv hcheck
    have hlpsRaw : ((m0 :: dataRest)[j]'hjD).shape.cvT.levelParams = List.range ind.lvls.toNat := by
      simp [Member.shape, Member.cv, hmEq, Declared.fromRecord, Ix.Kernel.Reader.indRecordOf]
    have htyRaw : ((m0 :: dataRest)[j]'hjD).type = indTy := by rw [hmEq]; rfl
    have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
    have horigRows := originalRows hbound htrace.subFam
      (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
    have hchkOrig := OriginalRows.checked hbound horigRows unique
    obtain ⟨_, cA, msA, _, _, _, hashA, keyA, deA, mutsA, _, _, _, everyA⟩ := hchkOrig
    have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
    have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
    subst cA
    have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
    subst msA
    have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
    obtain ⟨declaredJ, _, _, _, hreadJ, hbdJ, hdefJ, _⟩ := (everyA j ind hmsJ).former ht hS.blobs hbound
    rw [hb₀ByteEq] at hreadJ
    have hdeclJEq : declaredJ = ((m0 :: dataRest)[j]'hjD).type := by
      rw [htyRaw]; exact Except.ok.inj (hreadJ.symm.trans hreadM)
    rw [hdeclJEq] at hbdJ hdefJ
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hcanonB := hformerAligned c members hrecAt hmutsR j hjD hj ind hmsJ
    refine ⟨ind, ((m0 :: dataRest)[j]'hjD).type, hmsJ, htyRaw ▸ hreadM, hbdJ,
      hdefJ, (hbasic.2.1.trans hlpsCvT).trans hlpsRaw, canonAnn_of_canonBinderAnn hcanonB⟩
  have hreloadCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (j : Nat) (hj : j < cvTas.length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr → ixAddr a = Core.iprjAddr (ixAddr b₀) j →
      Core.CIPtrRep (keyOf t) h' ptr (.indInfo (cvTas[j]'hj) (blockCapsAt p₁ j isRec)) := by
    intro addr ptr h h' cs a j hj ev good ha haEq
    obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts j hj
    have hjLtU64 : j < UInt64.size := Nat.lt_trans (hcvLenData ▸ hj) hmemLt
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hjLtU64
    have hrecI : recordOf E₀ (ixAddr a) = some (memberProjection (ixAddr b₀) j (.indc ind)) := by
      rw [haEq]
      exact (hmembersA' members hmutsR j (.indc ind) hmsJ).1
    obtain ⟨_, ty', hcan', _, hrep, _⟩ :=
      LoadedReads.get_ci_iprj_canon ht good.1 good.2 ha ev hrecI rfl hrecA' hmutsR
        (by rw [hj64]; exact hmsJ) hreadM hbdM hdefM
    rw [hj64] at hcan'
    have htyEq : ty' = (cvTas[j]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
    have hnameEq : keyOf t (ixAddr a) = (cvTas[j]'hj).name := by
      rw [haEq]; exact (hmemAddr j hj).symm
    have hcvEq : (⟨keyOf t (ixAddr a), List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) =
        cvTas[j]'hj := by
      cases hcv : cvTas[j]'hj with
      | mk nm lps ty =>
        rw [hcv] at hnameEq hlpsCv htyEq
        dsimp only at hnameEq hlpsCv htyEq
        rw [hnameEq, ← hlpsCv, htyEq]
    have hκEq : Core.keyOf t = keyOf t := funext (LoadedReads.keyOf_eq t)
    simpa only [hcvEq, hκEq] using hrep (blockCapsAt p₁ j isRec)
  have hreloadIprj : ∀ (bp ptr : SV) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hj : ZMod.val i < cvTas.length),
      ObsFn W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs →
      Core.Good (liftScopedCtx cS env₁).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      Core.CIPtrRep (keyOf t) h' ptr
        (.indInfo (cvTas[ZMod.val i]'hj) (blockCapsAt p₁ (ZMod.val i) isRec)) := by
    intro bp ptr i h h' cs b hj ev good hb hbEq
    obtain ⟨ind, rawTy, hmsJ, hreadM, hbdM, hdefM, hlpsCv, hcanonM⟩ := hmemberCanonFacts (ZMod.val i) hj
    obtain ⟨ty', hcan', _, hrep, _⟩ :=
      LoadedReads.get_ci_iprj_load_canon ht good.1 good.2 hb ev (hbEq ▸ hrecA') hmutsR
        hmsJ (hbEq ▸ hreadM) hbdM hdefM
    have htyEq : ty' = (cvTas[ZMod.val i]'hj).type := Option.some.inj (hcan'.symm.trans hcanonM)
    have hnameEq : Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)) =
        (cvTas[ZMod.val i]'hj).name := by
      rw [hbEq]; exact (hmemAddr (ZMod.val i) hj).symm
    have hcvEq : (⟨Core.keyOf t (Core.iprjAddr (ixAddr b) (ZMod.val i)),
        List.range ind.lvls.toNat, ty'⟩ : ConstantVal .anon) =
        cvTas[ZMod.val i]'hj := by
      cases hcv : cvTas[ZMod.val i]'hj with
      | mk nm lps ty =>
        rw [hcv] at hnameEq hlpsCv htyEq
        dsimp only at hnameEq hlpsCv htyEq
        rw [hnameEq, ← hlpsCv, htyEq]
    have hκEq : Core.keyOf t = keyOf t := funext (LoadedReads.keyOf_eq t)
    have hrep' := hrep (blockCapsAt p₁ (ZMod.val i) isRec)
    rw [hcvEq, hκEq] at hrep'
    exact hrep'
  exact newLoads_consBlockInds htwf hlf hS hnd hcvLen (hcvLenData ▸ hmemLt)
    (hp1NP ▸ hnP56)
    (fun ms hms => by
      rw [hp1Members] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hmemBds j hj).2.2.1)
    (fun ms hms => by
      rw [hp1Members] at hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hmemBds j hj).2.2.2.1)
    hmemAddr hprojInd hheld hblkRec hfreshC hctorAddr hresM
    (fun bp h h' cs b ev good hb hbEq => hmodeled bp h h' cs b ev good.1 good.2 hb hbEq)
    (fun bp h h' cs b i ev good hb hbEq hiLt =>
      hnoProjAllowed bp h h' cs b i ev good.1 good.2 hb hbEq (hcvLenData ▸ hiLt))
    hnonRec hzeroField hreloadCI hreloadIprj hreloadCprj

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads1_discharge [propext, Classical.choice, Quot.sound]

/-- **Stage 2 discharge (`hstage2`)**: discharges all Stage 2 obligations completely from the
authenticated gate and `FormerCanonAlignedAt`. -/
theorem ordinaryStage2_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (helim : DeclaredElimination (m0 :: dataRest) es)
    (_hdelta : delta ≤ 1)
    (he0 : ∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls))
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hpNP : p₀.nP = m0.raw.params)
    (_hpLps : p₀.lps = List.range m0.raw.lvls)
    (hpLarge : p₀.large = (delta == 1))
    (hcvLen : cvTas.length = (p₀.complete p₁).members.length) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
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
            startGuards rGuards stopGuards csGuards) := by
  intro cS isRec p env₁ cS₁
  have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsClosed⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  obtain ⟨_, _, _, hresM0, hresR0, hresC0, _, _, _, _, rsS, _, hsplitS, _, _, _, _, _, _, hp0RecsEq⟩ :=
    blockShape?_inv (blockParts?_inv hparts)
  have hresC_mem : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hms : m.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm
    have hcAll : (ct.cv, ct.raw.fields) ∈ p₀.allCtors := by
      unfold BlockShape.allCtors
      exact List.mem_flatten.mpr ⟨m.shape.ctors, List.mem_map_of_mem hms,
        List.mem_map.mpr ⟨ct, hct, rfl⟩⟩
    exact (hresC0 _ hcAll).2
  obtain ⟨hnl32, hnP56, hmemBds⟩ :=
    stage2_member_bounds_and_traces htrace hrecA hS hbound hresC_mem hb₀ hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨_, _, _, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  have hpMembersP : p.members = (m0 :: dataRest).map Member.shape := by
    simp only [p, BlockParts.complete_members, hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpNPP : p.nP = m0.raw.params := by
    simp only [p, BlockParts.complete_nP, hp1Eq, BlockShape.withSorts_nP]; exact hpNP
  have hpLargeP : p.large = (delta == 1) := by
    simp only [p, BlockParts.complete, hp1Eq, BlockShape.withSorts]; exact hpLarge
  have hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true) := by
    simp only [p, BlockParts.complete_isProp, BlockParts.complete_resSort, hp1Eq,
      BlockShape.withSorts_isProp, BlockShape.withSorts_resSort]
  have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  -- Stage 1 `m0` sort alignment from `hInd`
  have hm0Sort : ∃ u0, EndsAt (m0.raw.params + m0.raw.indices) m0.type u0 ∧
      (∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u0) := by
    obtain ⟨u0, hend0⟩ := hends m0 List.mem_cons_self
    obtain ⟨ms0', rest', cvTa0', s0', cvs', hm0Cons, htele0, _, -, rfl, hcvTasEq, -⟩ := hInd
    rw [hpMembers, List.map_cons] at hm0Cons
    have hms0Eq : ms0' = m0.shape := (List.cons.inj hm0Cons).1.symm
    subst ms0'
    have hcv0 : cvTas[0]? = some cvTa0' := by rw [hcvTasEq]; rfl
    have huEq : s0' = u0 :=
      blockTeleRunJ_endsAt_sort_of_formerAligned hS hread hformerAligned hcv0 htele0 (hpNP ▸ hend0)
    have hresEq : p.resSort = s0' := by
      simp only [p, BlockParts.complete_resSort, BlockShape.withSorts_resSort]
    exact ⟨u0, hend0, fun _ => by rw [hresEq, huEq]⟩
  -- Unwind `StageFamilyTrace`, `OriginalsTrace`, and `PeersAgreeTrace`
  obtain ⟨tr⟩ := extractStageFamilyTrace htrace.obsFam
  have hrcClean : Core.RCRep t lim tr.h₁ tr.clean :=
    role_ctx_without_axioms_rcRep (Core.RCRep.mono htrace.locExt htrace.rcRep) tr.obsClean
  have ext1_8 : Heap.Extends tr.h₁ tr.h₈ :=
    tr.ext₂.trans <| tr.ext₃.trans <| tr.ext₄.trans <| tr.ext₅.trans <|
      tr.ext₆.trans <| tr.ext₇.trans tr.ext₈
  have ext1_Peers : Heap.Extends tr.h₁ tr.blockElimTrace.h₂ :=
    ext1_8.trans tr.blockElimTrace.extToPeers
  have ext1_Orig : Heap.Extends tr.h₁ tr.h₉ := ext1_8.trans tr.ext₉
  have haddr2 := Bytes.repAddressRef_heapMono₂ addrTy
    (htrace.locExt.trans (tr.ext₁.trans tr.ext₂)) htrace.ownerRef
  obtain ⟨_, bytesL, src, _, hashL, keyL, deL, _, _, _, _, _, _, repL⟩ :=
    Ingress.load_verified_constant_decode_bounded haddr2 tr.obsLoad
  have hbytesHashed : Hashed calls ⟨bytesL.toArray⟩ :=
    Core.hashed_mono (fun cl h => htrace.subFam cl (tr.subLoad cl h)) hashL
  have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
  have hsrcEq : src = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
    hbytesHashed keyL deL
  subst src
  obtain ⟨_, _, _, _, _, ciL, infoL, _⟩ := repL
  have headL := (List.cons.inj (Aiur.Value.construct.inj ciL).2.2).1
  rw [← headL] at infoL
  obtain ⟨ms, hmuts, rowsL⟩ := Ingress.repConstantInfo_muts_inv infoL
  have hmemL := membersRep_of_repMutConstList rowsL
  have horig := originalRows hbound htrace.subFam
    (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
  have hchkOrig := OriginalRows.checked hbound horig unique
  obtain ⟨_, cO, msO, _, _, _, _, _, _, _, _, _, hhO, hkO, deO, shO, _, smO, _, hprojO, _⟩ := horig
  have hcOEq : cO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhO hkO deO
  subst cO
  have hmsOEq : msO = ms := Ixon.ConstantInfo.muts.inj (shO.symm.trans hmuts)
  subst msO
  have ext3_6 : Heap.Extends tr.h₃ tr.h₆ := tr.ext₄.trans (tr.ext₅.trans tr.ext₆)
  have hmem6 := repList_heapMono₂ _ (fun _ _ _ _ _ p => p) ext3_6 hmemL
  have haddr6 := Bytes.repAddressRef_heapMono₂ addrTy (tr.ext₃.trans ext3_6) haddr2
  obtain ⟨_, xs, hrepXs7, hnamesXs⟩ := Ingress.build_recur_addrs_spec hmem6 haddr6 tr.obsOrigAddrs
  have hxsLen : xs.length = ms.size := by
    have h1 := congrArg List.length hnamesXs
    simp only [List.length_map, List.length_mapIdx, Array.length_toList] at h1
    exact h1
  have hreadCopy := hread
  obtain ⟨_, e0_rb, he0Head_rb⟩ := readsBlock_recs_nonempty hread
  obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨m0_rb, _, delta_rb, hcons_rb, hdelta_rb, he0_rb, _, _, _⟩ := readsBlock_unpack hread hrecA' hFamRec'
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, hfirstR, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcREq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hmsREq : members = ms := Ixon.ConstantInfo.muts.inj (hmutsR.symm.trans hmuts)
  subst members
  have hctorKeyFields := declared_ctor_cidx_and_fields htrace hrecA hS hbound ht hb₀ hreadCopy hmuts
  have hb₀ByteEq : htrace.b₀ = b₀ := Decl.ixAddr_inj (htrace.ownerEq.trans hb₀.symm)
  -- Pin `tr.blockElimTrace.lvl0` to `u0` (from `hm0Sort`)!
  obtain ⟨u0, hend0, hresSortEq⟩ := hm0Sort
  have hrepU0 : RepKLevel tr.blockElimTrace.h₂ u0 tr.blockElimTrace.lvl0 := by
    obtain ⟨_, cC, msC, _, _, _, hhC, hkC, deC, shC, _, _, _, everyC⟩ := hchkOrig
    have hcCEq : cC = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhC hkC deC
    subst cC
    have hmsCEq : msC = ms := Ixon.ConstantInfo.muts.inj (shC.symm.trans hmuts)
    subst msC
    have hfirstChk := everyC 0 first hfirstR
    obtain ⟨declared0, _, _, _, hread0, hbd0, hdef0, _⟩ := hfirstChk.former ht hS.blobs hbound
    obtain ⟨_, rfl, rfl, hnl0, hp0, hi0, _, _, _, _, _, _, _, _, _, _, _,
      hpairs0, hraw0, hadd0, hext0, ⟨_, htele0⟩, _⟩ := hfirstChk
    obtain ⟨_, _, rep0, erased0⟩ := rawOfRead_stage ht hS.blobs hnl0 hpairs0 hraw0 hread0 hbd0 hdef0
    rw [Decl.evalBinOp_add_nat _ _ hadd0] at htele0
    obtain ⟨u0', hend0'⟩ := endOfFormer _ (by omega) (rep0.mono hext0) htele0
    have hdeclEnd0 : EndsAt (first.params.toNat + first.indices.toNat) declared0 u0' :=
      EndsAt.restore (erased0 ▸ hend0'.erase)
    have hinds0 : inds[0]? = some first := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map] at hfirstR
      obtain ⟨i, hi, heq⟩ := Option.map_eq_some_iff.mp hfirstR
      cases Ixon.MutConst.indc.inj heq; exact hi
    obtain ⟨ty0, xs0, hm0At, hreadM0, _⟩ := hdeclR.atMember hinds0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm0At
    have hdeclEq : declared0 = m0.type := by
      rw [hb₀ByteEq] at hread0
      rw [hm0At]
      exact Except.ok.inj (hread0.symm.trans hreadM0)
    have hm0RawEq : m0.raw = Ix.Kernel.Reader.indRecordOf first := by rw [hm0At]; rfl
    have hu0Eq : u0' = u0 := endsAt_unique (by
      rw [hdeclEq] at hdeclEnd0
      have h1 : m0.raw.params + m0.raw.indices = first.params.toNat + first.indices.toNat := by
        rw [hm0RawEq]; rfl
      rwa [← h1] at hdeclEnd0) hend0
    subst hu0Eq
    have hposXs : 0 < xs.length := by rw [hxsLen]; exact (Array.getElem?_eq_some_iff.mp hfirstR).1
    cases hxsCons : xs with
    | nil => rw [hxsCons] at hposXs; cases hposXs
    | cons a0 restXs =>
      rw [hxsCons] at hrepXs7 hnamesXs
      have hrep8 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) tr.ext₈ hrepXs7
      obtain ⟨_, _, hcons, ha0Ref, _⟩ := Lib.rep_cons_of_load hrep8 tr.blockElimTrace.ldCons
      injection hcons with ht0Eq _; subst ht0Eq
      have hsubCi : ∀ cl ∈ tr.blockElimTrace.csCi, cl ∈ calls :=
        fun cl h => htrace.subFam cl (tr.subBlockElim cl (tr.blockElimTrace.subCi cl h))
      obtain ⟨_, data0, c0, _, hh0, hk0, de0, _, _, hp0', hraw0'⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCi) ha0Ref tr.blockElimTrace.obsCi
      have ha0Eq : ixAddr a0 = _root_.Address.blake3Pure
          (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩) := by
        have h0 := congrArg (fun l => l[0]?) hnamesXs
        simp only [List.getElem?_map, List.getElem?_cons_zero, Option.map_some,
          List.getElem?_mapIdx, Array.getElem?_toList, hfirstR, Option.some.injEq] at h0
        exact h0
      have hproj0H : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩) :=
        hprojO 0 (.indc first) hfirstR
      have hsame0 := same_bytes_of_noConflict unique (Core.hashed_mono hsubCi hh0) hproj0H (hk0.trans ha0Eq)
      subst data0
      have hprojWf0 : (⟨.iPrj ⟨0, ixAddr htrace.b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
        ⟨htrace.b₀.size_toArray, by change 0 < UInt64.size; decide, by simp,
         by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
         by simp, Ixon.bindersWireWF_empty⟩
      have hc0Eq := Except.ok.inj (de0.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWf0))
      subst c0
      simp only [Ingress.GetCIRawResult] at hraw0'
      obtain ⟨-, pay0, cB0, msB0, indB0, vB0, inCall0, keyB0, deB0, _, infoB0, memB0, actB0, repB0⟩ := hraw0'
      have hcB0Eq : cB0 = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr)
        (Core.hashed_mono hsubCi inCall0) keyB0 deB0
      subst cB0
      have hmsB0Eq : msB0 = ms := Ixon.ConstantInfo.muts.inj (infoB0.symm.trans hmuts)
      subst msB0
      rw [Array.getElem?_toList] at memB0
      have hindB0Eq := Ixon.MutConst.indc.inj (Option.some.inj (memB0.symm.trans hfirstR))
      subst indB0
      have hvB0Eq := Except.ok.inj (actB0.symm.trans tr.blockElimTrace.ldInd)
      subst vB0
      obtain ⟨_, _, _, _, _, tyPtr0, _, _, _, _, hshape0, hrawTy0⟩ := repB0
      have hfs := (Aiur.Value.construct.inj hshape0).2.2
      simp only [List.cons.injEq] at hfs
      obtain ⟨_, hty0, hnp0, hni0, _⟩ := hfs
      have haddT := tr.blockElimTrace.hadd
      rw [hnp0, hni0] at haddT
      have haddEq := Decl.evalBinOp_add_nat first.params.toNat first.indices.toNat haddT
      have hobsLvlT := tr.blockElimTrace.obsLvl
      rw [hty0, haddEq] at hobsLvlT
      obtain ⟨_, _, repLvl, erasedLvl⟩ := rawOfRead_stage ht hS.blobs hnl0
        (Ingress.HashedPairs.sub hsubCi hp0') hrawTy0 hread0 hbd0 hdef0
      have hrepLvl' := repLvl.mono tr.blockElimTrace.ext₁'
      exact endOfSort (first.params.toNat + first.indices.toNat) (by omega)
        (EndsAt.restore (erasedLvl.symm ▸ hdeclEnd0.erase)) hrepLvl' hobsLvlT
  -- Prove `hmatch`
  have hmatch : ∀ m u d, (m0 :: dataRest)[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u := by
    intro m u d hm hend hd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst m
    have huEq : u = u0 := endsAt_unique hend hend0
    subst u
    obtain ⟨mE, uE, dE, hmE, hlenE, hdELe, hendE, hdEEq, hparamsE, _⟩ := helim
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmE
    subst mE
    have huEEq : uE = u0 := endsAt_unique hendE hend0
    subst uE
    have hm0RbEq : m0_rb = m0 := (List.cons.inj hcons_rb).1.symm
    subst m0_rb
    have hes0 : es[0]? = some e0_rb := by
      cases es with
      | nil => cases he0Head_rb
      | cons _ _ => simpa using he0Head_rb
    have he0Mem : e0_rb ∈ es := List.mem_of_getElem? hes0
    have he0Len : e0_rb.params.length = m0.raw.lvls + dE := (hparamsE e0_rb he0Mem).1
    have hdeltaRbEqE : delta_rb = dE := by
      have h1 := congrArg List.length (he0_rb e0_rb hes0)
      have hc1 : delta_rb = 0 ∨ delta_rb = 1 := by omega
      have hc2 : dE = 0 ∨ dE = 1 := by omega
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
        simp [Ix.Kernel.Reader.recLps] at h1 he0Len <;> omega
    have hlargeEq : p₀.large = u0.isNeverZero := by
      obtain ⟨hmlvl0', hnP0'⟩ := hfirst0 m0 rfl
      have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
        intro m' hm'
        have hms : m'.shape ∈ p₀.members := by rw [hpMembers]; exact List.mem_map_of_mem hm'
        exact (hresM0 _ hms).2
      have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
        intro e he
        have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
        have hrsSEq : rsS = es.map Eliminator.split := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).2
        have hrIn : e.split ∈ rsS := by rw [hrsSEq]; exact List.mem_map_of_mem he
        have hrcIn : (⟨e.split.1, e.split.2.2.1, e.split.2.1,
            recTargetOf p₀.memberNames e.split.2.1 e.split.1.type,
            e.split.2.2.2.map RecRule.rhs⟩ : RecShape .anon) ∈ p₀.recs := by
          rw [hp0RecsEq]; exact List.mem_map_of_mem hrIn
        exact hresR0 _ hrcIn
      have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
        unfold Declared.block at hblockNd
        rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
        simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
          using hblockNd.1.1
      obtain ⟨p₀_ord, hparts_ord, _, _, _, hpLarge_ord⟩ :=
        Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0_rb)
          (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta_rb)
          rfl hes0 rfl hdelta_rb (he0_rb e0_rb hes0) hends
          (fun m' hm' => (hmemFields m' hm').1.trans hmlvl0'.symm)
          (fun m' hm' ct hct => by
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
            obtain ⟨_, hp, hl⟩ := hctorFields m' hm' k ct hk
            exact ⟨hp.trans hnP0'.symm, hl.trans hmlvl0'.symm⟩)
          hresM hresC_mem hresR hmemNd hret
      have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
      rw [hp₀Eq, hpLarge_ord, hdeltaRbEqE, hdEEq]
    have hpLargeP' : p.large = p₀.large := by
      simp only [p, BlockParts.complete_toBlockShape, hp1Eq, BlockShape.withSorts_large]
    exact ⟨hpLargeP'.trans (hlargeEq.trans hd.symm), hresSortEq⟩
  -- Heap-monotonic `RepList` for `check_originals` and `peers_agree`
  have hrepXsOrig := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
    (tr.ext₈.trans tr.ext₉) hrepXs7
  have hrepXsPeers := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
    (tr.ext₈.trans tr.blockElimTrace.extToPeers) hrepXs7
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  refine ⟨u0, hmatch, hnl32, hpNPP ▸ hnP56, hresSortEq, hisProp, ?_⟩
  intro idx hidx
  have hidxD : idx < (m0 :: dataRest).length := by rw [hpMembersP, List.length_map] at hidx; exact hidx
  have hidxCv : idx < cvTas.length := hcvLen.symm ▸ hidx
  let mem := (m0 :: dataRest)[idx]'hidxD
  let cvTa := cvTas[idx]'hidxCv
  have hmemAt : (m0 :: dataRest)[idx]? = some mem := List.getElem?_eq_getElem hidxD
  have hcvAt : cvTas[idx]? = some cvTa := List.getElem?_eq_getElem hidxCv
  obtain ⟨hidx56, hkeyIdx, hnIdx56, hnc56, hresC_idx, hshape_idx, _⟩ := hmemBds idx hidxD
  obtain ⟨ind, indTyM, xsM, hindJ, hmEq, hreadM, hxsM⟩ := declaredMembers_getElem' hdeclR hmemAt
  have hmsJ : ms[idx]? = some (.indc ind) := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
  have hidxXs : idx < xs.length := by rw [hxsLen]; exact (Array.getElem?_eq_some_iff.mp hmsJ).1
  have hparEq : p.nP = ind.params.toNat := by
    have h1 := (hmemFields mem (List.getElem_mem hidxD)).2.trans hnP0.symm
    rw [hmEq] at h1; exact hpNPP.trans h1.symm
  have hlvlEq : m0.raw.lvls = ind.lvls.toNat := by
    have h1 := (hmemFields mem (List.getElem_mem hidxD)).1.trans hmlvl0.symm
    rw [hmEq] at h1; exact h1.symm
  have hnIdxEq : mem.shape.nIdx = ind.indices.toNat := by rw [hmEq]; rfl
  have hctLenEq : mem.shape.ctors.length = ind.ctors.size := by
    rw [hmEq]
    simp [Member.shape, Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxsM]
  -- Freshness of constructors of `mem` in `env₁`
  have hfreshC : ∀ ct ∈ mem.shape.ctors, env₁.find? ct.1.name = none := by
    intro ct hct
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hfr
    obtain ⟨hkLt, hfrKey', _⟩ := hctorKeyFields idx mem ind k fr hmemAt hmsJ hk
    have hfrKey : fr.cv.name = keyOf t (ctorAddr A idx k) := by
      simpa [hb₀, Core.cprjAddr, Core.projAddr, ctorAddr, constructorProjection] using hfrKey'
    have hfresh0 : cS.env.find? fr.cv.name = none := by
      rw [hfrKey]
      exact hfreshA _ (Or.inr ⟨ms, idx, .indc ind, hmutsR, hmsJ, Or.inr ⟨ind, k, rfl, hkLt, rfl⟩⟩)
    refine fresh_of_consBlockInds_not_mem cvTas 0 hfresh0 ?_
    intro cv hcv heq
    have hcvIn : cv.name ∈ (m0 :: dataRest).map Member.key := by
      rw [← hcvNamesData]; exact List.mem_map_of_mem hcv
    obtain ⟨m', hm', hm'Eq⟩ := List.mem_map.mp hcvIn
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    have hdisj := hblockNd.1.2.2
    have h1 : m'.key ∈ ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) := by
      rw [List.map_map]; exact List.mem_map.mpr ⟨m', hm', rfl⟩
    have h2 : fr.cv.name ∈ (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
        fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
      rw [List.map_map, List.map_map]
      exact List.mem_map.mpr ⟨fr, List.mem_flatMap.mpr ⟨mem, List.getElem_mem hidxD, hfr⟩, rfl⟩
    exact hdisj m'.key h1 fr.cv.name h2 (hm'Eq.trans heq)
  -- `openPisAtFvars p.nP cvTa.type 0` from `hformInd`
  have hTaOpen : ∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest) := by
    have hmsP0 : p₀.members[idx]? = some mem.shape := by
      rw [hpMembers, List.getElem?_map, hmemAt]; rfl
    obtain ⟨_, cvTa', _, hcv', _, _, _, _, bs', hst'⟩ := hformInd idx mem.shape hmsP0
    have hcvEq : cvTa' = cvTa := Option.some.inj (hcv'.symm.trans hcvAt)
    subst hcvEq
    obtain ⟨_, _, _, hstP, _⟩ := stripPis_split p₀.nP mem.shape.nIdx hst'
    have hnpEq' : p.nP = p₀.nP := hpNPP.trans hpNP.symm
    rw [hnpEq']
    obtain ⟨fvs, rest, hop, _⟩ := openPisAtFvars_of_stripPis p₀.nP (d := 0) hstP
    exact ⟨fvs, rest, hop⟩
  -- Pin `check_originals` at `idx`
  obtain ⟨addrO, ptrO, tyO, niO, ncO, ownerO, rCtors, hO_j, hO_j1, hCtors, hCtors',
    csCiO, csCtors, extOrig_j, extOrig_ctors, haRefO, obsCiO, ldIndO, obsCtors, subCiO, subCtors⟩ :=
    check_originals_at xs 0 hrepXsOrig (by simpa using tr.obsOriginals) idx hidxXs
  have hsubCiO : ∀ cl ∈ csCiO, cl ∈ calls :=
    fun cl h => htrace.subFam cl (tr.subOriginals cl (subCiO cl h))
  have hsubCtors : ∀ cl ∈ csCtors, cl ∈ calls :=
    fun cl h => htrace.subFam cl (tr.subOriginals cl (subCtors cl h))
  obtain ⟨_, dataO, cO', _, hhO', hkO', deO', _, _, _, hrawO'⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCiO) haRefO obsCiO
  have haOEq : ixAddr (xs[idx]'hidxXs) = _root_.Address.blake3Pure
      (Ixon.serConstant ⟨.iPrj ⟨idx.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩) := by
    have h0 := congrArg (fun l => l[idx]?) hnamesXs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidxXs, Option.map_some,
      List.getElem?_mapIdx, Array.getElem?_toList, hmsJ, Option.some.injEq] at h0
    simpa [hb₀ByteEq, Core.projAddr, Core.Specs.Callees.memberProjInfo] using h0
  have hprojIdxH : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨idx.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩) := by
    simpa [hb₀ByteEq, Core.Specs.Callees.memberProjInfo] using hprojO idx (.indc ind) hmsJ
  have hsameO := same_bytes_of_noConflict unique (Core.hashed_mono hsubCiO hhO') hprojIdxH (hkO'.trans haOEq)
  subst dataO
  have hprojWfIdx : (⟨.iPrj ⟨idx.toUInt64, ixAddr b₀⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
    ⟨b₀.size_toArray, by change 0 < UInt64.size; decide, by simp,
     by change 0 < UInt64.size; decide, by simp, by change 0 < UInt64.size; decide,
     by simp, Ixon.bindersWireWF_empty⟩
  have hcO'Eq := Except.ok.inj (deO'.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWfIdx))
  subst cO'
  simp only [Ingress.GetCIRawResult] at hrawO'
  obtain ⟨-, payO, cBO, msBO, indBO, vBO, inCallO, keyBO, deBO, _, infoBO, memBO, actBO, repBO⟩ := hrawO'
  have hcBOEq : cBO = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA')
    (Core.hashed_mono hsubCiO inCallO) keyBO deBO
  subst cBO
  have hmsBOEq : msBO = ms := Ixon.ConstantInfo.muts.inj (infoBO.symm.trans hmuts)
  subst msBO
  have hidx64 : idx.toUInt64.toNat = idx := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hidxD hmemLt)
  rw [hidx64, Array.getElem?_toList] at memBO
  have hindBOEq := Ixon.MutConst.indc.inj (Option.some.inj (memBO.symm.trans hmsJ))
  subst indBO
  have hvBOEq := Except.ok.inj (actBO.symm.trans ldIndO)
  subst vBO
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hshapeO, _⟩ := repBO
  have hfsO := (Aiur.Value.construct.inj hshapeO).2.2
  simp only [List.cons.injEq] at hfsO
  obtain ⟨hnlO, _, hnpO, hniO, hncO, _⟩ := hfsO
  -- Pin `peers_agree` at `idx`
  obtain ⟨addrP, ptrP, tyP, npP, niP, ncP, isUP, mblkP, iidxP, rGuards,
    hP_j, hP_j1, hGuards, hGuards', csCiP, csGuards,
    extPeers_j, extP_j1, extP_guards, haRefP, obsCiP, ldIndP, obsGuards, subCiP, subGuards⟩ :=
    peers_agree_at hrepXsPeers tr.blockElimTrace.obsPeers idx hidxXs
  have hsubCiP : ∀ cl ∈ csCiP, cl ∈ calls :=
    fun cl h => htrace.subFam cl (tr.subBlockElim cl (tr.blockElimTrace.subPeers cl (subCiP cl h)))
  have hsubGuards : ∀ cl ∈ csGuards, cl ∈ calls :=
    fun cl h => htrace.subFam cl (tr.subBlockElim cl (tr.blockElimTrace.subPeers cl (subGuards cl h)))
  obtain ⟨_, dataP, cP', _, hhP', hkP', deP', _, _, _, hrawP'⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCiP) haRefP obsCiP
  have hsameP := same_bytes_of_noConflict unique (Core.hashed_mono hsubCiP hhP') hprojIdxH (hkP'.trans haOEq)
  subst dataP
  have hcP'Eq := Except.ok.inj (deP'.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hprojWfIdx))
  subst cP'
  simp only [Ingress.GetCIRawResult] at hrawP'
  obtain ⟨-, payP, cBP, msBP, indBP, vBP, inCallP, keyBP, deBP, _, infoBP, memBP, actBP, repBP⟩ := hrawP'
  have hcBPEq : cBP = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA')
    (Core.hashed_mono hsubCiP inCallP) keyBP deBP
  subst cBP
  have hmsBPEq : msBP = ms := Ixon.ConstantInfo.muts.inj (infoBP.symm.trans hmuts)
  subst msBP
  rw [hidx64, Array.getElem?_toList] at memBP
  have hindBPEq := Ixon.MutConst.indc.inj (Option.some.inj (memBP.symm.trans hmsJ))
  subst indBP
  have hvBPEq := Except.ok.inj (actBP.symm.trans ldIndP)
  subst vBP
  obtain ⟨_, _, _, _, _, _, _, bP, hbpAddr, hbpRef, hshapeP, _⟩ := repBP
  have hfsP := (Aiur.Value.construct.inj hshapeP).2.2
  simp only [List.cons.injEq] at hfsP
  obtain ⟨_, _, hnpP, _, hncP, _, hmblkP, hiidxP⟩ := hfsP
  have hbPEq : bP = b₀ := Decl.ixAddr_inj hbpAddr
  subst bP
  have extToGuards : Heap.Extends tr.blockElimTrace.h₂ hGuards :=
    extPeers_j.trans (extP_j1.trans extP_guards)
  have htmExact : Decl.TmExact cS₁.κ 0 (fun _ => default) hGuards 0 cvTa.type tyP := by
    obtain ⟨_, cC, msC, _, _, _, hhC, hkC, deC, shC, _, _, _, everyC⟩ := hchkOrig
    have hcCEq : cC = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hhC hkC deC
    subst cC
    have hmsCEq : msC = ms := Ixon.ConstantInfo.muts.inj (shC.symm.trans hmuts)
    subst msC
    obtain ⟨declaredJ, _, _, _, hreadJ, hbdJ, hdefJ, _⟩ := (everyC idx ind hmsJ).former ht hS.blobs hbound
    rw [hb₀ByteEq] at hreadJ
    have htyRaw : mem.type = indTyM := by rw [hmEq]; rfl
    have hdeclJEq : declaredJ = mem.type := by
      rw [htyRaw]; exact Except.ok.inj (hreadJ.symm.trans hreadM)
    rw [hdeclJEq] at hbdJ hdefJ
    have hprojM : Hashed calls (Ixon.serConstant (memberProjConst b₀ idx)) := by
      simpa [memberProjConst] using hprojIdxH
    have haM : ixAddr (xs[idx]'hidxXs) = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b₀ idx)) := by
      simpa [memberProjConst] using haOEq
    obtain ⟨tyA', hcan', htm'⟩ := get_ci_iprj_tmExact_canon ht hbound unique hS.blobs hsubCiP
      haRefP obsCiP ldIndP hprojM haM hhO (hb₀ByteEq ▸ hkO) deO hmuts smO hmsJ
      (htyRaw ▸ hreadM) hbdJ hdefJ
    have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
      (hS.recordOf_eq_recordAt _).symm.trans hrecA'
    have hcanCv := hformerAligned c ms hrecAt hmuts idx hidxD hidxCv ind hmsJ
    have htyEq : tyA' = cvTa.type := Option.some.inj (hcan'.symm.trans hcanCv)
    rw [← htyEq]
    exact htm'.mono extP_guards
  refine ⟨mem, cvTa, tr.clean, htrace.ptrBlk, rCtors, hCtors, hCtors', csCtors,
    tr.clean, mblkP, tr.originals, tr.bnl, tyP, tr.blockElimTrace.lvl0, isUP, rGuards,
    hGuards, hGuards', csGuards,
    hmemAt, hcvAt, hidx56, hkeyIdx, hnIdx56, hnc56, hfreshC, hresC_idx, hshape_idx,
    Core.RCRep.mono (ext1_Orig.trans (extOrig_j.trans extOrig_ctors)) hrcClean,
    Bytes.repAddressRef_heapMono₂ addrTy (htrace.locExt.trans (tr.extToOriginals.trans (extOrig_j.trans extOrig_ctors))) (hb₀ByteEq ▸ htrace.ownerRef),
    hsubCtors,
    by simpa only [Nat.zero_add, hnlO, hnpO, hniO, hncO, hparEq, hlvlEq, hnIdxEq, hctLenEq] using obsCtors,
    Core.RCRep.mono (ext1_Peers.trans extToGuards) hrcClean,
    Bytes.repAddressRef_heapMono₂ addrTy extP_guards (hmblkP ▸ hbpRef),
    htmExact,
    KernelLevels.repKLevel_heapMono₂ extToGuards hrepU0,
    hTaOpen,
    hsubGuards,
    by simpa only [hnpP, hncP, hiidxP, hidx64, hparEq, hctLenEq] using obsGuards⟩

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage2_discharge [propext, Classical.choice, Quot.sound]

/-- **Stage 2 `NewLoads` discharge (`hnewLoads₂`)**: applies
`ScopedLiftInstances.newLoads_consBlockCtors`, discharging `htwf`, `hlf₁`, `hallow`, `hext₂`,
`hndC`, `hCtors`, `hmemLt`, `hctorLt`, `hctorAddr`, `hprojCtor`, `hmemInd`, and the first conjunct
of `hreloadCprj` directly from the authenticated gate and Stage 1–2 runs. -/
theorem ordinaryNewLoads2_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hheldC : ∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i j : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.cprjAddr b i j) = some cm →
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, b⟩)
    (hmodeled : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False)
    (hnoProjAllowed : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False)
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) env₁ cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hlf₁ : Core.ScopedLoadFacts (liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)))
    (hunitLike :
      let cS₁ := liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)
      let p := p₀.complete p₁
      ∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
        (a : Bytes.Address) (nl ty u blk : SV) (npF i : F) (b : Bytes.Address)
        (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
        ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
        Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs →
        Bytes.RepAddressRef addrTy h a ap →
        loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h' b blk →
        (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (ixAddr a)) = some (.indInfo cvT caps) →
        Core.FewInductives (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx (ixAddr b) →
        (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvC nPc 0) →
        (∃ cs ∈ ctorsAs, (cvC, 0) ∈ cs) →
        caps.unitlike = true ∧ caps.unitParams = ZMod.val npF ∧
          (reservedBasisNames.contains (keyOf t (ixAddr a)) = false ∨
            (ZMod.val npF = 0 ∧ ∀ us,
              isUnitLikeTy (consBlockCtors p.nP ctorsAs cS₁.env)
                (.const (keyOf t (ixAddr a)) us) = true)))
    (hetaIota :
      let cS₁ := liftScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩)
        (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env)
      let p := p₀.complete p₁
      ∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
        (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
        (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
        ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 →
        Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs1 →
        Bytes.RepAddressRef addrTy h1 pa pp →
        loadValue h2 ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h2 b blk →
        (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (ixAddr pa)) = some (.indInfo cvT caps) →
        (consBlockCtors p.nP ctorsAs cS₁.env).find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvc cnP cnF) →
        (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
          ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧
          Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs3 ∧
          Bytes.RepAddressRef addrTy h3 b bq) →
        (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
          ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧
          Core.Good (liftScopedCtx cS₁ (consBlockCtors p.nP ctorsAs cS₁.env)).toCtx cs5 ∧
          Bytes.RepAddressRef addrTy h5 pa sp) →
        Core.piSortAt (ZMod.val m) (Core.posOf cvT.levelParams cvT.type) = some l →
        (Level.subst (List.range us.length) us l).isNeverZero = true →
        (∃ cs ∈ ctorsAs, (cvc, cnF) ∈ cs) →
        (caps.eta = true ∧
          caps.etaCtor = some (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧
          caps.etaFields = cnF ∧ caps.etaParams = cnP ∧ cnP = ZMod.val m ∧
          cvc.levelParams = cvT.levelParams) ∧
          Core.EtaUseFacts (consBlockCtors p.nP ctorsAs cS₁.env) (keyOf t (ixAddr pa))
            (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF)
    (hctorAligned : CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let cS₁ := liftScopedCtx cS env₁
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    ∀ added : List (ConstantInfo .anon),
      env_ctors = ⟨added ++ env₁.consts⟩ →
      (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
      NewLoads (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩) added := by
  intro cS isRec p env₁ cS₁ env_ctors
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsScoped⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hctorsNames, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨_, _, _, hresM0, hresR0, hresC0, _, _, cvTsS, csS, rsS, nIdxsS, hsplitS,
    hcvTsLenS, hrsLenS, hnIdxsLenS, _, _, hp0MemEq, hp0RecsEq⟩ := hshapeOk
  have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
  have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
  have hcsSEq : csS = Declared.ctors (m0 :: dataRest) := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).1
  have hrsSEq : rsS = es.map Eliminator.split := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).2
  have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hpMembers : p₀.members = (m0 :: dataRest).map Member.shape := by
    obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
    obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
    obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
    have hes0 : es[0]? = some e0 := by cases es with | nil => cases he0Head | cons _ _ => simpa using he0Head
    obtain ⟨m0', _, delta', hcons, hdelta', he0', _, _, _⟩ := readsBlock_unpack hread hrecA' hFamRec'
    have hm0Eq : m0' = m0 := (List.cons.inj hcons).1.symm
    subst m0'
    have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
      intro m hm
      have hcvMem : m.cv ∈ cvTsS := by rw [hcvTsEq]; exact List.mem_map_of_mem hm
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hcvMem
      have hidxP : idx < p₀.members.length := by
        have : p₀.members.length = cvTsS.length := by
          have := hcvTsLenS; unfold BlockShape.k at this; exact this.symm
        omega
      have hmsAt : (p₀.members[idx]'hidxP).cvT = m.cv := by
        have hlenZ : ((cvTsS.zip nIdxsS).zip
            (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length =
            p₀.members.length := by
          simpa [List.length_map] using (congrArg List.length hp0MemEq).symm
        have hgetM := congrArg (fun l => l[idx]?) hp0MemEq
        have hidxZ : idx < ((cvTsS.zip nIdxsS).zip
            (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length :=
          hlenZ ▸ hidxP
        rw [List.getElem?_eq_getElem hidxP, List.getElem?_map, List.getElem?_eq_getElem hidxZ] at hgetM
        simp only [Option.map_some, Option.some.injEq, List.getElem_zip] at hgetM
        exact (congrArg MemberShape.cvT hgetM).trans hget
      have h1 := (hresM0 (p₀.members[idx]'hidxP) (List.getElem_mem hidxP)).2
      rw [hmsAt] at h1; exact h1
    have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
      intro m hm ct hct
      have hsh : blockShape? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀.toBlockShape :=
        blockParts?_inv hparts
      unfold blockShape? at hsh
      rw [Declared.split (m0 :: dataRest) es] at hsh
      cases hm0c : (m0 :: dataRest).map Member.cv with
      | nil => simp at hm0c
      | cons cvT0 cvTs' =>
        rw [hm0c] at hsh
        cases hes' : es.map Eliminator.split with
        | nil => rw [hes'] at hsh; cases hsh
        | cons r0 rs' =>
          rw [hes'] at hsh
          dsimp only at hsh
          cases hmc : blockMemberCounts? m0.raw.params (cvT0 :: cvTs').length
              (Declared.ctors (m0 :: dataRest)).length ((cvT0 :: cvTs').map (·.name))
              (r0 :: rs') 0 (cvT0 :: cvTs') with
          | none => rw [hmc] at hsh; cases hsh
          | some nIdxs =>
            rw [hmc] at hsh; dsimp only at hsh
            split at hsh
            · next hif =>
              simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hif
              have hmemCs : ct.split ∈ Declared.ctors (m0 :: dataRest) := by
                unfold Declared.ctors
                exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩)
              exact (hif.2 ct.split hmemCs).2
            · cases hsh
    have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
      intro e he
      have hrIn : e.split ∈ rsS := by rw [hrsSEq]; exact List.mem_map_of_mem he
      have hrcIn : (⟨e.split.1, e.split.2.2.1, e.split.2.1,
          recTargetOf p₀.memberNames e.split.2.1 e.split.1.type,
          e.split.2.2.2.map RecRule.rhs⟩ : RecShape .anon) ∈ p₀.recs := by
        rw [hp0RecsEq]; exact List.mem_map_of_mem hrIn
      exact hresR0 _ hrcIn
    obtain ⟨p₀_ord, hparts_ord, hmembers_ord, _, _, _⟩ :=
      Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
        (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta')
        rfl hes0 rfl hdelta' (he0' e0 hes0) hends
        (fun m hm => (hmemFields m hm).1.trans hmlvl0.symm)
        (fun m hm ct hct => by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
          obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
          exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩)
        hresM hresC hresR hmemNd hret
    have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
    rw [hp₀Eq]; exact hmembers_ord
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpMembersP : p.members = (m0 :: dataRest).map Member.shape := hp1Members
  have hcvLen : cvTas.length = p.members.length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hpMembersP, ← hpMembers]; exact h1
  have hctorsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hctorsNames
    simp only [List.map_map, Function.comp_def] at h1
    have hfst : (p.members.zip cvTas).map Prod.fst = (m0 :: dataRest).map Member.shape := by
      rw [List.map_fst_zip (by omega)]; exact hpMembersP
    calc ctorsAs.map (·.map (·.1.name))
        = ((p.members.zip cvTas).map Prod.fst).map (fun ms => ms.ctors.map (·.1.name)) := by
          simpa [p, BlockParts.complete_toBlockShape, List.map_map, Function.comp_def] using h1
      _ = (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
          rw [hfst, List.map_map]; rfl
  have hlenCtorsAs : ctorsAs.length = (m0 :: dataRest).length := by
    have h1 := congrArg List.length hctorsMapNames
    simpa using h1
  have hndC : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    rw [hctorsMapNames]
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    have hcn := hblockNd.1.2.1
    rw [← ctor_names_flatMap_eq (m0 :: dataRest)]
    exact hcn
  have hfreshC : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, env₁.find? x.1.name = none :=
    ctorsFresh_of_blockCtorsRunJ hCtors
  have hnonAuxC : ∀ cs ∈ ctorsAs, ∀ x ∈ cs, Decl.NonAuxKey x.1.name := by
    have hblkNA := nonAuxKey_of_readsBlock hread
    intro cs hcs x hx
    have hxMem : x.1.name ∈ ((m0 :: dataRest).map fun m => m.shape.ctors.map (·.1.name)).flatten := by
      rw [← hctorsMapNames]
      exact List.mem_flatten.mpr ⟨cs.map (·.1.name), List.mem_map_of_mem hcs, List.mem_map_of_mem hx⟩
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hxMem
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    obtain ⟨ct, hct, hctName⟩ := List.mem_map.mp hxl
    simp only [Member.shape, List.mem_map] at hct
    obtain ⟨fr, hfr, rfl⟩ := hct
    rw [← hctName]
    exact hblkNA (ConstantInfo.ctorInfo fr.split.1 fr.split.2.1 fr.split.2.2) (by
      unfold Declared.block Declared.ctors
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hfr⟩)))))
  have hext₂ : EnvExt env₁ (consBlockCtors p.nP ctorsAs env₁) :=
    envExt_consBlockCtors ctorsAs hfreshC hnonAuxC hndC
  have hreadCopy := hread
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, _,
    hsrcR, hmutsR, _, horderR, _, _, _, _, _, _, _, _, _, _, hdeclR, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrcR.symm.trans hrecA')
  subst source
  have hctorKeyFields := declared_ctor_cidx_and_fields htrace hrecA hS hbound ht hb₀ hreadCopy hmutsR
  have hctorLenAt : ∀ i (hi : i < ctorsAs.length),
      (ctorsAs[i]'hi).length = ((m0 :: dataRest)[i]'(hlenCtorsAs ▸ hi)).ctors.length := by
    intro i hi
    have hget := congrArg (fun l => l[i]?) hctorsMapNames
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlenCtorsAs ▸ hi), Option.map_some, Option.some.injEq] at hget
    have h1 := congrArg List.length hget
    simpa [Member.shape] using h1
  have hctorAddr : ∀ i (hi : i < ctorsAs.length), ∀ j (hj : j < (ctorsAs[i]'hi).length),
      ((ctorsAs[i]'hi)[j]'hj).1.name = keyOf cS₁.t (Core.cprjAddr (ixAddr b₀) i j) := by
    intro i hi j hj
    have hiD : i < (m0 :: dataRest).length := hlenCtorsAs ▸ hi
    have hjD : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    have hget := congrArg (fun l => l[i]?) hctorsMapNames
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiD,
      Option.map_some, Option.some.injEq] at hget
    have hgetJ := congrArg (fun l => l[j]?) hget
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Member.shape,
      List.getElem?_eq_getElem hjD, Option.map_some, Option.some.injEq] at hgetJ
    obtain ⟨ind, _, xsM, hindJ, hmEq, _, hxsM⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members[i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    obtain ⟨_, hfrKey', _⟩ := hctorKeyFields i ((m0 :: dataRest)[i]'hiD) ind j
      (((m0 :: dataRest)[i]'hiD).ctors[j]'hjD) (List.getElem?_eq_getElem hiD) hmsI
      (List.getElem?_eq_getElem hjD)
    rw [hgetJ]; exact hfrKey'
  have hprojCtor : ∀ i (hi : i < ctorsAs.length), ∀ j, j < (ctorsAs[i]'hi).length →
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS₁.E (Core.cprjAddr (ixAddr b₀) i j) = some cm ∧
        cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, ixAddr b₀⟩ := by
    intro i hi j hj
    have hiD : i < (m0 :: dataRest).length := hlenCtorsAs ▸ hi
    have hjD : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    obtain ⟨ind, _, xsM, hindJ, hmEq, _, hxsM⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members[i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hjLt : j < ind.ctors.size := by
      rw [hmEq] at hjD
      simpa [Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxsM] using hjD
    have hrecC := (hmembersA' members hmutsR i (.indc ind) hmsI).2 ind j rfl hjLt
    refine ⟨constructorProjection (ixAddr b₀) i j, ?_, rfl⟩
    have h1 : Core.cprjAddr (ixAddr b₀) i j = ctorAddr (ixAddr b₀) i j := rfl
    change Ix.Cert.recordAt E₀ (Core.cprjAddr (ixAddr b₀) i j) = _
    rw [h1, ← hS.recordOf_eq_recordAt]
    exact hrecC
  have hmemInd : ∀ i < ctorsAs.length, ∃ cv caps,
      cS₁.env.find? (keyOf cS₁.t (Core.iprjAddr (ixAddr b₀) i)) = some (.indInfo cv caps) := by
    intro i hi
    have hiD : i < (m0 :: dataRest).length := hlenCtorsAs ▸ hi
    have hiCv : i < cvTas.length := by rw [hcvLen, hpMembersP, List.length_map]; exact hiD
    have hcvNamesData : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
      rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
    have hndCv : (cvTas.map (·.name)).Nodup := by rw [hcvNamesData]; exact hmemNd
    obtain ⟨ind, _, _, hindJ, hmEq, _, _⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hnameI : (cvTas[i]'hiCv).name = keyOf t (Core.iprjAddr (ixAddr b₀) i) := by
      have hget := congrArg (fun l => l[i]?) hcvNamesData
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiCv, List.getElem?_eq_getElem hiD,
        Option.map_some, Option.some.injEq] at hget
      rw [hget, hmEq]; simp [Declared.fromRecord, Core.iprjAddr, Core.projAddr, memberAddr, memberProjection]
    refine ⟨cvTas[i]'hiCv, blockCapsAt p₁ i isRec, ?_⟩
    change env₁.find? (keyOf t (Core.iprjAddr (ixAddr b₀) i)) = _
    rw [← hnameI]
    have hfindInd : ∀ (cvs : List (ConstantVal .anon)) (base : Nat) (e : Env .anon),
        (cvs.map (·.name)).Nodup → ∀ k (hk : k < cvs.length),
          (consBlockInds p₁ isRec cvs base e).find? (cvs[k]'hk).name =
            some (.indInfo (cvs[k]'hk) (blockCapsAt p₁ (base + k) isRec)) := by
      intro cvs
      induction cvs with
      | nil => intro _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
      | cons cv0 rest ih =>
        intro base e hnd' k hk
        simp only [List.map_cons, List.nodup_cons] at hnd'
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          unfold consBlockInds
          have hkeep : ∀ (l : List (ConstantVal .anon)) (b : Nat) (e' : Env .anon),
              cv0.name ∉ l.map (·.name) → (consBlockInds p₁ isRec l b e').find? cv0.name = e'.find? cv0.name := by
            intro l
            induction l with
            | nil => intro _ _ _; rfl
            | cons x xs ihx =>
              intro b e' hnot
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              unfold consBlockInds
              rw [ihx (b + 1) _ hnot.2, Env.find?_cons]
              have hne : x.name ≠ cv0.name := Ne.symm hnot.1
              simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]
          rw [hkeep rest (base + 1) _ hnd'.1, Env.find?_cons]
          simp [ConstantInfo.name, ConstantInfo.toConstantVal]
        | succ k' =>
          unfold consBlockInds
          have hih := ih (base + 1) ⟨.indInfo cv0 (blockCapsAt p₁ base isRec) :: e.consts⟩ hnd'.2 k'
            (Nat.lt_of_succ_lt_succ hk)
          simpa [Nat.add_comm, Nat.add_left_comm] using hih
    simpa [env₁] using hfindInd cvTas 0 cS.env hndCv i hiCv
  have hctorCanonFacts : ∀ (i : Nat) (hi : i < ctorsAs.length) (j : Nat) (hj : j < (ctorsAs[i]'hi).length),
      ∃ (ind : Ixon.Inductive) (ct : Ixon.Constructor) (rawTy : Expr .anon),
        members[i]? = some (.indc ind) ∧
        ind.ctors[j]? = some ct ∧
        ct.cidx.toNat = j ∧
        ct.params.toNat = p.nP ∧
        ct.fields.toNat = ((ctorsAs[i]'hi)[j]'hj).2 ∧
        ((ctorsAs[i]'hi)[j]'hj).1.levelParams = List.range ct.lvls.toNat ∧
        (exprReader t (fun x => E₀.blobs.get? x) c id
          (blockSelf t (ixAddr b₀) members)).read ct.typ = .ok rawTy ∧
        rawTy.looseBVarsBounded 0 = true ∧
        rawTy.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
        LoadedReads.canonAnn c (List.range ct.lvls.toNat)
          (((Ingress.mutsRootOffset members.toList i : Nat) : F) + 1 + (j : F))
          ct.typ rawTy = some ((ctorsAs[i]'hi)[j]'hj).1.type := by
    intro i hi j hj
    have hiD : i < (m0 :: dataRest).length := hlenCtorsAs ▸ hi
    have hjD : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    obtain ⟨ind, _, xsM, hindJ, hmEq, _, hxsM⟩ :=
      declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
    have hmsI : members[i]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
    have hjCt : j < ind.ctors.size := by
      rw [hmEq] at hjD
      simpa [Declared.fromRecord, Declared.fieldRows, mapM_option_length' hxsM] using hjD
    let ct := ind.ctors[j]'hjCt
    have hctJ : ind.ctors[j]? = some ct := Array.getElem?_eq_getElem hjCt
    obtain ⟨_, hfrKey', hfrNf⟩ := hctorKeyFields i ((m0 :: dataRest)[i]'hiD) ind j
      (((m0 :: dataRest)[i]'hiD).ctors[j]'hjD) (List.getElem?_eq_getElem hiD) hmsI
      (List.getElem?_eq_getElem hjD)
    obtain ⟨_, hfirst0, _, hctorFields⟩ := readsBlock_member_ctor_fields hreadCopy
    obtain ⟨_, hnP0⟩ := hfirst0 m0 rfl
    obtain ⟨hcidxFr, hparFr, _⟩ := hctorFields _ (List.getElem_mem hiD) j _ (List.getElem?_eq_getElem hjD)
    obtain ⟨y, hy, hwire⟩ := mapM_option_getElem' hxsM (by rw [Array.getElem?_toList]; exact hctJ)
    have hfrY : ((m0 :: dataRest)[i]'hiD).ctors[j]'hjD =
        ⟨keyOf t (ctorAddr (ixAddr b₀) i y.cidx), y⟩ := by
      have hget : ((m0 :: dataRest)[i]'hiD).ctors[j]? =
          some ⟨keyOf t (ctorAddr (ixAddr b₀) i y.cidx), y⟩ := by
        rw [hmEq]; simp [Declared.fromRecord, Declared.fieldRows, List.getElem?_map, hy]
      exact Option.some.inj ((List.getElem?_eq_getElem hjD).symm.trans hget)
    unfold ctorWireAt at hwire
    cases hreadC : (exprReader t (fun x => E₀.blobs.get? x) c id
        (blockSelf t (ixAddr b₀) members)).read ct.typ with
    | error _ => rw [hreadC] at hwire; simp [Except.toOption] at hwire
    | ok rawTy =>
      rw [hreadC] at hwire
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
      have hyEq : y = Ix.Kernel.Reader.ctorRecordOf ct rawTy := hwire.symm
      have hcidxEq : ct.cidx.toNat = j := by
        rw [hfrY, hyEq] at hcidxFr; exact hcidxFr
      have hpNP : p.nP = m0.raw.params := by
        have h1 : p.nP = p₀.nP := by
          simp only [p, BlockParts.complete_nP, hp1Eq, BlockShape.withSorts_nP]
        have h2 : p₀.nP = m0.raw.params := (blockShape?_inv (blockParts?_inv hparts)).1
        exact h1.trans h2
      have hparEq : ct.params.toNat = p.nP := by
        rw [hfrY, hyEq] at hparFr
        exact hparFr.trans (hnP0.symm.trans hpNP.symm)
      have hiZ : i < (p.members.zip cvTas).length := by
        rw [List.length_zip, hcvLen, Nat.min_self, hpMembersP, List.length_map]; exact hiD
      obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
      have hcs'Eq : cs' = ctorsAs[i]'hi := Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hi))
      subst hcs'Eq
      have hjSh : j < ((m0 :: dataRest)[i]'hiD).shape.ctors.length := by simpa [Member.shape] using hjD
      have hmc1 : ((p.members.zip cvTas)[i]'hiZ).1 = ((m0 :: dataRest)[i]'hiD).shape := by
        have h1 : p.members[i]? = some ((m0 :: dataRest)[i]'hiD).shape := by
          rw [hpMembersP, List.getElem?_map, List.getElem?_eq_getElem hiD]; rfl
        simp only [List.getElem_zip]
        exact Option.some.inj ((List.getElem?_eq_getElem (by rw [hpMembersP, List.length_map]; exact hiD)).symm.trans h1)
      have hc0At : ((p.members.zip cvTas)[i]'hiZ).1.ctors[j]? =
          some (((m0 :: dataRest)[i]'hiD).shape.ctors[j]'hjSh) := by
        rw [hmc1]; exact List.getElem?_eq_getElem hjSh
      obtain ⟨hnFEq, _, _, hrun⟩ := hdeclC.2.2 j _ _ hc0At (List.getElem?_eq_getElem hj)
      have hbasic := constantValCheckJ_basic_inv hrun.1
      have hcShapeEq : (((m0 :: dataRest)[i]'hiD).shape.ctors[j]'hjSh) =
          ((((m0 :: dataRest)[i]'hiD).ctors[j]'hjD).cv, (((m0 :: dataRest)[i]'hiD).ctors[j]'hjD).raw.fields) := by
        simp [Member.shape]
      have htySh : (((m0 :: dataRest)[i]'hiD).shape.ctors[j]'hjSh).1.type = rawTy := by
        rw [hcShapeEq, hfrY, hyEq]; rfl
      have hlpsSh : (((m0 :: dataRest)[i]'hiD).shape.ctors[j]'hjSh).1.levelParams =
          List.range ct.lvls.toNat := by
        rw [hcShapeEq, hfrY, hyEq]; rfl
      have hnfEq : ct.fields.toNat = ((ctorsAs[i]'hi)[j]'hj).2 := by
        rw [hnFEq, hcShapeEq, hfrY, hyEq]; rfl
      have hctSc := hctorsScoped ((m0 :: dataRest)[i]'hiD) (List.getElem_mem hiD)
        (((m0 :: dataRest)[i]'hiD).ctors[j]'hjD) (List.getElem_mem hjD)
      have hbdRaw : rawTy.looseBVarsBounded 0 = true := by
        simpa [hfrY, hyEq, Ix.Kernel.Reader.ctorRecordOf] using hctSc.1
      have hdefRaw : rawTy.allLevelParamsDefined (List.range ct.lvls.toNat) = true := by
        simpa [hfrY, hyEq, Ix.Kernel.Reader.ctorRecordOf] using hctSc.2
      have hrecAt : Ix.Cert.recordAt E₀ (ixAddr b₀) = some c :=
        (hS.recordOf_eq_recordAt _).symm.trans hrecA'
      have hcanB := hctorAligned c members hrecAt hmutsR i hiD hi ind hmsI j hjSh hj ct hctJ
      rw [htySh] at hcanB
      refine ⟨ind, ct, rawTy, hmsI, hctJ, hcidxEq, hparEq, hnfEq,
        hbasic.2.1.trans hlpsSh, hreadC, hbdRaw, hdefRaw, canonAnn_of_canonBinderAnn hcanB⟩
  have hreloadCI : ∀ (addr ptr : SV) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (i : Nat) (hi : i < ctorsAs.length) (j : Nat) (hj : j < (ctorsAs[i]'hi).length),
      ObsFn W "Ingress::get_ci" [addr] h ptr h' cs →
      Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs →
      Bytes.RepAddressRef addrTy h a addr →
      ixAddr a = Core.cprjAddr (ixAddr b₀) i j →
      Core.CIPtrRep (keyOf t) h' ptr (.ctorInfo ((ctorsAs[i]'hi)[j]'hj).1 p.nP ((ctorsAs[i]'hi)[j]'hj).2) := by
    intro addr ptr h h' cs a i hi j hj ev good ha haEq
    obtain ⟨ind, ct, rawTy, hmsI, hctJ, hcidxEq, hparEq, hnfEq, hlpsCv, hreadC, hbdC, hdefC, hcanM⟩ :=
      hctorCanonFacts i hi j hj
    have hiD : i < (m0 :: dataRest).length := hlenCtorsAs ▸ hi
    have hjD : j < ((m0 :: dataRest)[i]'hiD).ctors.length := hctorLenAt i hi ▸ hj
    have hi64 : i.toUInt64.toNat = i := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hiD hmemLt)
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_trans hjD (hctorLt _ (List.getElem_mem hiD)))
    have hjCt : j < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hctJ).1
    have hrecC : recordOf E₀ (ixAddr a) = some (constructorProjection (ixAddr b₀) i j) := by
      rw [haEq]
      exact (hmembersA' members hmutsR i (.indc ind) hmsI).2 ind j rfl hjCt
    obtain ⟨_, ty', hcan', _, hrep, _⟩ :=
      LoadedReads.get_ci_cprj_canon ht good.1 good.2 ha ev hrecC rfl hrecA' hmutsR
        (by rw [hi64]; exact hmsI) (by rw [hj64]; exact hctJ) (by rw [hj64]; exact hcidxEq)
        hreadC hbdC hdefC
    rw [hi64, hj64] at hcan'
    have htyEq : ty' = ((ctorsAs[i]'hi)[j]'hj).1.type := Option.some.inj (hcan'.symm.trans hcanM)
    have hnameEq : keyOf t (ixAddr a) = ((ctorsAs[i]'hi)[j]'hj).1.name := by
      rw [haEq]; exact (hctorAddr i hi j hj).symm
    have hcvEq : (⟨keyOf t (ixAddr a), List.range ct.lvls.toNat, ty'⟩ : ConstantVal .anon) =
        ((ctorsAs[i]'hi)[j]'hj).1 := by
      cases hcv : ((ctorsAs[i]'hi)[j]'hj).1 with
      | mk nm lps ty =>
        rw [hcv] at hnameEq hlpsCv htyEq
        dsimp only at hnameEq hlpsCv htyEq
        rw [hnameEq, ← hlpsCv, htyEq]
    have hκEq : Core.keyOf t = keyOf t := funext (LoadedReads.keyOf_eq t)
    simpa only [hcvEq, hparEq, hnfEq, hκEq] using hrep
  have hreloadCprj : ∀ (bp ptr : SV) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (hiLt : ZMod.val i < ctorsAs.length),
      ObsFn W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs →
      Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs →
      Bytes.RepAddressRef addrTy h b bp →
      ixAddr b = ixAddr b₀ →
      (∃ ci₀, Core.CIPtrRep (keyOf cS₁.t) h' ptr ci₀) ∧
      ∀ (hj : ZMod.val j < (ctorsAs[ZMod.val i]'hiLt).length),
        Core.CIPtrRep (keyOf cS₁.t) h' ptr
          (.ctorInfo ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1 p.nP
            ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).2) := by
    intro bp ptr i j h h' cs b hiLt ev good hb hbEq
    refine ⟨?_, ?_⟩
    · have unique : ¬ HashConflict calls := not_hashConflict_of_runStore hS
      have horigRows := originalRows hbound htrace.subFam
        (Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef) htrace.obsFam
      have hchkOrig := OriginalRows.checked hbound horigRows unique
      obtain ⟨bytesA, cA, msA, cleanA, _, _, hashA, keyA, deA, mutsA, _, smallA, _, everyA⟩ := hchkOrig
      have hrecA_tr : recordOf E₀ (ixAddr htrace.b₀) = some c := by rw [htrace.ownerEq]; exact hrecA
      have hcAEq : cA = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecA_tr) hashA keyA deA
      subst cA
      have hmsAEq : msA = members := Ixon.ConstantInfo.muts.inj (mutsA.symm.trans hmutsR)
      subst msA
      have hb₀TrEq : ixAddr htrace.b₀ = ixAddr b₀ := htrace.ownerEq.trans hb₀.symm
      obtain ⟨_, _, _, blkBytes, cb', ms', ind', ct', _, _,
        hhB, haB, hexB, _, hcb', hms', hct', _, _, _⟩ :=
        Ingress.get_ci_cprj_spec good.2 hb ev
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv (hbEq ▸ hrecA')
      have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
      have hcbEq : cb' = c := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
      subst cb'
      have hmsEq : ms' = members := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmutsR)
      subst ms'
      have hiD : ZMod.val i < (m0 :: dataRest).length := hlenCtorsAs ▸ hiLt
      obtain ⟨ind, _, _, hindJ, _, _, _⟩ :=
        declaredMembers_getElem' hdeclR (List.getElem?_eq_getElem hiD)
      have hmsI : members[ZMod.val i]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horderR, List.getElem?_map, hindJ]; rfl
      have hindEq : ind' = ind := by
        have hmsI' : members.toList[ZMod.val i]? = some (.indc ind) := by
          rwa [Array.getElem?_toList]
        exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hmsI'))
      subst ind'
      have hctJ : ind.ctors[ZMod.val j]? = some ct' := by rwa [← Array.getElem?_toList]
      have hchk := everyA (ZMod.val i) ind hmsI
      obtain ⟨_, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, base, child, constructors⟩ := hchk
      have hiLtM : ZMod.val i < members.size := (Array.getElem?_eq_some_iff.mp hmsI).1
      have htr : Traversal calls ind cleanA (.field (ind.indices.toNat : F)) htrace.ptrBlk (ZMod.val i) 0 _ :=
        ⟨_, _, _, child, by simpa using constructors⟩
      obtain ⟨declared, hreadC, hbdC, hdefC, hcidxEq, _⟩ :=
        traversal_ctor_return_and_closed ht hS.blobs hbound unique hashA keyA deA mutsA hmsI
          (by omega) hc hnl hp ind.ctors.size 0 (Nat.zero_add _) base htr (ZMod.val j) (Nat.zero_le _)
          ct' hctJ
      rw [hb₀TrEq, ← hbEq] at hreadC
      obtain ⟨ty', _, _, hrep, _⟩ := LoadedReads.get_ci_cprj_load_canon ht good.1 good.2 hb ev
        (hbEq ▸ hrecA') hmutsR hmsI hctJ hcidxEq hreadC hbdC hdefC
      exact ⟨_, hrep⟩
    · intro hj
      obtain ⟨ind, ct, rawTy, hmsI, hctJ, hcidxEq, hparEq, hnfEq, hlpsCv, hreadC, hbdC, hdefC, hcanM⟩ :=
        hctorCanonFacts (ZMod.val i) hiLt (ZMod.val j) hj
      obtain ⟨ty', hcan', _, hrep, _⟩ := LoadedReads.get_ci_cprj_load_canon ht good.1 good.2 hb ev
        (hbEq ▸ hrecA') hmutsR hmsI hctJ hcidxEq (hbEq ▸ hreadC) hbdC hdefC
      have htyEq : ty' = ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1.type :=
        Option.some.inj (hcan'.symm.trans hcanM)
      have hnameEq : Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)) =
          ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1.name := by
        rw [hbEq]; exact (hctorAddr (ZMod.val i) hiLt (ZMod.val j) hj).symm
      have hcvEq : (⟨Core.keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) (ZMod.val j)),
          List.range ct.lvls.toNat, ty'⟩ : ConstantVal .anon) =
          ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1 := by
        cases hcv : ((ctorsAs[ZMod.val i]'hiLt)[ZMod.val j]'hj).1 with
        | mk nm lps ty =>
          rw [hcv] at hnameEq hlpsCv htyEq
          dsimp only at hnameEq hlpsCv htyEq
          rw [hnameEq, ← hlpsCv, htyEq]
      have hκEq : Core.keyOf t = keyOf cS₁.t := funext (LoadedReads.keyOf_eq t)
      rw [hcvEq, hparEq, hnfEq, hκEq] at hrep
      exact hrep
  exact newLoads_consBlockCtors (p₁ := p.toBlockShape) htwf hlf₁ (fun _ => trivial) hext₂ hndC hCtors
    (hlenCtorsAs ▸ hmemLt)
    (fun cs hcs => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
      rw [hctorLenAt i hi]
      exact hctorLt _ (List.getElem_mem (hlenCtorsAs ▸ hi)))
    hctorAddr hprojCtor hheldC hmemInd
    (fun bp h h' cs b ev good hb hbEq => hmodeled bp h h' cs b ev good.1 good.2 hb hbEq)
    (fun bp h h' cs b i ev _ good hb hbEq hiLt =>
      hnoProjAllowed bp h h' cs b i ev good.1 good.2 hb hbEq (hlenCtorsAs ▸ hiLt))
    hunitLike hetaIota hreloadCI hreloadCprj

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryNewLoads2_discharge [propext, Classical.choice, Quot.sound]

/-- **Stage 3 partial discharge (`hstage3`)**: discharges `AuxClassesTrace` and `hprojUnique` (via
`stage3_aux_and_projUnique`), `∀ x ∈ ctx.params, x.occDeep p.memberNames = false`,
`∀ x ∈ holes, x.occDeep p.memberNames = false` (from `blockNestCtx` + `BlockIndsRunJ` + member
freshness), `LevelParam.nodup c.1.levelParams = true`, and `∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)`
(from `BlockCtorsRunJ`). -/
theorem ordinaryStage3_facts
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (_hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hctx : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find? = .ok (ctx, holes)) :
    let p := p₀.complete p₁
    (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < p₁.memberNames.length →
      Ix.Cert.recordAt E₀ (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
    (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      LevelParam.nodup ct.1.levelParams = true ∧
      ∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
    (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
    (∀ x ∈ holes, x.occDeep p.memberNames = false) := by
  intro p
  obtain ⟨_, _, hmemLt, _, _, _⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  obtain ⟨_, hprojU⟩ := stage3_aux_and_projUnique htrace hS hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, hfreshM⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hcvLen, hmem1Eq, hnP1Eq, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨hctxNames, hctxNP, _, _, _⟩ := blockNestCtx_fields hctx
  have hmemNamesLen : p₁.memberNames.length = (m0 :: dataRest).length := by
    have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
    obtain ⟨_, _, _, _, _, _, _, _, cvTsS, _, _, _, hsplitS, hcvTsLenS, _⟩ := hshapeOk
    have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
    have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
    have h1 : p₁.memberNames.length = p₀.k := by
      simp [BlockShape.memberNames, BlockShape.k, hmem1Eq]
    rw [h1, ← hcvTsLenS, hcvTsEq, List.length_map]
  have hfreshP : ∀ m ∈ p.memberNames, env.find? m = none := by
    intro m hm
    have hm0 : m ∈ p₀.members.map (·.cvT.name) := by
      simpa [p, BlockParts.complete_toBlockShape, BlockShape.memberNames, hmem1Eq] using hm
    rw [← hcvNames] at hm0
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hm0
    exact (hfreshM cv hcv).1
  have hwfCv : ∀ cv ∈ cvTas, cv.type.constsResolve env = true := by
    intro cv hcv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcv
    have hj0 : j < p₀.members.length := by omega
    obtain ⟨_, cv', _, hcv', _, _, _, hcheck, _, _⟩ := hformInd j _ (List.getElem?_eq_getElem hj0)
    have hcvEq : cv' = cvTas[j]'hj := Option.some.inj (hcv'.symm.trans (List.getElem?_eq_getElem hj))
    rw [← hcvEq]
    exact (constantValCheckJ_basic_inv hcheck).2.2.2
  have hparamsRes : ∀ x ∈ ctx.params, x.constsResolve env = true := by
    unfold blockNestCtx at hctx
    cases hcv0 : cvTas.head? with
    | none => simp [hcv0, unwrapOr, bind, Except.bind] at hctx
    | some cv0 =>
      rw [hcv0] at hctx
      simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hctx
      cases hop : openPisAtFvars p.nP cv0.type 0 with
      | none => rw [hop] at hctx; cases hctx
      | some pair =>
        rcases pair with ⟨pvs, rest⟩
        rw [hop] at hctx
        dsimp only at hctx
        cases hnh : nestHoles (p.toBlockShape.nestCtx pvs
            (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find?) with
        | none => rw [hnh] at hctx; cases hctx
        | some hs =>
          rw [hnh] at hctx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hctx
          obtain ⟨rfl, _⟩ := hctx
          intro x hx
          have hcv0Cr : cv0.type.constsResolve env = true := hwfCv cv0 (List.mem_of_head? hcv0)
          exact (openPisAtFvars_constsResolve p.nP hcv0Cr hop).1 x hx
  refine ⟨fun a cm m hm hrec htv hinfo => hprojU a cm m (Nat.lt_trans hm (hmemNamesLen ▸ hmemLt)) hrec htv hinfo,
    ?_, ?_, ?_⟩
  · -- `LevelParam.nodup` and `stripPis ctx.nP` from `hCtors`
    intro cs hcs ct hct
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcs
    have hiP : i < (p.members.zip cvTas).length := by rw [← hCtors.1]; exact hi
    obtain ⟨cs', sortss', hcs', _, hdeclC⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiP)
    have hcsEq : cs' = ctorsAs[i]'hi := Option.some.inj (hcs'.symm.trans (List.getElem?_eq_getElem hi))
    subst hcsEq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hct
    have hjM : j < ((p.members.zip cvTas)[i]'hiP).1.ctors.length := by rw [← hdeclC.1]; exact hj
    obtain ⟨hnF, _, _, hrun⟩ := hdeclC.2.2 j _ _ (List.getElem?_eq_getElem hjM) (List.getElem?_eq_getElem hj)
    refine ⟨(constantValCheckJ_basic_inv hrun.1).2.2.1, ?_⟩
    obtain ⟨cbs, cbody, hst, _⟩ := hrun.2.1
    obtain ⟨bsP, bodyP, _, hstP, _⟩ := stripPis_split p.nP _ hst
    rw [hctxNP]
    exact ⟨bsP, bodyP, hstP⟩
  · -- `ctx.params` `occDeep p.memberNames = false`
    exact fun x hx => occDeep_false_of_constsResolve_fresh hfreshP x (hparamsRes x hx)
  · -- `holes` `occDeep p.memberNames = false`
    unfold blockNestCtx at hctx
    cases hcv0 : cvTas.head? with
    | none => simp [hcv0, unwrapOr, bind, Except.bind] at hctx
    | some cv0 =>
      rw [hcv0] at hctx
      simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hctx
      cases hop : openPisAtFvars p.nP cv0.type 0 with
      | none => rw [hop] at hctx; cases hctx
      | some pair =>
        rcases pair with ⟨pvs, rest⟩
        rw [hop] at hctx
        dsimp only at hctx
        cases hnh : nestHoles (p.toBlockShape.nestCtx pvs
            (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find?) with
        | none => rw [hnh] at hctx; cases hctx
        | some hs =>
          rw [hnh] at hctx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hctx
          obtain ⟨rfl, rfl⟩ := hctx
          intro x hx
          obtain ⟨mm, hmm, rfl⟩ := List.mem_iff_getElem.mp hx
          have hmmLt : mm < (List.range (p.toBlockShape.nestCtx pvs
              (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find?).names.length).length := by
            rw [← mapM_option_length' hnh]; exact hmm
          obtain ⟨y, hy, hstep⟩ := mapM_option_getElem' hnh (List.getElem?_eq_getElem hmmLt)
          have hxy : hs[mm]'hmm = y := Option.some.inj ((List.getElem?_eq_getElem hmm).symm.trans hy)
          rw [hxy]
          have hmmRange : (List.range (p.toBlockShape.nestCtx pvs
              (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find?).names.length)[mm]'hmmLt = mm :=
            List.getElem_range hmmLt
          rw [hmmRange] at hstep
          have hctxFind : ∀ k ci, (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find? k = some ci →
              k ∈ p.memberNames → ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps := by
            intro k ci hfk hkM
            have hmemAll : ∀ (xs : List (ConstantVal .anon)) (bb : Nat) (ee : Env .anon)
                (ci' : ConstantInfo .anon),
                ci' ∈ (consBlockInds p₁ (blockRawRec p₀) xs bb ee).consts →
                (∃ c ∈ xs, ∃ caps, ci' = .indInfo c caps) ∨ ci' ∈ ee.consts := by
              intro xs
              induction xs with
              | nil => intro _ _ _ hci'; exact Or.inr hci'
              | cons a as iha =>
                intro bb ee ci' hci'
                rcases iha (bb + 1) _ ci' hci' with ⟨c, hc, caps, rfl⟩ | hmemE
                · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, caps, rfl⟩
                · rcases List.mem_cons.mp hmemE with rfl | hmemE'
                  · exact Or.inl ⟨a, List.mem_cons_self, _, rfl⟩
                  · exact Or.inr hmemE'
            have hciMem : ci ∈ (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).consts :=
              List.mem_of_find?_eq_some hfk
            rcases hmemAll cvTas 0 env ci hciMem with ⟨cv, hcv, caps, rfl⟩ | hmemE
            · exact ⟨cv, hcv, caps, rfl⟩
            · exfalso
              have hnm : ci.name = k := by
                have h1 := List.find?_some hfk
                exact beq_iff_eq.mp h1
              have hsome : (env.find? k).isSome = true := by
                unfold Env.find?
                exact List.find?_isSome.mpr ⟨ci, hmemE, by simpa using hnm⟩
              rw [hfreshP k hkM] at hsome
              exact absurd hsome (by decide)
          have hmmM : mm < p.memberNames.length := by simpa [BlockShape.nestCtx] using hmmLt
          have hnameMem : p.memberNames.getD mm default ∈ p.memberNames := by
            simp only [List.getD, List.getElem?_eq_getElem hmmM, Option.getD_some]
            exact List.getElem_mem hmmM
          cases hfind : (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env).find? (p.memberNames.getD mm default) with
          | none => simp [BlockShape.nestCtx, List.getD] at hstep hfind; rw [hfind] at hstep; cases hstep
          | some ci =>
            simp only [BlockShape.nestCtx, List.getD] at hstep hfind
            rw [hfind] at hstep
            cases ci with
            | indInfo cv caps =>
              obtain ⟨cv', hcv', caps', hciEq⟩ := hctxFind _ _ hfind hnameMem
              have hcvEq : cv = cv' := (ConstantInfo.indInfo.inj hciEq).1
              have hcvMem : cv ∈ cvTas := hcvEq ▸ hcv'
              cases hinst : instPisWith pvs cv.type with
              | none => simp [hinst] at hstep
              | some t =>
                simp only [hinst, Option.map_some, Option.some.injEq] at hstep
                rw [← hstep]
                have htRes : t.constsResolve env = true :=
                  constsResolve_instPisWith pvs cv.type t hparamsRes (hwfCv cv hcvMem) hinst
                exact occDeep_false_of_constsResolve_fresh hfreshP (.fvar _ t) htRes
            | _ => simp at hstep

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_facts [propext, Classical.choice, Quot.sound]

private theorem envExt_consBlockRecsT
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon} :
    ∀ {m : Nat} (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      {env : Env .anon},
      (∀ o ∈ out, env.find? o.1.name = none) →
      (∀ o ∈ out, Decl.NonAuxKey o.1.name) →
      (out.map (·.1.name)).Nodup →
      EnvExt env (consBlockRecsT f res p m out env)
  | _, [], _, _, _, _ => EnvExt.refl _
  | m, o :: rest, env, hfresh, hna, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have h1 : EnvExt env ⟨.recInfo o.1 (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules f res o.1 (p.majorIdxAt m) (p.rulePrefixAt m) o.2.1 o.2.2) :: env.consts⟩ :=
      ⟨fun {k ci} hf => by
        rw [Env.find?_cons]
        have hne : o.1.name ≠ k := fun h => by
          rw [← h, hfresh o List.mem_cons_self] at hf; cases hf
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne] using hf,
       fun {T _ _} _ => by
        rw [Env.find?_cons]
        have hne : o.1.name ≠ projTableName T := fun h => hna o List.mem_cons_self T .projTable h
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, hne]⟩
    have h2 : EnvExt ⟨.recInfo o.1 (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules f res o.1 (p.majorIdxAt m) (p.rulePrefixAt m) o.2.1 o.2.2) :: env.consts⟩
        (consBlockRecsT f res p (m + 1) rest ⟨.recInfo o.1 (p.majorIdxAt m) (p.rulePrefixAt m)
          (tgtStoredRules f res o.1 (p.majorIdxAt m) (p.rulePrefixAt m) o.2.1 o.2.2) :: env.consts⟩) :=
      envExt_consBlockRecsT rest
        (fun o' ho' => by
          rw [Env.find?_cons]
          have hne : o.1.name ≠ o'.1.name := fun h => hnd.1 (by rw [h]; exact List.mem_map_of_mem ho')
          simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hne] using
            hfresh o' (List.mem_cons_of_mem _ ho'))
        (fun o' ho' => hna o' (List.mem_cons_of_mem _ ho'))
        hnd.2
    exact h1.trans h2

private theorem constsResolve_of_envExt {e₁ e₂ : Env .anon} (hext : EnvExt e₁ e₂) :
    ∀ (e : Expr .anon), e.constsResolve e₁ = true → e.constsResolve e₂ = true
  | .bvar _, h => h
  | .sort _, h => h
  | .lit l, h => by
    have hkey : ∀ k, (e₁.find? k).isSome = true → (e₂.find? k).isSome = true := fun k hk => by
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
      exact Option.isSome_iff_exists.mpr ⟨ci, hext.find hci⟩
    cases l with
    | natVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hkey _ h.1.1, hkey _ h.1.2⟩, hkey _ h.2⟩
    | strVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkey _ h.1.1.1.1.1.1.1.1.1, hkey _ h.1.1.1.1.1.1.1.1.2⟩,
        hkey _ h.1.1.1.1.1.1.1.2⟩, hkey _ h.1.1.1.1.1.1.2⟩,
        hkey _ h.1.1.1.1.1.2⟩, hkey _ h.1.1.1.1.2⟩,
        hkey _ h.1.1.1.2⟩, hkey _ h.1.1.2⟩, hkey _ h.1.2⟩, hkey _ h.2⟩
  | .fvar _ ty, h => constsResolve_of_envExt hext ty h
  | .const k _, h => by
    simp only [Expr.constsResolve, Option.isSome_iff_exists] at h ⊢
    obtain ⟨ci, hci⟩ := h
    exact ⟨ci, hext.find hci⟩
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_envExt hext f h.1, constsResolve_of_envExt hext a h.2⟩
  | .lam t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_envExt hext t h.1, constsResolve_of_envExt hext b h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_envExt hext t h.1, constsResolve_of_envExt hext b h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolve_of_envExt hext t h.1.1, constsResolve_of_envExt hext v h.1.2⟩,
      constsResolve_of_envExt hext b h.2⟩
  | .proj s _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h.1
    exact ⟨Option.isSome_iff_exists.mpr ⟨ci, hext.find hci⟩, constsResolve_of_envExt hext e h.2⟩

private theorem consBlockInds_find?_isSome {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ (cvs : List (ConstantVal .anon)) (i : Nat) (env : Env .anon) (cv : ConstantVal .anon),
      cv ∈ cvs → ((consBlockInds p₁ isRec cvs i env).find? cv.name).isSome = true
  | [], _, _, _, h => nomatch h
  | cv0 :: rest, i, env, cv, h => by
    unfold consBlockInds
    rcases List.mem_cons.mp h with rfl | hmem
    · have hmemIn : ConstantInfo.indInfo cv (blockCapsAt p₁ i isRec) ∈
          (consBlockInds p₁ isRec rest (i + 1)
            ⟨.indInfo cv (blockCapsAt p₁ i isRec) :: env.consts⟩).consts := by
        have hstep : ∀ (l : List (ConstantVal .anon)) (j : Nat) (e : Env .anon)
            (ci : ConstantInfo .anon), ci ∈ e.consts →
            ci ∈ (consBlockInds p₁ isRec l j e).consts := by
          intro l
          induction l with
          | nil => intro _ _ _ hci; exact hci
          | cons x xs ih =>
            intro j e ci hci
            exact ih (j + 1) _ ci (List.mem_cons_of_mem _ hci)
        exact hstep rest (i + 1) _ _ List.mem_cons_self
      unfold Env.find?
      exact List.find?_isSome.mpr ⟨_, hmemIn, by simp [ConstantInfo.name, ConstantInfo.toConstantVal]⟩
    · exact consBlockInds_find?_isSome rest (i + 1) _ cv hmem

/-- **Stage 4 discharge (`hstage4`)**: discharges `p.toBlockShape.recs.length = es.length`,
`delta = 1 → p.toBlockShape.elim = m0.raw.lvls`,
`∀ rcS ∈ p.toBlockShape.recs, rcS.cvR.levelParams = recLps (delta == 1) (List.range m0.raw.lvls)`,
`(p.toBlockShape.recs.map (·.cvR.name)).Nodup`, `hlargeRes`, `Core.RCRep`, per-slot
`ScopedRecSlotFacts` + freshness + `reservedBasisNames = false` + `isProjFnShape = false` +
`hasFvar = false`, `out` freshness & `Decl.NonAuxKey`, `NewRecEnvFacts` via
`ScopedLiftInstances.newRecEnvFacts_consBlockRecsT`, `NewRecLoads` via
`ScopedLiftInstances.newRecLoads_consBlockRecsT`, and all six Stage 5 constructor typing,
`Declared.Returns`, and environment-lookup facts. -/
theorem ordinaryStage4_discharge
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {delta : Nat}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (helim : DeclaredElimination (m0 :: dataRest) es)
    (hdelta : delta ≤ 1)
    (he0 : ∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls))
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ctx : NestCtx .anon} {rd : ClassRead .anon}
    {Ms : List (TargetMajor .anon)}
    {st : NestState .anon}
    {T : OracleTables}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hformerAligned : FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    {cvGs : List (ConstantVal .anon)} {tyAs : List (Expr .anon)}
    {ctors : List (List (ClassCtor .anon))} {formerTysC : List (Expr .anon)}
    {pre : List (Expr .anon × BinderMeta)}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (htyAsLen : (p₀.complete p₁).toBlockShape.recs.length = tyAs.length)
    (hown : ((p₀.complete p₁).toBlockShape.recs.filter
      (fun rcS => decide (rcS.tgt < (p₀.complete p₁).toBlockShape.k))).map (·.tgt) =
      List.range (p₀.complete p₁).toBlockShape.k)
    (hslotRes : let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
      ∀ (rc block recBlock originals flat own family count np bnl off : SV)
        (hStart hEnd : Heap F) (j : Nat) (slotAddr : ByteAddr)
        (rcS : RecShape .anon) (tyA : Expr .anon),
        (p₀.complete p₁).toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd →
          rcS.cvR.levelParams.length < 4294967296 ∧
          rcS.cvR.type.looseBVarsBounded 0 = true ∧
          rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
          (mkRecsOracle annPinR).ann env_ctors 0 rcS.cvR.type = some tyA ∧
          tyA.constsResolve env_ctors = true ∧
          (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (rcS.cvR.levelParams.length : F) ∧
            ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty)
    (hnfs : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      ∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList M.lvls e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
          let absM := targetAbs (p₀.complete p₁).toBlockShape.memberNames
            ((p₀.complete p₁).toBlockShape.lps.map .param)
            (targetHoles (cvTas.map (·.type)) M.pfvs.length)
          let a' := absM (targetCanonParams M.pfvs a)
          let b' := absM (targetCanonParams M.pfvs b)
          a' ≠ b' →
            (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
            (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb))
    (hgen : let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      ∀ Ms' : List (TargetMajor .anon),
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
          cvGs rd.recCls = .ok out)
    (hmajorSlots : let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
      ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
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
              pins.length = entry.2.1.nPc))
    (hesOutLen : es.length = out.length)
    (hout'Len : out'.length = out.length)
    (hnoK : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out[j]? = some g → g.2.1.member.isSome = true →
        ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false)
    (hstoredSlots : let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      ∀ (j : Nat) (e : Eliminator)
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
              auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)) :
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
    ∃ (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F)
      (cvGs' : List (ConstantVal .anon)) (tyAs' : List (Expr .anon))
      (ctors' : List (List (ClassCtor .anon))) (formerTysC' : List (Expr .anon))
      (pre' : List (Expr .anon × BinderMeta))
      (out₀ out₀' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      p.toBlockShape.recs.length = es.length ∧
      p.toBlockShape.recs.length = tyAs'.length ∧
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
        p.toBlockShape.recs[j]? = some rcS → tyAs'[j]? = some tyA →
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
        classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors' ∧
        (rd.slots.filter ClassSlot.isMinor).length = (ctors'.map List.length).sum ∧
        Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC' ∧
        (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC', rd.slots, ctors',
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
          some pre' ∧
        classRecTysOk (oracleOps T) (mkFEnv env_ctors)
          ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC', rd.slots, ctors',
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre'⟩
          p.toBlockShape.k p.toBlockShape.recs
          ((p.toBlockShape.recs.zip tyAs').map fun (rcS, tyA) => { rcS.cvR with type := tyA })
          rd.recCls = .ok cvGs' ∧
        classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
          (classFeR p.toBlockShape Ms' cvGs' rd.recCls (mkFEnv env_ctors))
          ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC', rd.slots, ctors',
            structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre'⟩
          (classRecOf rd.recCls cvGs')
          (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
          cvGs' rd.recCls = .ok out₀) ∧
      (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out₀[j]? = some entry ∨ out₀'[j]? = some entry →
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
      es.length = out₀.length ∧
      out₀'.length = out₀.length ∧
      (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out₀[j]? = some g → g.2.1.member.isSome = true →
        ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false) ∧
      (∀ (j : Nat) (e : Eliminator)
        (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out₀[j]? = some g → out₀'[j]? = some x →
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
      (∀ o ∈ out₀, env_ctors.find? o.1.name = none) ∧
      (∀ o ∈ out₀, Decl.NonAuxKey o.1.name) := by
  intro cS isRec p env₁ env_ctors cS₂
  have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hb₀ ▸ hrecA
  have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hbRec ▸ hFamRec
  have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
    simpa only [hb₀] using hmembersA
  obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsScoped⟩ :=
    readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
  have hblockNd := declaredBlock_names_nodup htwf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
  obtain ⟨hrecNonAux, hrecUnres, hesNd, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, xsRec, hrcStart, hxsRecLen, hslotAt⟩ :=
    stage4_recs_meta_and_slots htrace hFamRec hS hbound htwf hbRec hread
  obtain ⟨_, ⟨s0, ss0, hp1Eq⟩, hcvNames, _⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hcvLen0, hmem1Eq, hnP1Eq, _, hformInd⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨hctorsNames, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
  obtain ⟨_, _, _, hresM0, hresR0, hresC0, _, _, cvTsS, csS, rsS, nIdxsS, hsplitS,
    hcvTsLenS, hrsLenS, hnIdxsLenS, _, _, hp0MemEq, hp0RecsEq⟩ := hshapeOk
  have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
  have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
  have hcsSEq : csS = Declared.ctors (m0 :: dataRest) := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).1
  have hrsSEq : rsS = es.map Eliminator.split := (Prod.mk.inj (Prod.mk.inj hsplitEq).2).2
  have hblkNA := nonAuxKey_of_readsBlock hread
  have hpRecsEq : p.toBlockShape.recs = p₀.recs := by
    simp only [p, BlockParts.complete_toBlockShape, hp1Eq, BlockShape.withSorts_recs]
  have hpLargeEq : p.toBlockShape.large = p₀.large := by
    simp only [p, BlockParts.complete_toBlockShape, hp1Eq, BlockShape.withSorts_large]
  have hpElimEq : p.toBlockShape.elim = p₀.elim := by
    simp only [p, BlockParts.complete_toBlockShape, hp1Eq, BlockShape.withSorts_elim]
  -- Extract helper facts from `hread` before destructuring it
  obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
  obtain ⟨_, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
  obtain ⟨_, _, _, _, _, _, _, hrecNoFv, _⟩ := readsBlock_unpack hread hrecA' hFamRec'
  have hreadCopy := hread
  -- Extract `e.params = recLps (delta == 1) (List.range m0.raw.lvls)` for EVERY `e ∈ es`
  obtain ⟨source, members, first, inds, c', rs', deltaR, _, _, _, _,
    hsrcR, hmutsR, hfirstR, horderR, hrecB, hmutsB, _, honlyR, hdeltaR,
    _, _, _, _, _, hdeclR, hslotsR, _, _, _, _⟩ := hread
  have hc'Eq : c' = crb := Option.some.inj (hrecB.symm.trans hFamRec'.record)
  subst c'
  have hrs'Eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec'.muts)
  subst rs'
  have hinds0 : inds[0]? = some first := by
    rw [← Array.getElem?_toList, horderR, List.getElem?_map] at hfirstR
    obtain ⟨ind, hind, heq⟩ := Option.map_eq_some_iff.mp hfirstR
    cases Ixon.MutConst.indc.inj heq; exact hind
  obtain ⟨_, _, hm0_at, _, _⟩ := hdeclR.atMember hinds0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hm0_at
  have hm0Lvls : m0.raw.lvls = first.lvls.toNat := by rw [hm0_at]; rfl
  have hlenERs : es.length = rs.size := by
    have h1 := atSlots_length' honlyR hslotsR
    simpa [Array.length_toList] using h1
  obtain ⟨mE, uE, deltaE, hmE0, _, hdeltaE, hendsE, hchoiceE, heParamsLenE, _⟩ := helim
  have hmEEq : mE = m0 := (Option.some.inj hmE0).symm
  subst mE
  have hrecParamsAll : ∀ e ∈ es,
      e.params = Ix.Kernel.Reader.recLps (deltaR == 1) (List.range m0.raw.lvls) := by
    intro e he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    have hjR : j < rs.size := hlenERs ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
    have hrat : rs.toList[j]? = some (.recr r) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjR, ← hr]
    obtain ⟨e', he', hrecIn⟩ := hslotsR.2 j r hrat
    have heEq : e = e' := Option.some.inj (hj.symm.trans he')
    subst heEq
    rw [hrecIn.2.2.1, hm0Lvls]; rfl
  have hes0 : es[0]? = some e0 := by
    cases es with
    | nil => cases he0Head
    | cons _ _ => simpa using he0Head
  have he0Mem : e0 ∈ es := List.mem_of_getElem? hes0
  have hdeltaREqE : deltaR = deltaE := by
    have h1 := congrArg List.length (hrecParamsAll e0 he0Mem)
    have h2 := (heParamsLenE e0 he0Mem).1
    have hcasesR : deltaR = 0 ∨ deltaR = 1 := by omega
    have hcasesE : deltaE = 0 ∨ deltaE = 1 := by omega
    rcases hcasesR with rfl | rfl <;> rcases hcasesE with rfl | rfl <;>
      simp [Ix.Kernel.Reader.recLps] at h1 h2 <;> omega
  have hdeltaREq : deltaR = delta := by
    have h1 := congrArg List.length (hrecParamsAll e0 he0Mem)
    have h2 := congrArg List.length (he0 e0 hes0)
    have hcasesR : deltaR = 0 ∨ deltaR = 1 := by omega
    have hcasesD : delta = 0 ∨ delta = 1 := by omega
    rcases hcasesR with rfl | rfl <;> rcases hcasesD with rfl | rfl <;>
      simp [Ix.Kernel.Reader.recLps] at h1 h2 <;> omega
  have hdeltaEqE : delta = deltaE := hdeltaREq.symm.trans hdeltaREqE
  have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
    unfold Declared.block at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal]
      using hblockNd.1.1
  have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
    intro m hm
    have hcvMem : m.cv ∈ cvTsS := by rw [hcvTsEq]; exact List.mem_map_of_mem hm
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hcvMem
    have hidxP : idx < p₀.members.length := by
      have : p₀.members.length = cvTsS.length := by
        have := hcvTsLenS; unfold BlockShape.k at this; exact this.symm
      omega
    have hmsAt : (p₀.members[idx]'hidxP).cvT = m.cv := by
      have hlenZ : ((cvTsS.zip nIdxsS).zip
          (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length =
          p₀.members.length := by
        simpa [List.length_map] using (congrArg List.length hp0MemEq).symm
      have hgetM := congrArg (fun l => l[idx]?) hp0MemEq
      have hidxZ : idx < ((cvTsS.zip nIdxsS).zip
          (blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k (csS.map fun c => (c.1, c.2.2)))).length :=
        hlenZ ▸ hidxP
      rw [List.getElem?_eq_getElem hidxP, List.getElem?_map, List.getElem?_eq_getElem hidxZ] at hgetM
      simp only [Option.map_some, Option.some.injEq, List.getElem_zip] at hgetM
      exact (congrArg MemberShape.cvT hgetM).trans hget
    have h1 := (hresM0 (p₀.members[idx]'hidxP) (List.getElem_mem hidxP)).2
    rw [hmsAt] at h1; exact h1
  have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
    intro m hm ct hct
    have hsh : blockShape? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀.toBlockShape :=
      blockParts?_inv hparts
    unfold blockShape? at hsh
    rw [Declared.split (m0 :: dataRest) es] at hsh
    cases hm0c : (m0 :: dataRest).map Member.cv with
    | nil => simp at hm0c
    | cons cvT0 cvTs' =>
      rw [hm0c] at hsh
      cases hes' : es.map Eliminator.split with
      | nil => rw [hes'] at hsh; cases hsh
      | cons r0 rs' =>
        rw [hes'] at hsh
        dsimp only at hsh
        cases hmc : blockMemberCounts? m0.raw.params (cvT0 :: cvTs').length
            (Declared.ctors (m0 :: dataRest)).length ((cvT0 :: cvTs').map (·.name))
            (r0 :: rs') 0 (cvT0 :: cvTs') with
        | none => rw [hmc] at hsh; cases hsh
        | some nIdxs =>
          rw [hmc] at hsh; dsimp only at hsh
          split at hsh
          · next hif =>
            simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hif
            have hcond4 := hif.2
            have hmemCs : ct.split ∈ Declared.ctors (m0 :: dataRest) := by
              unfold Declared.ctors
              exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩)
            exact (hcond4 ct.split hmemCs).2
          · cases hsh
  have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
    intro e he
    have hrIn : e.split ∈ rsS := by rw [hrsSEq]; exact List.mem_map_of_mem he
    have hrcIn : (⟨e.split.1, e.split.2.2.1, e.split.2.1,
        recTargetOf p₀.memberNames e.split.2.1 e.split.1.type,
        e.split.2.2.2.map RecRule.rhs⟩ : RecShape .anon) ∈ p₀.recs := by
      rw [hp0RecsEq]; exact List.mem_map_of_mem hrIn
    exact hresR0 _ hrcIn
  obtain ⟨p₀_ord, hparts_ord, hpMembers_ord, hpNP_ord, hpLps_ord, hpLarge_ord⟩ :=
    Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
      (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta)
      rfl hes0 rfl hdelta (he0 e0 hes0) hends
      (fun m hm => (hmemFields m hm).1.trans hmlvl0.symm)
      (fun m hm ct hct => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
        obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
        exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩)
      hresM hresC hresR hmemNd hret
  have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
  have hpMembers : p₀.members = (m0 :: dataRest).map Member.shape := hp₀Eq ▸ hpMembers_ord
  have hpNP : p₀.nP = m0.raw.params := hp₀Eq ▸ hpNP_ord
  have hpLps : p₀.lps = List.range m0.raw.lvls := hp₀Eq ▸ hpLps_ord
  have hpLarge : p₀.large = (delta == 1) := hp₀Eq ▸ hpLarge_ord
  -- 1. `p.toBlockShape.recs.length = es.length`
  have hrecsLen : p.toBlockShape.recs.length = es.length := by
    rw [hpRecsEq, hp0RecsEq, hrsSEq, List.length_map, List.length_map]
  -- 2. `delta = 1 → p.toBlockShape.elim = m0.raw.lvls`
  have helimParam : delta = 1 → p.toBlockShape.elim = m0.raw.lvls := by
    intro hd1
    rw [hpElimEq]
    have hsh : blockShape? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀.toBlockShape :=
      blockParts?_inv hparts
    unfold blockShape? at hsh
    rw [Declared.split (m0 :: dataRest) es] at hsh
    cases hesCons : es with
    | nil => simp [hesCons] at hes0
    | cons e0' es' =>
      rw [hesCons] at hes0 hsh
      have he0Eq : e0' = e0 := Option.some.inj hes0
      subst e0'
      simp only [List.map_cons, List.length_cons, List.length_map] at hsh
      cases hmc : blockMemberCounts? m0.raw.params (dataRest.length + 1)
          (Declared.ctors (m0 :: dataRest)).length
          (m0.cv.name :: (dataRest.map Member.cv).map (·.name))
          (e0.split :: es'.map Eliminator.split) 0 (m0.cv :: dataRest.map Member.cv) with
      | none =>
        rw [hmc] at hsh; cases hsh
      | some nIdxs =>
        rw [hmc] at hsh
        dsimp only at hsh
        split at hsh
        · have he0p : e0.split.1.levelParams = m0.raw.lvls :: List.range m0.raw.lvls := by
            have := he0 e0 (hesCons ▸ hes0)
            simp [Eliminator.split, this, hd1, Ix.Kernel.Reader.recLps]
          have hm0p : m0.cv.levelParams = List.range m0.raw.lvls := rfl
          have hfreshN : (List.range m0.raw.lvls).contains m0.raw.lvls = false := by simp
          simp only [he0p, hm0p, BEq.rfl, hfreshN, Bool.not_false, Bool.and_self, ↓reduceIte,
            Option.some.injEq] at hsh
          rw [← hsh]
        · cases hsh
  -- Helper: relate `p.toBlockShape.recs[j]?` to `es[j]?`
  have hrecsAt : ∀ (j : Nat) (rcS : RecShape .anon),
      p.toBlockShape.recs[j]? = some rcS →
      ∃ e : Eliminator, es[j]? = some e ∧ rcS.cvR = e.split.1 := by
    intro j rcS hrcS
    rw [hpRecsEq, hp0RecsEq, hrsSEq, List.getElem?_map, List.getElem?_map] at hrcS
    cases hej : es[j]? with
    | none => rw [hej] at hrcS; cases hrcS
    | some e =>
      rw [hej] at hrcS
      simp only [Option.map_some, Option.some.injEq] at hrcS
      exact ⟨e, rfl, by rw [← hrcS]⟩
  -- 3. `∀ rcS ∈ p.toBlockShape.recs, rcS.cvR.levelParams = recLps (delta == 1) (List.range m0.raw.lvls)`
  have hrecLps : ∀ rcS ∈ p.toBlockShape.recs,
      rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls) := by
    intro rcS hrcS
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hrcS
    obtain ⟨e, hej, hcvEq⟩ := hrecsAt j rcS hj
    rw [hcvEq, ← hdeltaREq]
    exact hrecParamsAll e (List.mem_of_getElem? hej)
  -- 4. `(p.toBlockShape.recs.map (·.cvR.name)).Nodup`
  have hrecNamesEq : p.toBlockShape.recs.map (·.cvR.name) = es.map (·.key) := by
    rw [hpRecsEq, hp0RecsEq, hrsSEq, List.map_map, List.map_map]
    rfl
  have hrecNd : (p.toBlockShape.recs.map (·.cvR.name)).Nodup := by
    rw [hrecNamesEq]; exact hesNd
  -- 5. `hlargeRes`: `p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero`
  have hlargeRes : ∀ m u d, (m0 :: dataRest)[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero := by
    intro m u d hm0 hendM hdEq
    have hmEq : m = m0 := (Option.some.inj hm0).symm
    subst m
    have huEqE : u = uE := endsAt_unique hendM hendsE
    subst u
    obtain ⟨ms0', rest', cvTa0', s0', cvs', hm0Cons, htele0, _, -, rfl, hcvTasEq, -⟩ := hInd
    rw [hpMembers, List.map_cons] at hm0Cons
    have hms0Eq : ms0' = m0.shape := (List.cons.inj hm0Cons).1.symm
    subst ms0'
    have hcv0 : cvTas[0]? = some cvTa0' := by rw [hcvTasEq]; rfl
    have huEq : s0' = uE :=
      blockTeleRunJ_endsAt_sort_of_formerAligned hS hreadCopy hformerAligned hcv0 htele0 (hpNP ▸ hendM)
    have hresEq : p.toBlockShape.resSort = s0' := by
      simp only [p, BlockParts.complete_toBlockShape, BlockShape.withSorts_resSort]
    refine ⟨?_, ?_⟩
    · rw [hpLargeEq, hpLarge, hdeltaEqE, hchoiceE, ← hdEq]
    · rw [hresEq, huEq]
  -- 6. Freshness of every `e ∈ es` in `env_ctors`
  have hmemNamesMap : cvTas.map (·.name) = (m0 :: dataRest).map Member.key := by
    rw [hcvNames]; change p₀.members.map (·.cvT.name) = _; rw [hpMembers, List.map_map]; rfl
  have hp1Members : p₁.members = (m0 :: dataRest).map Member.shape := by
    rw [hp1Eq, BlockShape.withSorts_members]; exact hpMembers
  have hpMembersP : p.members = (m0 :: dataRest).map Member.shape := hp1Members
  have hcvLen : cvTas.length = p.members.length := by
    have h1 := congrArg List.length hcvNames
    simp only [List.length_map] at h1
    rw [hpMembersP, ← hpMembers]; exact h1
  have hctorsMapNames : ctorsAs.map (·.map (·.1.name)) =
      (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
    have h1 := congrArg (List.map (List.map Prod.fst)) hctorsNames
    simp only [List.map_map, Function.comp_def] at h1
    have hfst : (p.members.zip cvTas).map Prod.fst = (m0 :: dataRest).map Member.shape := by
      rw [List.map_fst_zip (by omega)]; exact hpMembersP
    calc ctorsAs.map (·.map (·.1.name))
        = ((p.members.zip cvTas).map Prod.fst).map (fun ms => ms.ctors.map (·.1.name)) := by
          simpa [p, BlockParts.complete_toBlockShape, List.map_map, Function.comp_def] using h1
      _ = (m0 :: dataRest).map (fun m => m.shape.ctors.map (·.1.name)) := by
          rw [hfst, List.map_map]; rfl
  have hfreshEs : ∀ e ∈ es, env_ctors.find? e.key = none := by
    intro e he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    have hjR : j < rs.size := hlenERs ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
    have hrat : rs.toList[j]? = some (.recr r) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjR, ← hr]
    obtain ⟨e', he', hrecIn⟩ := hslotsR.2 j r hrat
    have heEq : e = e' := Option.some.inj (hj.symm.trans he')
    subst heEq
    have hfresh0 : env.find? e.key = none := by
      rw [hrecIn.1, hbRec]
      exact hfreshRb _ (Or.inr ⟨rs, j, .recr r, hFamRec.muts,
        by rwa [← Array.getElem?_toList], Or.inl rfl⟩)
    unfold Declared.block Declared.ctors at hblockNd
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
    have hdisjRec := hblockNd.2.2
    have hrecInBlk : e.key ∈ (es.map fun e => ConstantInfo.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2).map (·.name) := by
      rw [List.map_map]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hfresh1 : env₁.find? e.key = none := by
      refine fresh_of_consBlockInds_not_mem cvTas 0 hfresh0 ?_
      intro cv hcv hEq
      have hcvIn : cv.name ∈ (m0 :: dataRest).map Member.key := by
        rw [← hmemNamesMap]; exact List.mem_map_of_mem hcv
      obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hcvIn
      have h1 : m.key ∈
          ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) ++
          (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
            fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
        apply List.mem_append_left
        rw [List.map_map]
        exact List.mem_map.mpr ⟨m, hm, rfl⟩
      exact hdisjRec m.key h1 e.key hrecInBlk (hmEq.trans hEq)
    refine fresh_of_consBlockCtors_not_mem ctorsAs hfresh1 ?_
    intro cs hcs x hx hEq
    have hxIn : x.1.name ∈ ((m0 :: dataRest).map fun m => m.shape.ctors.map (·.1.name)).flatten := by
      rw [← hctorsMapNames]
      exact List.mem_flatten.mpr ⟨cs.map (·.1.name), List.mem_map_of_mem hcs, List.mem_map_of_mem hx⟩
    have h1 : x.1.name ∈
        ((m0 :: dataRest).map fun x => ConstantInfo.indInfo x.cv {}).map (·.name) ++
        (((m0 :: dataRest).flatMap (·.ctors)).map FieldRow.split |>.map
          fun x => ConstantInfo.ctorInfo x.1 x.2.1 x.2.2).map (·.name) := by
      apply List.mem_append_right
      rw [ctor_names_flatMap_eq (m0 :: dataRest)]
      exact hxIn
    exact hdisjRec x.1.name h1 e.key hrecInBlk hEq
  -- 7. `out` names = `es` keys → freshness and `NonAuxKey`
  have houtMapNames : out.map (·.1.name) = es.map (·.key) := by
    apply List.ext_getElem
    · simp [hesOutLen]
    · intro j hj1 hj2
      simp only [List.length_map] at hj1 hj2
      simp only [List.getElem_map]
      exact (hstoredSlots j (es[j]'hj2) (out[j]'hj1) (out'[j]'(hout'Len.symm ▸ hj1))
        (List.getElem?_eq_getElem hj2) (List.getElem?_eq_getElem hj1)
        (List.getElem?_eq_getElem (hout'Len.symm ▸ hj1))).1.symm
  have houtFresh : ∀ o ∈ out, env_ctors.find? o.1.name = none := by
    intro o ho
    have hname : o.1.name ∈ es.map (·.key) := by
      rw [← houtMapNames]; exact List.mem_map_of_mem ho
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hname
    rw [← heq]; exact hfreshEs e he
  have houtNonAux : ∀ o ∈ out, Decl.NonAuxKey o.1.name := by
    intro o ho
    have hname : o.1.name ∈ es.map (·.key) := by
      rw [← houtMapNames]; exact List.mem_map_of_mem ho
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hname
    rw [← heq]; exact (hrecNonAux e he).1
  have hunres : ∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false := by
    intro rcS hrcS
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hrcS
    obtain ⟨e, hej, hcvEq⟩ := hrecsAt j rcS hj
    rw [hcvEq]
    exact hrecUnres e (List.mem_of_getElem? hej)
  refine ⟨rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, cvGs, tyAs, ctors, formerTysC, pre, out, out',
    hrecsLen, htyAsLen, helimParam, hrecLps, hunres, hown, hrecNd, hlargeRes, hrcStart,
    ?_, hnfs, hgen, hmajorSlots, hesOutLen, hout'Len, hnoK, hstoredSlots,
    houtFresh, houtNonAux⟩
  · -- Per-slot facts
    intro j rcS tyA hrcS htyA
    obtain ⟨e, hej, hcvEq⟩ := hrecsAt j rcS hrcS
    have hjXs : j < xsRec.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hej).1; omega
    let slotAddr := xsRec[j]'hjXs
    have hsc := hslotAt j slotAddr (List.getElem?_eq_getElem hjXs)
    obtain ⟨h1, h3, h4, h5, h6, h7, h8⟩ :=
      hslotRes rc block recBlock originals flat own family count np bnl off
        hStart hEnd j slotAddr rcS tyA hrcS htyA hsc
    refine ⟨slotAddr, h1, ?_, ?_, ?_, h3, ?_, h4, h5, h6, h7, hsc, h8⟩
    · rw [hcvEq]; exact hfreshEs e (List.mem_of_getElem? hej)
    · rw [hcvEq]; exact hresR e (List.mem_of_getElem? hej)
    · rw [hcvEq]; exact (hrecNonAux e (List.mem_of_getElem? hej)).2
    · rw [hcvEq]; exact (hrecNoFv e (List.mem_of_getElem? hej)).1

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_discharge [propext, Classical.choice, Quot.sound]

/-- Residual context and Stage 1–4 hook obligations remaining after discharging:
- `recReads` (`declaredBlock_reads_rec`),
- `hends`, `hret`, `hmemLt`, `hctorLt`, `hrecLt`, `hctorsClosed` (`readsBlock_syntactic_facts`),
- `hAnnPinC`, `hInfPinC`, `hInfSortPinC`, `hSrtPinC`, `hAnnPinR` (`emptyOraclePins_sound`),
- `hstore_env : Ix.Kernel.Open.StoreInv env` (from `Core.ScopedCoreFacts.env.store`),
- `hstage1` (`ordinaryStage1_discharge`),
- `hnewLoads₁` assembly (`ordinaryNewLoads1_discharge` via `newLoads_consBlockInds`),
- `hstage2` bounds / traces / `RepKLevel` / `openPisAtFvars` / sort-witness (`ordinaryStage2_discharge`),
- `hnewLoads₂` assembly (`ordinaryNewLoads2_discharge` via `newLoads_consBlockCtors`),
- `hstage3` `AuxClassesTrace`, `hprojUnique`, `LevelParam.nodup`, `stripPis`, `occDeep` (`ordinaryStage3_facts`),
- `hstage4` metadata / bounds / `Nodup` / `hlargeRes` / `RCRep` / `ScopedRecSlotFacts` / freshness /
  `NewRecEnvFacts` / `NewRecLoads` / Stage 5 constructor typing & return facts (`ordinaryStage4_discharge`). -/
structure OrdinaryStageResidual (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) (lim : Option Nat) : Prop where
  /-- Absence of Blake3 view collisions along `calls`. -/
  noViewCollision : ¬ View.HashedCollision { env := E₀ } [] calls
  /-- Per-step context invariants and remaining narrow Stage 1–4 residual obligations. -/
  atEnv : ∀ (env : Env .anon) (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator) (delta : Nat),
    ixAddr b₀ = A → ixAddr bRec = rb →
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    DeclaredElimination (m0 :: dataRest) es →
    delta ≤ 1 →
    (∀ e0, es[0]? = some e0 →
      e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) →
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    Core.ScopedCoreFacts cS ∧
    -- Shared block-level load invariants for Stage 1 & Stage 2 `NewLoads` lifts
    (∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
      ∀ (i : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.iprjAddr b i) = some cm →
        cm.info = .iPrj ⟨i.toUInt64, b⟩) ∧
    (∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False) ∧
    (∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ →
      ZMod.val i < (m0 :: dataRest).length → False) ∧
    -- Stage 1 `NewLoads` residual (nonrecursive flag)
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
        (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
      let isRec := blockRawRec p₀
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
      OracleSound T_formers →
      BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
      FormerCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) cvTas →
      p₀.members = (m0 :: dataRest).map Member.shape →
      p₀.nP = m0.raw.params →
      ∀ (a : Bytes.Address) (j : Nat), j < cvTas.length →
        ixAddr a = Core.iprjAddr (ixAddr b₀) j →
        Core.NonrecursiveLoad (liftScopedCtx cS env₁) a → isRec = false) ∧
    -- Stage 2 `NewLoads` residual (held cPrj, unit-like, etaIota)
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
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
      CtorCanonAlignedAt E₀ (ixAddr b₀) (m0 :: dataRest) ctorsAs →
      Core.CoreEnvFacts cS₁.toCtx →
      Core.ScopedLoadFacts cS₁ →
      (∀ (b : _root_.Address), Core.HashedBlockAt E₀ b →
        ∀ (i j : Nat) (cm : Ixon.Constant), Ix.Cert.recordAt E₀ (Core.cprjAddr b i j) = some cm →
          cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, b⟩) ∧
      (∀ (ap ptr : SV) (h h' : Heap F) (cs : List (Call F))
        (a : Bytes.Address) (nl ty u blk : SV) (npF i : F) (b : Bytes.Address)
        (cvT : ConstantVal .anon) (caps : IndCaps .anon) (cvC : ConstantVal .anon) (nPc : Nat),
        ObsFn W "Ingress::get_ci" [ap] h ptr h' cs →
        Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs →
        Bytes.RepAddressRef addrTy h a ap →
        loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field npF, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h' b blk →
        env_ctors.find? (keyOf t (ixAddr a)) = some (.indInfo cvT caps) →
        Core.FewInductives (liftScopedCtx cS₁ env_ctors).toCtx (ixAddr b) →
        env_ctors.find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvC nPc 0) →
        (∃ cs' ∈ ctorsAs, (cvC, 0) ∈ cs') →
        caps.unitlike = true ∧ caps.unitParams = ZMod.val npF ∧
          (reservedBasisNames.contains (keyOf t (ixAddr a)) = false ∨
            (ZMod.val npF = 0 ∧ ∀ us,
              isUnitLikeTy env_ctors (.const (keyOf t (ixAddr a)) us) = true))) ∧
      (∀ (pp ptr nl ty u blk : SV) (h1 h2 : Heap F) (cs1 : List (Call F))
        (pa b : Bytes.Address) (i m : F) (cvT cvc : ConstantVal .anon)
        (caps : IndCaps .anon) (cnP cnF : Nat) (us : List KLevel) (l : KLevel),
        ObsFn W "Ingress::get_ci" [pp] h1 ptr h2 cs1 →
        Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs1 →
        Bytes.RepAddressRef addrTy h1 pa pp →
        loadValue h2 ptr = .ok (.construct Core.kciEnum "Induct"
          [nl, ty, .field m, .field 0, .field 1, u, blk, .field i]) →
        Bytes.RepAddressRef addrTy h2 b blk →
        env_ctors.find? (keyOf t (ixAddr pa)) = some (.indInfo cvT caps) →
        env_ctors.find? (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) =
          some (.ctorInfo cvc cnP cnF) →
        (∃ (bq : SV) (h3 h4 : Heap F) (cs3 : List (Call F)),
          ObsFn W "KernelModeled::block_is_multi" [bq] h3 (.field 0) h4 cs3 ∧
          Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs3 ∧
          Bytes.RepAddressRef addrTy h3 b bq) →
        (∃ (sp v : SV) (h5 h6 : Heap F) (cs5 : List (Call F)),
          ObsFn W "KernelWhnf::struct_is_rec" [sp] h5 v h6 cs5 ∧ v ≠ .field 1 ∧
          Core.Good (liftScopedCtx cS₁ env_ctors).toCtx cs5 ∧
          Bytes.RepAddressRef addrTy h5 pa sp) →
        Core.piSortAt (ZMod.val m) (Core.posOf cvT.levelParams cvT.type) = some l →
        (Level.subst (List.range us.length) us l).isNeverZero = true →
        (∃ cs' ∈ ctorsAs, (cvc, cnF) ∈ cs') →
        (caps.eta = true ∧
          caps.etaCtor = some (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) ∧
          caps.etaFields = cnF ∧ caps.etaParams = cnP ∧ cnP = ZMod.val m ∧
          cvc.levelParams = cvT.levelParams) ∧
          Core.EtaUseFacts env_ctors (keyOf t (ixAddr pa))
            (keyOf t (Core.cprjAddr (ixAddr b) (ZMod.val i) 0)) cvT caps cnP cnF)) ∧
    -- Stage 3 residual (`AuxClassesTrace`, `hprojUnique`, `LevelParam.nodup`, `stripPis`, `occDeep` discharged)
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
        (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
        (sortsss : List (List (List Level))) (T_formers : OracleTables),
      let isRec := blockRawRec p₀
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let cS₁ := liftScopedCtx cS env₁
      let T := composeStageOracles cS.env env₁ env_ctors T_formers
        (ordCtorsOracle E₀ A m0 dataRest)
        mkPosOracle (mkRecsOracle (fun _ _ _ => none))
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
          (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
            ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
              ct.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
              (∀ crest, nestRootCanon ctx ct.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
          (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
            ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
              ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
                (∀ h₀, Heap.Extends h h₀ →
                  RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
                (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                  ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                  v₂ ≠ .field 0 →
                  NoLetHeap h₂ wv) ∧
                nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                  (ct.1.type.instantiateLevelParams ct.1.levelParams (ctx.lps.map .param)) = some crest ∧
                (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
                (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
                Core.RCRep cS₁.t cS₁.lim h rc ∧
                Core.TypesRep cS₁.κ Γ h d_circ types ∧
                Core.GhostScoped Γ d_circ ∧
                Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
                PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
                crest.stripPis ct.2 = some (bs, body) ∧
                (∃ h_fv ty_fv, body.getAppFn = .fvar h_fv ty_fv) ∧
                ∀ fuel ks nds cur,
                  FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                    ct.2 0 crest ks nds cur →
                  cur.looseBVarsBounded 0 = true ∧
                  (∀ i < ct.2, ks.getD i .ordinary ≠ .ordinary →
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
                ∀ (i : Nat) (ct : ConstantVal .anon × Nat), cs[i]? = some ct →
                ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                  o.2.allLevelParamsDefined ctx.lps = true ∧
                  ∃ xq : List (Expr .anon) × Expr .anon,
                    openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq ∧
                    ∀ j < ct.2, ∃ fv ty u,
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
                  [] [] s.1.cname s.1.lvls s.1.ds s.2 ty))) ∧
    -- Stage 4 residual (after `ordinaryStage4_discharge`)
    (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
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
        (ordCtorsOracle E₀ A m0 dataRest)
        mkPosOracle (mkRecsOracle (fun _ _ _ => none))
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
      OracleSound T_formers →
      BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
      BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
      blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
      checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
      nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
      Core.CoreEnvFacts cS₂.toCtx →
      Core.ScopedLoadFacts cS₂ →
      ∃ (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
        (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
        (pre : List (Expr .anon × BinderMeta))
        (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
        p.toBlockShape.recs.length = tyAs.length ∧
        ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
          List.range p.toBlockShape.k) ∧
        (∀ (rc block recBlock originals flat own family count np bnl off : SV)
          (hStart hEnd : Heap F) (j : Nat) (slotAddr : ByteAddr)
          (rcS : RecShape .anon) (tyA : Expr .anon),
          p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
          ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j slotAddr hStart hEnd →
            rcS.cvR.levelParams.length < 4294967296 ∧
            rcS.cvR.type.looseBVarsBounded 0 = true ∧
            rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
            (mkRecsOracle (fun _ _ _ => none)).ann env_ctors 0 rcS.cvR.type = some tyA ∧
            tyA.constsResolve env_ctors = true ∧
            (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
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
                auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)))



/-- **Main stage-hook constructor**: discharges `OrdinaryFamilyStageHooks.{u}` from an
authenticated ordinary gate (`OrdinaryGateTrace`, `OrdinaryFamRecRecord`, `RunStore`,
`HashedRecordsStored`, `Bounded`, `t.check`, `t.wf`, `InLogic`, `hmembersA`, `husedRecLogic`,
`hauxTargetAgree`) and `OrdinaryStageResidual`. -/
theorem ordinaryFamilyStageHooks_of_ordinaryGate
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (husedRecLogic : ∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x)
    (hauxTargetAgree : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV)
        (m0 : Member) (dataRest : List Member) (es : List Eliminator)
        (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV)
        (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
      ixAddr b₀ = A → ixAddr bRec = rb →
      Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
      (m0 :: dataRest).length ≤ j →
      rs[j]? = some (.recr r) →
      Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
      entries[j]? = some item →
      Declared.Target calls last item r ip →
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
      majorKey r tyP = some (keyOf t aM) →
      recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
      ip = ipM)
    (hres : OrdinaryStageResidual.{u} calls t envT E₀ A c rb crb lim) :
    OrdinaryFamilyStageHooks.{u} calls t envT E₀ A c rb crb lim where
  recReads := fun b₀ bRec ptrBlk m0 dataRest es hb₀ hbRec hread =>
    declaredBlock_reads_rec htrace hrecA hFamRec hS hcov hbound ht htwf hlogA hmembersA
      husedRecLogic
      (fun j r ip ipM entries last flat delta item tyP aM cM =>
        hauxTargetAgree b₀ bRec ptrBlk m0 dataRest es j r ip ipM entries last flat delta item tyP aM cM hb₀ hbRec hread)
      hb₀ hbRec hread
  atEnv := fun env b₀ bRec ptrBlk m0 dataRest es delta hb₀ hbRec hsubEnv huni hused hfreshA hfreshRb hread helim hdelta he0 => by
    obtain ⟨hends, hret, hmemLt, hctorLt, hrecLt, hctorsScoped⟩ :=
      readsBlock_syntactic_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hread
    obtain ⟨hAnnC, hInfC, hInfSC, hSrtC, hAnnR⟩ := ordOraclePins_sound E₀ A m0 dataRest
    have hstage1 := ordinaryStage1_discharge (delta := delta) htrace hrecA hS hbound ht hfreshA hb₀ hread
    obtain ⟨hcoreFacts, hheld, hmodeled, hnoProjAllowed,
      hnl1Res, hnl2Res, hst3Res, hst4Res⟩ :=
      hres.atEnv env b₀ bRec ptrBlk m0 dataRest es delta hb₀ hbRec hsubEnv huni hused
        hfreshA hfreshRb hread helim hdelta he0
    have hgood : Core.CoreGood (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) calls :=
      Core.CoreGood.unrestricted ⟨hres.noViewCollision, hbound⟩
    refine ⟨canonCtorAnnPin E₀ A (m0 :: dataRest), bestSortInfPin (ordFormerSort m0),
      bestSortSrtPin (ordFormerSort m0), fun _ _ _ => none,
      hcoreFacts.env.store, hcoreFacts.env, hcoreFacts.loads, hgood,
      hends, hret, hmemLt, hctorLt, hrecLt,
      hAnnC, hInfC, hInfSC, hSrtC, hAnnR,
      fun m hm ct hct => (hctorsScoped m hm ct hct).1, hstage1, ?_, ?_, ?_, ?_, ?_⟩
    · -- `hnewLoads₁` via `ordinaryNewLoads1_discharge`
      intro p₀ p₁ cvTas T_formers
      dsimp only
      intro hparts hTf hInd hformerAligned hpMembers hpNP _ _
      have hnonRec :=
        hnl1Res p₀ p₁ cvTas T_formers hparts hTf hInd hformerAligned hpMembers hpNP
      exact ordinaryNewLoads1_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hfreshA hread hcoreFacts.loads hheld hmodeled hnoProjAllowed
        hparts hInd hpMembers hpNP hnonRec hformerAligned
    · -- `hstage2` via `ordinaryStage2_discharge`
      intro p₀ p₁ cvTas T_formers
      dsimp only
      intro hparts _hTf hInd hformerAligned hpMembers hpNP hpLps hpLarge hcvLen _ _
      exact ordinaryStage2_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hfreshA hread helim hdelta he0 hparts hInd hformerAligned
        hpMembers hpNP hpLps hpLarge hcvLen
    · -- `hnewLoads₂` via `ordinaryNewLoads2_discharge`
      intro p₀ p₁ cvTas ctorsAs sortsss T_formers
      dsimp only
      intro hparts hTf hInd hCtors hctorAligned hef₁ hlf₁
      obtain ⟨hheldC, hunitLike, hetaIota⟩ :=
        hnl2Res p₀ p₁ cvTas ctorsAs sortsss T_formers hparts hTf hInd hCtors hctorAligned hef₁ hlf₁
      exact ordinaryNewLoads2_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hread hheldC hmodeled hnoProjAllowed hparts hInd hCtors hlf₁
        hunitLike hetaIota hctorAligned
    · -- `hstage3` via `ordinaryStage3_facts` + narrow Stage 3 residual
      intro p₀ p₁ cvTas ctorsAs sortsss T_formers
      dsimp only
      intro hparts hTf hInd hCtors hef₁ hlf₁
      obtain ⟨rc, block, paramsV, blockLevelV, entries, members, nl, np, hAux, hAux',
        rc0, motiveKeys, nMin, pvs, bodyRec,
        hauxTr, hrecsHead, hrPSub, hopRec, hmotSlots, hminSlots, hrecConcl, hkLe, hmkPrimary,
        hmkAux, hwhnfOcc, hctxAll⟩ :=
        hst3Res p₀ p₁ cvTas ctorsAs sortsss T_formers hparts hTf hInd hCtors hef₁ hlf₁
      refine ⟨rc, block, paramsV, blockLevelV, entries, members, nl, np, hAux, hAux',
        rc0, motiveKeys, nMin, pvs, bodyRec,
        hauxTr, hrecsHead, hrPSub, hopRec, hmotSlots, hminSlots, hrecConcl, hkLe, hmkPrimary,
        hmkAux, hwhnfOcc, ?_, ?_⟩
      · -- `hprojUnique` via `stage3_aux_and_projUnique`
        obtain ⟨_, hprojU⟩ := stage3_aux_and_projUnique htrace hS hread
        have hshapeOk := blockShape?_inv (blockParts?_inv hparts)
        obtain ⟨_, _, _, _, _, _, _, _, cvTsS, _, _, _, hsplitS, hcvTsLenS, _⟩ := hshapeOk
        have hsplitEq := Option.some.inj (hsplitS.symm.trans (Declared.split (m0 :: dataRest) es))
        have hcvTsEq : cvTsS = (m0 :: dataRest).map Member.cv := (Prod.mk.inj hsplitEq).1
        obtain ⟨_, hmem1Eq, _, _, _⟩ := front_blockIndsRunJ_formers hInd
        have hmemNamesLen : p₁.memberNames.length = (m0 :: dataRest).length := by
          have h1 : p₁.memberNames.length = p₀.k := by
            simp [BlockShape.memberNames, BlockShape.k, hmem1Eq]
          rw [h1, ← hcvTsLenS, hcvTsEq, List.length_map]
        exact fun a cm m hm hrec htv hinfo => hprojU a cm m (Nat.lt_trans hm (hmemNamesLen ▸ hmemLt)) hrec htv hinfo
      · intro ctx holes hctx
        obtain ⟨_, hctorsFacts, hparamsOcc, hholesOcc⟩ :=
          ordinaryStage3_facts htrace hrecA hFamRec hS hbound ht hb₀ hbRec hfreshA hread
            hparts hInd hCtors hctx
        obtain ⟨hposAug, hwhnfRel, hckB, hckAnn, hckMaj, hunifOcc, hposFields, hsorts, hcont⟩ :=
          hctxAll ctx holes hctx
        refine ⟨hposAug, hwhnfRel, hckB, hckAnn, hckMaj, ?_, ?_, hsorts, hcont, hparamsOcc, hholesOcc⟩
        · intro cs hcs ct hct
          obtain ⟨e, args, h, h', hu, hpi, hnest⟩ := hunifOcc cs hcs ct hct
          exact ⟨e, args, h, h', hu, hpi, (hctorsFacts cs hcs ct hct).2, hnest⟩
        · intro cs hcs ct hct
          exact ⟨(hctorsFacts cs hcs ct hct).1, hposFields cs hcs ct hct⟩
    · -- `hstage4` via `ordinaryStage4_discharge`
      intro p₀ p₁ cvTas ctorsAs sortsss ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
      dsimp only
      intro hparts hTf hInd hformerAligned hCtors hctx hcls hpos hseeds hef₂ hlf₂
      obtain ⟨cvGs, tyAs, ctors, formerTysC, pre, out, out',
        htyAsLen, hown, hslotRes, hnfs, hgen, hmajorSlots,
        hesOutLen, hout'Len, hnoK, hstoredSlots⟩ :=
        hst4Res p₀ p₁ cvTas ctorsAs sortsss ctx holes rd Ms rootFuel seedFuel outss pos st T_formers
          hparts hTf hInd hCtors hctx hcls hpos hseeds hef₂ hlf₂
      exact ordinaryStage4_discharge htrace hrecA hFamRec hS hbound ht htwf hmembersA
        hb₀ hbRec hfreshRb hread helim hdelta he0 hparts hInd hformerAligned hCtors
        htyAsLen hown hslotRes hnfs hgen hmajorSlots hesOutLen hout'Len hnoK
        hstoredSlots

/-- **End-to-end bridge from `OrdinaryGateTrace` and `OrdinaryStageResidual`**: composes
`ordinaryFamilyStageHooks_of_ordinaryGate` with `uniformFamilyEndToEndBridge_of_ordinaryGate`. -/
theorem uniformFamilyEndToEndBridge_of_stageResidual
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (hgate : OrdinaryGateAt calls t E₀ A rb)
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (husedRecLogic : ∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x)
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hcheckedOrig : ∀ rc blk h owner,
      (⟨"KernelModeled::check_modeled_block", [rc, blk], h⟩ : Call F) ∈ calls →
      AddressRef h owner blk → CheckedOriginals calls owner blk)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hauxTargetAgree : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV)
        (m0 : Member) (dataRest : List Member) (es : List Eliminator)
        (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
        (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV)
        (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
      ixAddr b₀ = A → ixAddr bRec = rb →
      Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
      (m0 :: dataRest).length ≤ j →
      rs[j]? = some (.recr r) →
      Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
      entries[j]? = some item →
      Declared.Target calls last item r ip →
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
      majorKey r tyP = some (keyOf t aM) →
      recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
      ip = ipM)
    (hres : OrdinaryStageResidual.{u} calls t envT E₀ A c rb crb lim) :
    UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb :=
  uniformFamilyEndToEndBridge_of_ordinaryGate hgate hrecA hFamRec hS hbound ht hlogA hmembersA
    hbasis hcheckedOrig hobs
    (ordinaryFamilyStageHooks_of_ordinaryGate htrace hrecA hFamRec hS hcov hbound ht htwf hlogA
      hmembersA husedRecLogic hauxTargetAgree hres)

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilyStageHooks_of_ordinaryGate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyEndToEndBridge_of_stageResidual [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
