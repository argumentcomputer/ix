import IxVM_A_Refinement.Ordinary.OrdinaryComposed
import IxVM_A_Refinement.Ordinary.ScopedLiftInstances
import IxVM_A_Refinement.Ordinary.PosAugWhnf
import IxVM_A_Refinement.Ordinary.RecsGeneratorEq
import IxVM_A_Refinement.Claim.TopProj

/-! # Discharge of `OrdinaryComposed.OrdinaryTypingSteps`

Constructs and discharges the typing-half step obligations (`OrdinaryTypingSteps`) of
`OrdinaryComposed.ordinary_circuitComposed` over the model-free uniform invariant
`UniformEnvInv` (zero channel-7 `.model` companions, zero `adv`, zero `Inner`):

1. **`ordinaryFamGraph_of_ordinaryTop`**: constructs `OrdinaryFamGraph` and a compatible
   re-ranking `rank'` directly from `OrdinaryWalk.OrdinaryTop` + `Typing.TopGraph`,
   classifying each unit in `Top` into a plain unit, a first-time modeled family `(B, rb)`,
   or a twin recursor block `rb'`.
   - Proves `serConstant_rprj_size_lt` and `ordinaryFamRecRecord_of_checkedRecord`
     from `CheckedRecord` + `HashedRecordsStored`.
   - Proves `exists_rank_of_acyclic` (finite topological sort) to satisfy `TopGraph`,
     `famAfter`, `famClosed`, and `twinBlock` simultaneously.
2. **`uniformUnitStep_of_plainKinds`**: lifts `DeclRunJ rulesJ (BlockRouteJ rulesJ env)`,
   `DeclsRunJ rulesJ (BlockRouteJ rulesJ)`, `BlockRouteJ rulesJ`, and `DeclRecTwinRunJ rulesJ`
   through `UniformEnvInv`, and discharges `UniformUnitStep` for all non-modeled walked
   unit kinds (standalone definition, standalone theorem/opaque, definition block,
   standalone recursor, native 1-member inductive block, and other non-modeled blocks).
3. **`uniformFamilyStep_of_ordinaryFamilyStep` & `uniformTwinStep_of_scopedTwinRecSlots`**:
   connects `UniformFamilyStep` to `OrdinaryFamilyStep.ordinaryFamilyStep` (with
   `ScopedLiftInstances`, `PosAugWhnf`, and `RecsGeneratorEq` available for the residual
   stages) and `UniformTwinStep` to `OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots` +
   `OrdinaryTwinStep.uniformInv_of_twinRun`, assembling `ordinaryTypingSteps_of_bridges`. -/

universe u

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx ixAddr)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: `ordinaryFamGraph_of_ordinaryTop` -/

section CodecRPrj

open Ixon.Verify.Codec Ixon.Verify.Codec.ConstantTables Ixon.Verify.Codec.NonrecursiveConstant

private theorem tag0Bytes_size_le9_rprj (v : UInt64) : (tag0Bytes v).size ≤ 9 := by
  unfold tag0Bytes
  rw [tagNBytes_size]
  unfold Ixon.tagNByteWidth
  repeat' split
  all_goals omega

/-- A recursor projection record at a block address serializes to fewer than `2^32` bytes. -/
theorem serConstant_rprj_size_lt (i : UInt64) (b : ByteAddr) :
    (Ixon.serConstant ⟨.rPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩).size <
      4294967296 := by
  have hb : AddressWireWF (Core.ixAddr b) := by
    show (Core.ixAddr b).hash.size = 32
    exact b.size_toArray
  have hcwf : NonrecursiveConstantWireWF ⟨.rPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ :=
    { info := .rPrj hb
      sharingCount := by show (#[] : Array Ixon.Expr).size < UInt64.size; decide
      sharingEntries := by simp
      refsCount := by show (#[] : Array _root_.Address).size < UInt64.size; decide
      refsEntries := by simp
      univsCount := by show (#[] : Array Ixon.Univ).size < UInt64.size; decide
      univsEntries := by simp
      binders := by simp [Ixon.bindersWireWF] }
  have hser : Ixon.serConstant ⟨.rPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ =
      nonrecursiveConstantBytes ⟨.rPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ := by
    unfold Ixon.serConstant
    exact (putConstant_writes_nonrecursive _ hcwf).runPut
  have hbytes : nonrecursiveConstantBytes ⟨.rPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ =
      tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_RPRJ ++
        (tag0Bytes i ++ (Core.ixAddr b).hash) ++
        tag0Bytes 0 ++ ByteArray.empty ++ tag0Bytes 0 ++ ByteArray.empty ++
        tag0Bytes 0 ++ ByteArray.empty ++ bindersBytes #[] := rfl
  rw [hser, hbytes]
  have h1 := tag0Bytes_size_le9_rprj i
  have ht4 : (tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_RPRJ).size = 1 := by decide
  have ht0 : (tag0Bytes 0).size = 1 := by decide
  have hbd0 : (bindersBytes #[]).size = 1 := by decide
  have hh : (Core.ixAddr b).hash.size = 32 := hb
  simp only [ByteArray.size_append, ByteArray.size_empty]
  omega

end CodecRPrj

/-- Every `CheckedRecord` in a collision-free run with `HashedRecordsStored` yields an
`OrdinaryFamRecRecord` with more than one recursor member. -/
theorem ordinaryFamRecRecord_of_checkedRecord {calls : List (Call F)} {E₀ : Ixon.Env}
    {block locator : SV} {recAddr owner : ByteAddr} {after : Heap F} {crb : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hrec : recordOf E₀ (ixAddr recAddr) = some crb)
    (hchk : CheckedRecord calls block locator recAddr owner after)
    (hnoColl : ¬ HashConflict calls) :
    ∃ rs : Array Ixon.MutConst,
      OrdinaryFamRecRecord E₀ (ixAddr recAddr) crb rs ∧ 1 < rs.size := by
  obtain ⟨bytes, c, rs, _, _, _, _, _, _, _, _, _, _,
    hHash, hBlake, hDe, hMuts, hGt1, _, hOnly, _, hSib, _⟩ := hchk
  have hEqC : c = crb := by
    unfold recordOf at hrec
    cases hget : E₀.consts.get? (ixAddr recAddr) with
    | none => rw [hget] at hrec; cases hrec
    | some lc =>
      rw [hget] at hrec
      simp only [Option.bind_some] at hrec
      obtain ⟨hHashLC, hBlakeLC⟩ := hS.loaded.1 (ixAddr recAddr) lc hget
      have hBytesEq : bytes = lc.rawBytes := by
        by_contra hne
        exact hnoColl ⟨bytes, lc.rawBytes, hHash, hHashLC, hne, hBlake.trans hBlakeLC.symm⟩
      rw [← hBytesEq, hDe] at hrec
      exact Option.some.inj hrec
  subst hEqC
  refine ⟨rs, ⟨hrec, hMuts, hOnly, ?_⟩, hGt1⟩
  intro i m hm
  obtain ⟨r, rfl⟩ := hOnly m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, _, hsub, ⟨hHashProj, _⟩, _⟩ := hSib i r hm
  have hHashCalls : Hashed calls (Ixon.serConstant (memberProjection (ixAddr recAddr) i (.recr r))) :=
    Core.hashed_mono hsub hHashProj
  have hProjEq : memberProjection (ixAddr recAddr) i (.recr r) =
      ⟨.rPrj ⟨i.toUInt64, ixAddr recAddr⟩, #[], #[], #[], #[]⟩ := rfl
  have hsz : (Ixon.serConstant (memberProjection (ixAddr recAddr) i (.recr r))).size < 4294967296 := by
    rw [hProjEq]
    exact serConstant_rprj_size_lt i.toUInt64 recAddr
  have hwf : Ixon.Verify.ConstantWireWF (memberProjection (ixAddr recAddr) i (.recr r)) := by
    rw [hProjEq]
    exact Ingress.projConstant_wireWF_rPrj i.toUInt64 recAddr
  have hde : Ixon.deConstantExact (Ixon.serConstant (memberProjection (ixAddr recAddr) i (.recr r))) =
      .ok (memberProjection (ixAddr recAddr) i (.recr r)) :=
    Ixon.Verify.deConstantExact_serConstant _ hwf
  exact Claim.recordOf_of_hashed hcov hHashCalls hsz hde

/-- A non-empty block of inductive types in `E₀`. -/
def OrdinaryIndBlock (E₀ : Ixon.Env) (B : _root_.Address) : Prop :=
  ∃ cb ms, recordOf E₀ B = some cb ∧ cb.info = .muts ms ∧ 0 < ms.size ∧
    ∀ m ∈ ms.toList, ∃ ind, m = Ixon.MutConst.indc ind

/-- A non-empty block of recursors cannot be an inductive block. -/
theorem OrdinaryFamRecRecord.not_indBlock {E₀ : Ixon.Env} {rb : _root_.Address}
    {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hR : OrdinaryFamRecRecord E₀ rb crb rs) (hpos : 0 < rs.size) :
    ¬ OrdinaryIndBlock E₀ rb := by
  rintro ⟨cb, ms, hcb, hms, -, hall⟩
  have e : crb = cb := Option.some.inj (hR.record.symm.trans hcb)
  subst e
  have e' : rs = ms := Ixon.ConstantInfo.muts.inj (hR.muts.symm.trans hms)
  subst e'
  have h0 : rs[0]? = some rs[0] := Array.getElem?_eq_getElem hpos
  have hmem : rs[0] ∈ rs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? h0)
  obtain ⟨ind, h1⟩ := hall _ hmem
  obtain ⟨r, h2⟩ := hR.recs _ hmem
  rw [h1] at h2
  cases h2

private theorem nodup_length_le_of_subset {α : Type _} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha₂ : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih ht hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha₂]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha₂
      omega
    simp only [List.length_cons]
    omega

/-- Finite topological sort: any acyclic relation on a finite node list admits a strictly
order-preserving `Nat`-valued rank function. -/
theorem exists_rank_of_acyclic {α : Type _} [DecidableEq α] (nodes : List α)
    (Edge : α → α → Prop)
    (hclosed : ∀ u v, Edge u v → u ∈ nodes ∧ v ∈ nodes)
    (hacyc : ∀ u, ¬ Relation.TransGen Edge u u) :
    ∃ rank' : α → Nat, ∀ u v, Edge u v → rank' u < rank' v := by
  classical
  let U : List α := nodes.dedup
  have hU_nd : U.Nodup := List.nodup_dedup nodes
  let rank' : α → Nat := fun v =>
    (U.filter (fun w => decide (Relation.TransGen Edge w v))).length
  refine ⟨rank', fun u v huv => ?_⟩
  let lu := U.filter (fun w => decide (Relation.TransGen Edge w u))
  let lv := U.filter (fun w => decide (Relation.TransGen Edge w v))
  have hsub : ∀ w ∈ lu, w ∈ lv := by
    intro w hw
    rw [List.mem_filter] at hw ⊢
    exact ⟨hw.1, decide_eq_true (Relation.TransGen.tail (of_decide_eq_true hw.2) huv)⟩
  have huIn : u ∈ lv := by
    rw [List.mem_filter]
    exact ⟨List.mem_dedup.mpr (hclosed u v huv).1, decide_eq_true (Relation.TransGen.single huv)⟩
  have huNotIn : u ∉ lu := by
    intro hu
    rw [List.mem_filter] at hu
    exact hacyc u (of_decide_eq_true hu.2)
  have hnd : (u :: lu).Nodup := List.nodup_cons.mpr ⟨huNotIn, hU_nd.filter _⟩
  have hsub' : ∀ w ∈ (u :: lu), w ∈ lv := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact huIn
    · exact hsub w hw'
  have hle : (u :: lu).length ≤ lv.length := nodup_length_le_of_subset hnd hsub'
  simpa [rank', lu, lv] using hle

/-- An observed `KernelModeled::check_modeled_block` call in `OrdinaryTop` associating block `B`
with its family recursor record `rb` and its checked references. -/
def ModeledCallAt (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (B rb : _root_.Address) : Prop :=
  ∃ (rc block locator : SV) (h mid after : Heap F) (recAddr owner : ByteAddr) (c : Ixon.Constant),
    Claim.RCLimRep t b lim h rc ∧
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
    ixAddr owner = B ∧ ixAddr recAddr = rb ∧
    CheckedRecord calls block locator recAddr owner after ∧
    recordOf E₀ rb = some c ∧
    ∀ x, UsedRef E₀ rb x →
      Claim.RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
      (Covered t x ∨ NeedOk E₀ x) ∧
      ∃ child, recordOf E₀ x = some child ∧
        (LocalMember child B ∨ Covered t x ∨ Top x)

/-- Whether `B` is a first-time modeled inductive block unit in `OrdinaryTop`. -/
def IsModeledUnit (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (B : _root_.Address) : Prop :=
  Top B ∧ OrdinaryIndBlock E₀ B ∧
  (∃ cb, recordOf E₀ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t envT x) ∧
  (∃ rb, ModeledCallAt calls b t E₀ lim Top B rb)

/-- Canonical `fam` assignment from `OrdinaryTop`: each first-time modeled inductive block
unit `B` claims the family recursor block `rb` returned by its `check_modeled_block` call. -/
noncomputable def ordinaryFam (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (B : _root_.Address) : Option _root_.Address := by
  classical
  exact if h : IsModeledUnit calls b t envT E₀ lim Top B
    then some (Classical.choose h.2.2.2)
    else none

/-- Canonical `twin` assignment from a twin relation `IsTwinOf B rb'`: any top-walked,
unclaimed non-empty recursor block `rb'` related to `B` by `IsTwinOf` is a twin of `B`. -/
noncomputable def ordinaryTwin (E₀ : Ixon.Env) (Top : _root_.Address → Prop)
    (fam : _root_.Address → Option _root_.Address)
    (IsTwinOf : _root_.Address → _root_.Address → Prop)
    (rb' : _root_.Address) : Option _root_.Address := by
  classical
  exact if h : Top rb' ∧ Unclaimed fam rb' ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      (∃ B, IsTwinOf B rb')
    then some (Classical.choose h.2.2.2)
    else none

/-- The finite dependency edge relation over `Top` whose topological sort satisfies
`TopGraph`, `famAfter`, `famClosed`, and `twinBlock` simultaneously. -/
def OrdinaryRankEdge (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (Top : _root_.Address → Prop) (fam twin : _root_.Address → Option _root_.Address)
    (u v : _root_.Address) : Prop :=
  (Top v ∧ Top u ∧ UsedRef E₀ v u ∧ ¬ Covered t u) ∨
  (Top v ∧ ∃ c, recordOf E₀ v = some c ∧ IsProj c ∧ Ix.Cert.ownerOf v c = u) ∨
  (fam u = some v ∧ Top v) ∨
  (twin v = some u ∧ ∃ rb, fam u = some rb) ∨
  (∃ rb x, fam v = some rb ∧ UsedRef E₀ rb x ∧ NeedOk E₀ x ∧
    ¬ StoredAt t envT x ∧ ¬ Covered t x ∧
    Top u ∧ Unclaimed fam u ∧ OrdinaryOwns E₀ fam u x ∧ u ≠ v)

/-- Narrow graph-construction hypotheses for `ordinaryFamGraph_of_ordinaryTop`, isolating
collision-freeness, family-record injectivity, freshness against `envT`, canonicality of
`LocalMember` projections, twin pairing, and acyclicity of `OrdinaryRankEdge`. -/
structure OrdinaryFamBridge (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (IsTwinOf : _root_.Address → _root_.Address → Prop) : Prop where
  noColl : ¬ HashConflict calls
  famInj : ∀ B B' rb x crb,
    ordinaryFam calls b t envT E₀ lim Top B = some rb →
    ordinaryFam calls b t envT E₀ lim Top B' = some rb →
    recordOf E₀ rb = some crb → ConstAddrOf rb crb x → B = B'
  famFresh : ∀ B rb crb x,
    ordinaryFam calls b t envT E₀ lim Top B = some rb →
    recordOf E₀ rb = some crb → ConstAddrOf rb crb x → ¬ StoredAt t envT x
  localCanonical : ∀ B rb x child,
    ordinaryFam calls b t envT E₀ lim Top B = some rb →
    UsedRef E₀ rb x → NeedOk E₀ x →
    recordOf E₀ x = some child → LocalMember child B →
    ∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x
  acyclic : ∀ u, ¬ Relation.TransGen
    (OrdinaryRankEdge t envT E₀ Top
      (ordinaryFam calls b t envT E₀ lim Top)
      (ordinaryTwin E₀ Top (ordinaryFam calls b t envT E₀ lim Top) IsTwinOf)) u u

private theorem recordOf_mem_keys {E₀ : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf E₀ a = some c) : a ∈ E₀.consts.toList.map (·.1) := by
  unfold recordOf at h
  cases hl : E₀.consts.get? a with
  | none => rw [hl] at h; cases h
  | some lc =>
    have hmem : (a, lc) ∈ E₀.consts.toList := by
      refine Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_
      rw [← Std.HashMap.get?_eq_getElem?]
      exact hl
    exact List.mem_map.mpr ⟨(a, lc), hmem, rfl⟩

/-- **Constructs `OrdinaryFamGraph` and a compatible re-ranking `rank'` directly from
`OrdinaryTop` + `TopGraph` + `OrdinaryFamBridge`** (zero `adv`, zero `Inner`). -/
theorem ordinaryFamGraph_of_ordinaryTop
    {calls : List (Call F)} {b : _root_.Address} {t : RoleTable} {seeds : List _root_.Address}
    {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {envT : Env .anon} {IsTwinOf : _root_.Address → _root_.Address → Prop}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hB : OrdinaryFamBridge calls b t envT E₀ lim Top IsTwinOf) :
    let fam := ordinaryFam calls b t envT E₀ lim Top
    let twin := ordinaryTwin E₀ Top fam IsTwinOf
    ∃ rank' : _root_.Address → Nat,
      TopGraph t E₀ seeds Top rank' ∧
      OrdinaryFamGraph t envT E₀ Top rank' fam twin := by
  classical
  let fam := ordinaryFam calls b t envT E₀ lim Top
  let twin := ordinaryTwin E₀ Top fam IsTwinOf
  have hfam_spec : ∀ B rb, fam B = some rb →
      IsModeledUnit calls b t envT E₀ lim Top B ∧ ModeledCallAt calls b t E₀ lim Top B rb := by
    intro B rb hfb
    dsimp only [fam, ordinaryFam] at hfb
    split at hfb
    · next hM =>
      have heq : Classical.choose hM.2.2.2 = rb := Option.some.inj hfb
      rw [← heq]
      exact ⟨hM, Classical.choose_spec hM.2.2.2⟩
    · cases hfb
  have hfamRec : ∀ B rb, fam B = some rb →
      ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs ∧ 1 < rs.size := by
    intro B rb hfb
    obtain ⟨_, rc, block, locator, h, mid, after, recAddr, owner, c,
      _, _, _, _, _, _, hrecEq, hchk, hrecC, _⟩ := hfam_spec B rb hfb
    rw [← hrecEq] at hrecC ⊢
    obtain ⟨rs, hR, hGt1⟩ :=
      ordinaryFamRecRecord_of_checkedRecord hOrd.1.runStore hOrd.1.hashedStored hrecC hchk hB.noColl
    exact ⟨c, rs, hR, hGt1⟩
  have hfamUnclaimed : ∀ B rb, fam B = some rb → Unclaimed fam B := by
    intro B rb hfb B' hfb'
    have hind : OrdinaryIndBlock E₀ B := (hfam_spec B rb hfb).1.2.1
    obtain ⟨crb', rs', hR', hGt1⟩ := hfamRec B' B hfb'
    exact hR'.not_indBlock (by omega) hind
  have htwin_spec : ∀ rb' B, twin rb' = some B →
      Top rb' ∧ Unclaimed fam rb' ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      IsTwinOf B rb' := by
    intro rb' B htw
    dsimp only [twin, ordinaryTwin] at htw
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
  have hTopMem : ∀ a, Top a → a ∈ E₀.consts.toList.map (·.1) := by
    intro a ha
    obtain ⟨c, hc⟩ := hG.record a ha
    exact recordOf_mem_keys hc
  have hEdgeClosed : ∀ u v, OrdinaryRankEdge t envT E₀ Top fam twin u v →
      u ∈ E₀.consts.toList.map (·.1) ∧ v ∈ E₀.consts.toList.map (·.1) := by
    intro u v he
    rcases he with ⟨hv, hu, _, _⟩ | ⟨hv, c, hc, hp, rfl⟩ | ⟨hfu, hv⟩ | ⟨htw, rb, hfu⟩ |
        ⟨rb, x, hfv, _, _, _, _, hu, _, _, _⟩
    · exact ⟨hTopMem u hu, hTopMem v hv⟩
    · exact ⟨hTopMem _ (hG.owner v c hv hc hp).1, hTopMem v hv⟩
    · exact ⟨hTopMem u (hfam_spec u v hfu).1.1, hTopMem v hv⟩
    · exact ⟨hTopMem u (hfam_spec u rb hfu).1.1, hTopMem v (htwin_spec v u htw).1⟩
    · exact ⟨hTopMem u hu, hTopMem v (hfam_spec v rb hfv).1.1⟩
  obtain ⟨rank', hrank⟩ :=
    exists_rank_of_acyclic (E₀.consts.toList.map (·.1))
      (OrdinaryRankEdge t envT E₀ Top fam twin) hEdgeClosed hB.acyclic
  refine ⟨rank', ?_, ?_⟩
  · -- `TopGraph t E₀ seeds Top rank'`
    exact
      { seedsTop := hG.seedsTop
        record := hG.record
        closed := fun a x hT hused => by
          by_cases hcov : Covered t x
          · exact Or.inr hcov
          · rcases hG.closed a x hT hused with ⟨hTx, _⟩ | hcov'
            · exact Or.inl ⟨hTx, hrank x a (Or.inl ⟨hT, hTx, hused, hcov⟩)⟩
            · exact Or.inr hcov'
        owner := fun a c hT hc hp =>
          ⟨(hG.owner a c hT hc hp).1, hrank _ a (Or.inr (Or.inl ⟨hT, c, hc, hp, rfl⟩))⟩
        members := hG.members
        projMember := hG.projMember
        standing := hG.standing
        seedLogic := hG.seedLogic }
  · -- `OrdinaryFamGraph t envT E₀ Top rank' fam twin`
    refine
      { famBlock := fun B rb hfb => (hfam_spec B rb hfb).1.1
        famUnit := fun B rb hfb => ⟨hfamUnclaimed B rb hfb, (hfam_spec B rb hfb).1.2.2.1⟩
        famRecord := fun B rb hfb => by
          obtain ⟨crb, rs, hR, _⟩ := hfamRec B rb hfb
          exact ⟨crb, rs, hR⟩
        famAfter := fun B rb hfb hTopRb =>
          hrank B rb (Or.inr (Or.inr (Or.inl ⟨hfb, hTopRb⟩)))
        famInj := fun B B' rb x crb hfb hfb' hcrb hx =>
          hB.famInj B B' rb x crb hfb hfb' hcrb hx
        famFresh := fun B rb crb x hfb hcrb hx =>
          hB.famFresh B rb crb x hfb hcrb hx
        famClosed := fun B rb x hfb hused hok => by
          by_cases hst : StoredAt t envT x
          · exact Or.inl hst
          · by_cases hcov : Covered t x
            · exact Or.inr (Or.inl hcov)
            · obtain ⟨_, rc, block, locator, h, mid, after, recAddr, owner, c,
                _, _, _, _, _, _, _, _, _, hrefs⟩ := hfam_spec B rb hfb
              obtain ⟨_, _, _, child, hchild, hcase⟩ := hrefs x hused
              rcases hcase with hloc | hcov' | hTopX
              · exact Or.inr (Or.inr (Or.inl (hB.localCanonical B rb x child hfb hused hok hchild hloc)))
              · exact Or.inr (Or.inl hcov')
              · have ⟨cx, hcx, hnb, _, _⟩ := hok
                have hEqCx : child = cx := Option.some.inj (hchild.symm.trans hcx)
                subst hEqCx
                rcases kind_cases child with hsa | hpr | hbl
                · -- Standalone `x` with `Top x`
                  have hUnclX : Unclaimed fam x := by
                    intro B' hfb'
                    obtain ⟨crb', rs', hR', _⟩ := hfamRec B' x hfb'
                    have e : crb' = child := Option.some.inj (hR'.record.symm.trans hchild)
                    rw [← e] at hsa
                    exact standalone_not_block hsa ⟨rs', hR'.muts⟩
                  have hneXB : x ≠ B := by
                    intro hEq
                    subst hEq
                    obtain ⟨cb, ms, hcb, hms, _, _⟩ := (hfam_spec x rb hfb).1.2.1
                    have e : child = cb := Option.some.inj (hchild.symm.trans hcb)
                    rw [e] at hsa
                    exact standalone_not_block hsa ⟨ms, hms⟩
                  have hOwnX : OrdinaryOwns E₀ fam x x := ⟨child, hchild, Or.inl (Or.inl ⟨rfl, hsa⟩)⟩
                  have hEdge : OrdinaryRankEdge t envT E₀ Top fam twin x B :=
                    Or.inr (Or.inr (Or.inr (Or.inr ⟨rb, x, hfb, hused, hok, hst, hcov, hTopX, hUnclX, hOwnX, hneXB⟩)))
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hTopX, hUnclX, hrank x B hEdge, hOwnX⟩)))
                · -- Projection `x` of owner `D₀ = ownerOf x child`
                  set D₀ := Ix.Cert.ownerOf x child
                  have hTopD₀ : Top D₀ := (hG.owner x child hTopX hchild hpr).1
                  obtain ⟨cd, hcd, hconst⟩ := hG.projMember x child hTopX hchild hpr
                  change recordOf E₀ D₀ = some cd at hcd
                  change ConstAddrOf D₀ cd x at hconst
                  by_cases hDB : D₀ = B
                  · rw [hDB] at hcd hconst
                    exact Or.inr (Or.inr (Or.inl ⟨cd, hcd, hconst⟩))
                  · by_cases hDrb : D₀ = rb
                    · rw [hDrb] at hcd hconst
                      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cd, hcd, hconst⟩)))
                    · by_cases hClaimed : ∃ B', fam B' = some D₀
                      · obtain ⟨B', hfb'⟩ := hClaimed
                        have hneB'B : B' ≠ B := by
                          intro hEq
                          subst hEq
                          have hEqRb : D₀ = rb := Option.some.inj (hfb'.symm.trans hfb)
                          exact hDrb hEqRb
                        have hTopB' : Top B' := (hfam_spec B' D₀ hfb').1.1
                        have hUnclB' : Unclaimed fam B' := hfamUnclaimed B' D₀ hfb'
                        obtain ⟨cB', hcB', _⟩ := (hfam_spec B' D₀ hfb').1.2.2.1
                        have hOwnB' : OrdinaryOwns E₀ fam B' x :=
                          ⟨cB', hcB', Or.inr ⟨D₀, cd, hfb', hcd, hconst⟩⟩
                        have hEdge : OrdinaryRankEdge t envT E₀ Top fam twin B' B :=
                          Or.inr (Or.inr (Or.inr (Or.inr ⟨rb, x, hfb, hused, hok, hst, hcov, hTopB', hUnclB', hOwnB', hneB'B⟩)))
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨B', hTopB', hUnclB', hrank B' B hEdge, hOwnB'⟩)))
                      · have hUnclD₀ : Unclaimed fam D₀ := fun B' hfb' => hClaimed ⟨B', hfb'⟩
                        have hOwnD₀ : OrdinaryOwns E₀ fam D₀ x := ⟨cd, hcd, Or.inl hconst⟩
                        have hEdge : OrdinaryRankEdge t envT E₀ Top fam twin D₀ B :=
                          Or.inr (Or.inr (Or.inr (Or.inr ⟨rb, x, hfb, hused, hok, hst, hcov, hTopD₀, hUnclD₀, hOwnD₀, hDB⟩)))
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨D₀, hTopD₀, hUnclD₀, hrank D₀ B hEdge, hOwnD₀⟩)))
                · exact (hnb hbl).elim
        twinBlock := fun rb' B htw => by
          cases hfb : fam B with
          | none => exact Or.inr hfb
          | some rb =>
            have hUncl := (htwin_spec rb' B htw).2.1
            have hne : rb' ≠ rb := fun hEq => hUncl B (hEq ▸ hfb)
            have hEdge : OrdinaryRankEdge t envT E₀ Top fam twin B rb' :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨htw, rb, hfb⟩)))
            exact Or.inl ⟨rb, hfb, hne, hrank B rb' hEdge⟩
        twinWalked := fun rb' B htw =>
          ⟨(htwin_spec rb' B htw).1, (htwin_spec rb' B htw).2.1, htwinFamNone rb' B htw⟩
        twinRecord := fun rb' B htw => (htwin_spec rb' B htw).2.2.1 }

/-! ## Section 2: `UniformEnvInv` lifting & `uniformUnitStep_of_plainKinds` -/

private theorem nodup_append_of_fresh {env : Env .anon} {new : List (ConstantInfo .anon)}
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

private theorem clean_append_of_new {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hclean : Decl.Uniform.Clean env)
    (hnew : ∀ ci ∈ new, isModelAux ci = false) :
    Decl.Uniform.Clean ⟨new ++ env.consts⟩ := by
  intro ci hci
  rcases List.mem_append.mp hci with h1 | h2
  · exact hnew ci h1
  · exact hclean ci h2

/-- Lifts a single plain declaration step `DeclRunJ rulesJ (BlockRouteJ rulesJ env)` through
`UniformEnvInv`. -/
theorem uniformEnvInv_of_plainStep {t : RoleTable} {env : Env .anon}
    {new : List (ConstantInfo .anon)} {d : Declaration .anon}
    (hinv : UniformEnvInv.{u} t env)
    (hnames : Decl.DeclNonAux d)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d ⟨new ++ env.consts⟩)
    (hndNew : (new.map (·.name)).Nodup)
    (hfreshNew : ∀ ci ∈ new, env.find? ci.name = none)
    (hcleanNew : ∀ ci ∈ new, isModelAux ci = false) :
    UniformEnvInv.{u} t ⟨new ++ env.consts⟩ :=
  let ⟨Reg, hReg, hComp⟩ := hinv.reg
  { reg := ⟨Reg, fun V _ => (hReg V).step hnames hrun, hComp.of_declRunJ hrun⟩
    storeInv := hinv.storeInv.step hnames hrun
    clean := clean_append_of_new hinv.clean hcleanNew
    nodup := nodup_append_of_fresh hndNew hinv.nodup hfreshNew
    tableWf := hinv.tableWf
    etaExtra := hinv.etaExtra.of_declRunJ hrun
    auxSynced := auxRootSynced_of_declRunJ hinv.auxSynced hnames hrun
    lvClauses :=
      ⟨Ix.Kernel.Model.thmLevels_declRunJU hinv.lvClauses.1 hrun,
       storeArR_declRunJU hinv.storeInv.store hinv.lvClauses.2 hrun⟩ }

/-- Lifts a multi-declaration fold `DeclsRunJ rulesJ (BlockRouteJ rulesJ)` (e.g. a definition
block) through `UniformEnvInv`. -/
theorem uniformEnvInv_of_declsRun {t : RoleTable} {env : Env .anon}
    {new : List (ConstantInfo .anon)} {ds : List (Declaration .anon)}
    (hinv : UniformEnvInv.{u} t env)
    (hnames : ∀ d ∈ ds, Decl.DeclNonAux d)
    (hrun : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨new ++ env.consts⟩)
    (hndNew : (new.map (·.name)).Nodup)
    (hfreshNew : ∀ ci ∈ new, env.find? ci.name = none)
    (hcleanNew : ∀ ci ∈ new, isModelAux ci = false) :
    UniformEnvInv.{u} t ⟨new ++ env.consts⟩ :=
  let ⟨Reg, hReg, hComp⟩ := hinv.reg
  { reg := ⟨Reg, fun V _ => (hReg V).fold hnames hrun, hComp.of_declsRunJ hrun⟩
    storeInv := hinv.storeInv.fold hnames hrun
    clean := clean_append_of_new hinv.clean hcleanNew
    nodup := nodup_append_of_fresh hndNew hinv.nodup hfreshNew
    tableWf := hinv.tableWf
    etaExtra := hinv.etaExtra.of_declsRunJ hrun
    auxSynced := auxRootSynced_of_declsRunJ hinv.auxSynced hnames hrun
    lvClauses :=
      ⟨Ix.Kernel.Model.thmLevels_declsRunJU hrun hinv.lvClauses.1,
       storeArR_declsRunJU hrun hinv.storeInv.store hinv.lvClauses.2⟩ }

/-- Lifts a `BlockRouteJ rulesJ` installation (native or modeled block) through
`UniformEnvInv`. -/
theorem uniformEnvInv_of_blockRoute {t : RoleTable} {env : Env .anon}
    {block new : List (ConstantInfo .anon)} {nP : Nat}
    (hinv : UniformEnvInv.{u} t env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hunpin : basisPinHit block = none)
    (hroute : BlockRouteJ rulesJ env block nP ⟨new ++ env.consts⟩)
    (hndNew : (new.map (·.name)).Nodup)
    (hfreshNew : ∀ ci ∈ new, env.find? ci.name = none) :
    UniformEnvInv.{u} t ⟨new ++ env.consts⟩ :=
  let ⟨Reg, hReg, hComp⟩ := hinv.reg
  { reg := ⟨Reg, fun V _ => (hReg V).install hnames hunpin hroute, hComp.of_blockRouteJ hroute⟩
    storeInv := hinv.storeInv.install hnames hunpin hroute
    clean := hinv.clean.install hnames hroute
    nodup := nodup_append_of_fresh hndNew hinv.nodup hfreshNew
    tableWf := hinv.tableWf
    etaExtra := hinv.etaExtra.of_blockRouteJ hroute
    auxSynced := auxRootSynced_of_blockRouteJ hinv.auxSynced hnames hroute
    lvClauses :=
      ⟨thmLevels_blockRouteJ hinv.lvClauses.1 hroute,
       storeArR_blockRouteJ hinv.storeInv.store hinv.lvClauses.2 hroute⟩ }

/-- Lifts a `DeclRecTwinRunJ rulesJ` twin recursor step through `UniformEnvInv`. -/
theorem uniformEnvInv_of_twinRun {t : RoleTable} {env : Env .anon}
    {block new : List (ConstantInfo .anon)}
    (hinv : UniformEnvInv.{u} t env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hstep : DeclRecTwinRunJ rulesJ env block ⟨new ++ env.consts⟩)
    (hndNew : (new.map (·.name)).Nodup)
    (hfreshNew : ∀ ci ∈ new, env.find? ci.name = none) :
    UniformEnvInv.{u} t ⟨new ++ env.consts⟩ :=
  let ⟨Reg, hReg, hComp⟩ := hinv.reg
  { reg := ⟨Reg, fun V _ => (hReg V).installTwin hnames hstep, hComp.of_declRecTwinRunJ hstep⟩
    storeInv := hinv.storeInv.installTwin hnames hstep
    clean := hinv.clean.installTwin hnames hstep
    nodup := nodup_append_of_fresh hndNew hinv.nodup hfreshNew
    tableWf := hinv.tableWf
    etaExtra := hinv.etaExtra.of_declRecTwinRunJ hstep
    auxSynced := auxRootSynced_of_declRecTwinRunJ hinv.auxSynced hnames hstep
    lvClauses :=
      ⟨thmLevels_twinRunJ hinv.lvClauses.1 hstep, storeArR_twinRunJ hinv.lvClauses.2 hstep⟩ }

/-- Transfers `DeclRunJ rulesJ R₁` to `DeclRunJ rulesJ R₂` for any non-inductive declaration
(definitions, theorems, opaques, axioms, basis, quotients). -/
theorem declRunJ_route_transfer {env env₂ : Env .anon} {d : Declaration .anon}
    {R₁ R₂ : List (ConstantInfo .anon) → Nat → Env .anon → Prop}
    (hnotInd : ∀ blk nP, d ≠ .indDecl blk nP)
    (h : DeclRunJ rulesJ R₁ env d env₂) :
    DeclRunJ rulesJ R₂ env d env₂ := by
  cases d with
  | indDecl blk nP => exact (hnotInd blk nP rfl).elim
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h

private theorem isModelAux_false_of_keyOf {t : RoleTable} {a : _root_.Address}
    {ci : ConstantInfo .anon} (h : ci.name = keyOf t a) : isModelAux ci = false := by
  unfold isModelAux
  rw [h]
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> rfl

/-- Discharges `UniformUnitStep` for any standalone unit (`c.info = .defn d` or
`c.info = .recr rc`) from a single plain `DeclRunJ rulesJ (BlockRouteJ rulesJ env)` step. -/
theorem uniformUnitStep_of_singleDecl {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant}
    (hsa : Standalone c)
    (hstep : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (d : Declaration .anon),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Decl.DeclNonAux d ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d ⟨cn :: env.consts⟩) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  have hown : ConstAddrOf A c A := Or.inl ⟨rfl, hsa⟩
  have hfreshA : env.find? (keyOf t A) = none := hfresh A hown
  obtain ⟨cn, ci₀, d, hname, hreads, hst, hnonAux, hrun⟩ :=
    hstep env hext hinv hrefs hfreshA
  have hinv' : UniformEnvInv.{u} t ⟨[cn] ++ env.consts⟩ :=
    uniformEnvInv_of_plainStep hinv hnonAux hrun (List.nodup_singleton _)
      (fun ci hci => by rw [List.mem_singleton.mp hci, hname]; exact hfreshA)
      (fun ci hci => by rw [List.mem_singleton.mp hci]; exact isModelAux_false_of_keyOf hname)
  refine ⟨[cn], List.nodup_singleton _,
    fun ci hci => by rw [List.mem_singleton.mp hci, hname]; exact hfreshA,
    hinv', ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
    · exact ⟨cn, List.mem_singleton_self _, ci₀, hname, hreads, hst⟩
    · exact (standalone_not_block hsa ⟨ms, hms⟩).elim
  · intro ci hci
    rw [List.mem_singleton.mp hci]
    exact Or.inl ⟨A, hown, hname⟩

/-- Discharges `UniformUnitStep` for a definition block (`c.info = .muts ms ∧ DefnBlock ms`)
by folding member-by-member `DeclRunJ` steps into `DeclsRunJ` through `UniformEnvInv`. -/
theorem uniformUnitStep_of_defnBlock {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hmuts : c.info = .muts ms)
    (hdefs : ∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d)
    (hfold : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (new : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (∀ d ∈ ds, Decl.DeclNonAux d) ∧
        DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨new ++ env.consts⟩ ∧
        (∀ i m, ms[i]? = some m →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t (memberAddr A i m) ∧
            Reads t E₀ (memberAddr A i m) ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, ∃ i m, ms[i]? = some m ∧ ci.name = keyOf t (memberAddr A i m))) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  obtain ⟨new, ds, hndNew, hfreshNew, hnonAux, hrun, hdone, hnamed⟩ :=
    hfold env hext hinv hrefs hfresh
  have hcleanNew : ∀ ci ∈ new, isModelAux ci = false := by
    intro ci hci
    obtain ⟨i, m, _, hname⟩ := hnamed ci hci
    exact isModelAux_false_of_keyOf hname
  refine ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_declsRun hinv hnonAux hrun hndNew hfreshNew hcleanNew, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨_, hsa⟩ | ⟨ms', i, m, hms', hm', hx'⟩
    · exact (standalone_not_block hsa ⟨ms, hmuts⟩).elim
    · have hEqMs : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hms')
      subst hEqMs
      rcases hx' with rfl | ⟨ind, _, hind, _, _⟩
      · exact hdone i m hm'
      · obtain ⟨d, hd⟩ := hdefs i m hm'
        rw [hd] at hind
        cases hind
  · intro ci hci
    obtain ⟨i, m, hm, hname⟩ := hnamed ci hci
    exact Or.inl ⟨memberAddr A i m, Or.inr ⟨ms, i, m, hmuts, hm, Or.inl rfl⟩, hname⟩

/-- Discharges `UniformUnitStep` for a standalone recursor (`c.info = .recr rc`) from a
standalone late recursor installation (`DeclNativeRecLateRunJ rulesJ`). -/
theorem uniformUnitStep_of_standaloneRecursor {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rc : Ixon.Recursor}
    (hinfo : c.info = .recr rc)
    (hstep : ∀ (env : Env .anon) (Reg : NativeFam .anon → Prop),
      (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      UniformEnvInvReg.{u} t Reg env →
      NativeCapsRegComplete env Reg →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (nfam : NativeFam .anon)
        (cvR : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Reg nfam ∧
        ArRes env nfam.cvTa.type ∧
        nfam.cvS.levelParams = nfam.p.cvT.levelParams ∧
        Decl.NonAuxKey cvR.name ∧
        DeclNativeRecLateRunJ rulesJ env nfam cvR mI rP rules ⟨cn :: env.consts⟩) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  have hsa : Standalone c := Or.inr (Or.inl ⟨rc, hinfo⟩)
  have hown : ConstAddrOf A c A := Or.inl ⟨rfl, hsa⟩
  have hfreshA : env.find? (keyOf t A) = none := hfresh A hown
  obtain ⟨Reg, hReg, hComp⟩ := hinv.reg
  let hinvReg : UniformEnvInvReg.{u} t Reg env :=
    ⟨hReg, hinv.storeInv, hinv.clean, hinv.nodup, hinv.tableWf, hinv.etaExtra,
      hinv.auxSynced, hinv.lvClauses⟩
  obtain ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hst, hfamReg, htty, hlps, hnaR, hrun⟩ :=
    hstep env Reg hext hinvReg hComp hrefs hfreshA
  have hinvReg' : UniformEnvInvReg.{u} t Reg ⟨[cn] ++ env.consts⟩ :=
    uniformEnvInvReg_of_nativeRecLate hinvReg hfamReg htty hlps hnaR hrun
  have hinv' : UniformEnvInv.{u} t ⟨[cn] ++ env.consts⟩ :=
    UniformEnvInv.ofReg hinvReg' (hComp.of_nativeRecLate hrun)
  refine ⟨[cn], List.nodup_singleton _,
    fun ci hci => by rw [List.mem_singleton.mp hci, hname]; exact hfreshA,
    hinv', ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
    · exact ⟨cn, List.mem_singleton_self _, ci₀, hname, hreads, hst⟩
    · exact (standalone_not_block hsa ⟨ms, hms⟩).elim
  · intro ci hci
    rw [List.mem_singleton.mp hci]
    exact Or.inl ⟨A, hown, hname⟩

/-- Whether the reading of a 1-member inductive's type is a syntactic telescope into a sort. -/
def IsFormerTelescope (t : RoleTable) (E₀ : Ixon.Env) (A : _root_.Address)
    (c : Ixon.Constant) (ind : Ixon.Inductive) : Prop :=
  ∃ ty₀ bs s,
    (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t A #[.indc ind])).read ind.typ = .ok ty₀ ∧
    ty₀.piBinders = (bs, .sort s)

/-- Discharges `UniformUnitStep` for a 1-member telescope-former native inductive block
(`c.info = .muts #[.indc ind]`) via Route 1 (`DeclNativeBlockNoRecRunJ rulesJ`). -/
theorem uniformUnitStep_of_nativeBlockTele {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    (_hmuts : c.info = .muts #[.indc ind])
    (hblock : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  obtain ⟨blk, new, nP, nIdx, p₀, hdp, hnames, hndNew, hfreshNew, hrun, hreads, hciNames⟩ :=
    hblock env hext hinv hrefs hfresh
  exact ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_nativeBlockNoRec hinv hdp hnames hrun, hreads, hciNames⟩

/-- Discharges `UniformUnitStep` for a 1-member alias-former native inductive block
(`c.info = .muts #[.indc ind]`), dispatching to Route 1 (`DeclNativeBlockNoRecRunJ rulesJ`)
when canonical annotation zeta-erases the former to a syntactic telescope, or to Route 2
(`DeclNativeNoRecRunJ rulesJ` with `¬ HasInstSort`) for a true alias former. -/
theorem uniformUnitStep_of_nativeBlockAlias {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    (_hmuts : c.info = .muts #[.indc ind])
    (hblock : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∨
          (DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
            ∀ cv caps, (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name =
              some (.indInfo cv caps) → ¬ cv.HasInstSort)) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  obtain ⟨blk, new, nP, nIdx, p₀, hdp, hnames, hndNew, hfreshNew, hrun, hreads, hciNames⟩ :=
    hblock env hext hinv hrefs hfresh
  rcases hrun with htele | ⟨halias, hns⟩
  · exact ⟨new, hndNew, hfreshNew,
      uniformEnvInv_of_nativeBlockNoRec hinv hdp hnames htele, hreads, hciNames⟩
  · exact ⟨new, hndNew, hfreshNew,
      uniformEnvInv_of_nativeNoRecAlias hinv hdp hnames halias hns, hreads, hciNames⟩

/-- Discharges `UniformUnitStep` for a native 1-member inductive block
(`c.info = .muts #[.indc ind]`) from a `BlockRouteJ rulesJ` installation. -/
theorem uniformUnitStep_of_nativeBlock {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    (_hmuts : c.info = .muts #[.indc ind])
    (hblock : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP : Nat),
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        basisPinHit blk = none ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        BlockRouteJ rulesJ env blk nP ⟨new ++ env.consts⟩ ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  obtain ⟨blk, new, nP, hnames, hunpin, hndNew, hfreshNew, hroute, hreads, hciNames⟩ :=
    hblock env hext hinv hrefs hfresh
  exact ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_blockRoute hinv hnames hunpin hroute hndNew hfreshNew, hreads, hciNames⟩

/-- Per-kind plain-unit step obligations for non-modeled top-walked units. -/
structure PlainKindSteps (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (Top : _root_.Address → Prop) (fam twin : _root_.Address → Option _root_.Address) : Prop where
  standaloneDefinition : ∀ A c d, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .defn d → d.kind = .defn → fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Decl.DeclNonAux decl ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩
  standaloneTheoremOrOpaque : ∀ A c d, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .defn d → d.kind ≠ .defn → fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Decl.DeclNonAux decl ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩
  standaloneRecursor : ∀ A c rc, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .recr rc → fam A = none → twin A = none →
    ∀ (env : Env .anon) (Reg : NativeFam .anon → Prop),
      (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      UniformEnvInvReg.{u} t Reg env →
      NativeCapsRegComplete env Reg →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (nfam : NativeFam .anon)
        (cvR : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Reg nfam ∧
        ArRes env nfam.cvTa.type ∧
        nfam.cvS.levelParams = nfam.p.cvT.levelParams ∧
        Decl.NonAuxKey cvR.name ∧
        DeclNativeRecLateRunJ rulesJ env nfam cvR mI rP rules ⟨cn :: env.consts⟩
  definitionBlock : ∀ A c ms, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts ms → (∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d) →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (new : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (∀ d ∈ ds, Decl.DeclNonAux d) ∧
        DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨new ++ env.consts⟩ ∧
        (∀ i m, ms[i]? = some m →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t (memberAddr A i m) ∧
            Reads t E₀ (memberAddr A i m) ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, ∃ i m, ms[i]? = some m ∧ ci.name = keyOf t (memberAddr A i m))
  nativeIndBlockTele : ∀ A c ind, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts #[.indc ind] → IsFormerTelescope t E₀ A c ind →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)
  nativeIndBlockAlias : ∀ A c ind, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts #[.indc ind] → ¬ IsFormerTelescope t E₀ A c ind →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∨
          (DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
            ∀ cv caps, (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name =
              some (.indInfo cv caps) → ¬ cv.HasInstSort)) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)
  otherBlock : ∀ A c ms, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts ms → ¬ (∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d) →
    (∀ ind : Ixon.Inductive, ms ≠ #[.indc ind]) → fam A = none → twin A = none →
    UniformUnitStep.{u} t envT E₀ A c

/-- **Discharges `UniformUnitStep` for all non-modeled top-walked units** by case-splitting
`UnitKind c` into standalone definition, standalone theorem/opaque, standalone recursor
(via `DeclNativeRecLateRunJ`), definition block, 1-member native inductive block (split into
telescope-former `DeclNativeBlockNoRecRunJ` and alias-former `DeclNativeNoRecRunJ`), and other
blocks, lifting each through `UniformEnvInv`. -/
theorem uniformUnitStep_of_plainKinds {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {Top : _root_.Address → Prop} {fam twin : _root_.Address → Option _root_.Address}
    (hK : PlainKindSteps.{u} t envT E₀ Top fam twin)
    {A : _root_.Address} {c : Ixon.Constant}
    (hT : Top A) (hU : Unclaimed fam A) (hc : recordOf E₀ A = some c)
    (hlog : InLogic c) (hkind : UnitKind c) (hfa : fam A = none) (htw : twin A = none) :
    UniformUnitStep.{u} t envT E₀ A c := by
  rcases hkind with ⟨d, hinfo⟩ | ⟨rc, hinfo⟩ | ⟨ms, hinfo⟩
  · by_cases hd : d.kind = .defn
    · exact uniformUnitStep_of_singleDecl (Or.inl ⟨d, hinfo⟩)
        (hK.standaloneDefinition A c d hT hU hc hlog hinfo hd hfa htw)
    · exact uniformUnitStep_of_singleDecl (Or.inl ⟨d, hinfo⟩)
        (hK.standaloneTheoremOrOpaque A c d hT hU hc hlog hinfo hd hfa htw)
  · exact uniformUnitStep_of_standaloneRecursor hinfo
      (hK.standaloneRecursor A c rc hT hU hc hlog hinfo hfa htw)
  · by_cases hdefs : ∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d
    · exact uniformUnitStep_of_defnBlock hinfo hdefs
        (hK.definitionBlock A c ms hT hU hc hlog hinfo hdefs hfa htw)
    · by_cases hone : ∃ ind : Ixon.Inductive, ms = #[.indc ind]
      · obtain ⟨ind, rfl⟩ := hone
        by_cases htele : IsFormerTelescope t E₀ A c ind
        · exact uniformUnitStep_of_nativeBlockTele hinfo
            (hK.nativeIndBlockTele A c ind hT hU hc hlog hinfo htele hfa htw)
        · exact uniformUnitStep_of_nativeBlockAlias hinfo
            (hK.nativeIndBlockAlias A c ind hT hU hc hlog hinfo htele hfa htw)
      · exact hK.otherBlock A c ms hT hU hc hlog hinfo hdefs (fun ind h => hone ⟨ind, h⟩) hfa htw

/-! ## Section 3: `UniformFamilyStep`, `UniformTwinStep`, and `OrdinaryTypingSteps` -/

/-- Narrow bridge connecting a first-time modeled family `(A, c, rb, crb)` to
`OrdinaryFamilyStep.ordinaryFamilyStep` (whose internal stages are discharged by
`ScopedLiftInstances`, `PosAugWhnf`, and `RecsGeneratorEq`). -/
structure UniformFamilyStepBridge (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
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
      (m0 : Declared.Member) (dataRest : List Declared.Member) (es : List Declared.Eliminator)
      (delta : Nat) (T_ctors T_pos T_recs : OracleTables),
      cS.env = env ∧
      OrdinaryStepResidual cS calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs ∧
      (∀ ci ∈ Declared.block (m0 :: dataRest) es, Decl.NonAuxKey ci.name) ∧
      basisPinHit (Declared.block (m0 :: dataRest) es) = none ∧
      (∀ (p₀ : BlockParts .anon) (env₂ : Env .anon),
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        BlockRouteJ rulesJ env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ →
        ∃ new : List (ConstantInfo .anon),
          env₂ = ⟨new ++ env.consts⟩ ∧
          (new.map (·.name)).Nodup ∧
          (∀ ci ∈ new, env.find? ci.name = none) ∧
          (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
            ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
          (∀ ci ∈ new,
            (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
            ∃ k s, ci.name = .aux k s)) ∧
      (∃ new₀ : List (ConstantInfo .anon),
        (new₀.map (·.name)).Nodup ∧
        (∀ ci ∈ new₀, env.find? ci.name = none) ∧
        (∀ ci ∈ new₀, isModelAux ci = false) ∧
        UniformEtaExtra ⟨new₀ ++ env.consts⟩ ∧
        Decl.AuxRootSynced ⟨new₀ ++ env.consts⟩ ∧
        (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
          ∃ ci ∈ new₀, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new₀,
          (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
          ∃ k s, ci.name = .aux k s))

/-- **Connects `UniformFamilyStep` directly to `OrdinaryFamilyStep.ordinaryFamilyStep`**:
threads `UniformEnvInv.{u}` across every set theory `V : Type u` using
`ordinaryFamilyStep` + `Uniform.Inv.install`. -/
theorem uniformFamilyStep_of_ordinaryFamilyStep {calls : List (Call F)} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hB : UniformFamilyStepBridge.{u} calls t envT E₀ A c rb crb) :
    UniformFamilyStep.{u} t envT E₀ A c rb crb := by
  intro env hext hinv hrefs hfreshA hfreshRb
  obtain ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta, T_ctors, T_pos, T_recs,
    henvEq, hres, hnames, hunpin, hdecomp, _⟩ :=
    hB.step env hext hinv hrefs hfreshA hfreshRb
  have hStore₀ : Ix.Kernel.Open.StoreInv cS.env := by rw [henvEq]; exact hinv.storeInv.store
  have hlv₀ : Ix.Kernel.ThmLevels cS.env ∧ Ix.Kernel.Model.StoreArR cS.env := by
    rw [henvEq]; exact hinv.lvClauses
  obtain ⟨p₀, env₂, hparts, hroute⟩ := @ordinaryFamilyStep_blockRoute cS hTK
    calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs hStore₀ hlv₀.1 hlv₀.2 hres
  rw [henvEq] at hroute
  obtain ⟨new, rfl, hndNew, hfreshNew, hreads, hciNames⟩ := hdecomp p₀ env₂ hparts hroute
  exact ⟨new, hndNew, hfreshNew,
    uniformEnvInv_of_blockRoute hinv hnames hunpin hroute hndNew hfreshNew, hreads, hciNames⟩

/-- Narrow bridge connecting a twin recursor block `(A, c, rb, crb)` to
`OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots` + `OrdinaryTwinStep.uniformInv_of_twinRun`. -/
structure UniformTwinStepBridge (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop where
  step : ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ (cS : ScopedCtx)
      (rc block recBlock originals flat own family count np bnl off : SV)
      (hStart hEnd : Heap F)
      (declBlock : List (ConstantInfo .anon))
      (ws : List (TwinRecPart .anon)) (f : Key .anon → Key .anon),
      cS.env = env ∧
      (∀ ci ∈ declBlock, Decl.NonAuxKey ci.name) ∧
      Core.RCRep cS.t cS.lim hStart rc ∧
      Core.CoreEnvFacts cS.toCtx ∧
      Core.ScopedLoadFacts cS ∧
      Core.CoreGood cS calls ∧
      ws ≠ [] ∧
      declBlock = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW) ∧
      (∀ w ∈ ws, w.model? = none) ∧
      ((twinRecs ws).map (·.name)).Nodup ∧
      (∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name) ∧
      (∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
        ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
          w.cvW' = { w.cvW with type := tyA } ∧
          rnl < 4294967296 ∧
          w.cvW.levelParams = List.range rnl ∧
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
            nl' = .field (rnl : F) ∧ ∃ Γ, Decl.TmExact cS.κ 0 Γ m₁ 0 tyA ty) ∧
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
            TwinRuleJ rulesJ cS.env ⟨twinProv ws ++ cS.env.consts⟩ f w.cvW.name w.cvC.levelParams
              { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
            (w.rulesW.zip w.rulesW') w.rulesC) ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ twinRecs ws, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ twinRecs ws, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)

/-- **Connects `UniformTwinStep` directly to `OrdinaryTwinStep.declRecTwinRunJ_of_scopedRecSlots`
and `OrdinaryTwinStep.uniformInv_of_twinRun`**: threads `UniformEnvInv.{u}` across every set
theory `V : Type u` without introducing any `.model` companions. -/
theorem uniformTwinStep_of_scopedTwinRecSlots {calls : List (Call F)} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hB : UniformTwinStepBridge.{u} calls t envT E₀ A c rb crb) :
    UniformTwinStep.{u} t envT E₀ A c rb crb := by
  intro env hext hinv hrefs hrbStored hfresh
  obtain ⟨cS, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, declBlock, ws, f, henvEq, hnames, hrc, hef, hlf, hgood, hne, hblk, hnone,
    hnd, hf, hslots, hreads, hciNames⟩ :=
    hB.step env hext hinv hrefs hrbStored hfresh
  have hcleanC : Clean cS.env := by rw [henvEq]; exact hinv.clean
  have htwinRun : DeclRecTwinRunJ rulesJ cS.env declBlock ⟨twinRecs ws ++ cS.env.consts⟩ :=
    declRecTwinRunJ_of_scopedRecSlots hcleanC hrc hef hlf hgood hne hblk hnone hnd hf hslots
  have hfreshNew : ∀ ci ∈ twinRecs ws, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, tyA, hcv', _, _, hfr, _⟩ := hslots j w hj
    rw [← henvEq]
    simp only [ConstantInfo.name, hcv']
    exact hfr
  rw [henvEq] at htwinRun
  exact ⟨twinRecs ws, hnd, hfreshNew,
    uniformEnvInv_of_twinRun hinv hnames htwinRun hnd hfreshNew, hreads, hciNames⟩

/-- **Assembles `OrdinaryTypingSteps.{u} calls`** (hypothesis 5 of
`OrdinaryComposed.ordinary_circuitComposed`) from `ordinaryFamGraph_of_ordinaryTop`,
`uniformUnitStep_of_plainKinds`, `uniformFamilyStep_of_ordinaryFamilyStep`, and
`uniformTwinStep_of_scopedTwinRecSlots`. -/
theorem ordinaryTypingSteps_of_bridges {calls : List (Call F)}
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
          UniformFamilyStepBridge.{u} calls t envT E₀ A c rb crb)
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
    exact uniformFamilyStep_of_ordinaryFamilyStep
      (hFamStep b t seeds E₀ lim Top rank hOrd hG R envT hS A c rb crb rs hT hc hlog hkind hfa hR)
  · intro A c B rb crb hT hc hlog htw hfb hcrb
    exact uniformTwinStep_of_scopedTwinRecSlots
      (hTwinStep b t seeds E₀ lim Top rank hOrd hG R envT hS A c B rb crb hT hc hlog htw hfb hcrb)
  · intro A c B hT hc hlog htw hfb
    exact hTwinStored b t seeds E₀ lim Top rank hOrd hG R envT hS A c B hT hc hlog htw hfb

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.serConstant_rprj_size_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamRecRecord_of_checkedRecord [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.OrdinaryFamRecRecord.not_indBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exists_rank_of_acyclic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamGraph_of_ordinaryTop [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_plainStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_declsRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_blockRoute [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_of_twinRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declRunJ_route_transfer [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_singleDecl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_standaloneRecursor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_defnBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_nativeBlockTele [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_nativeBlockAlias [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_nativeBlock [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformUnitStep_of_plainKinds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyStep_of_ordinaryFamilyStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformTwinStep_of_scopedTwinRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTypingSteps_of_bridges [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
