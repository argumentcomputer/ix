import IxVM_A_Refinement.Assembly.ModeledRecsLvEq
import IxVM_A_Refinement.Assembly.ModeledBlockHelpers

/-! # Checked-route modeled recursor preparation: observation, typing, and cert alignment (`ModeledRecsPrep`)

Stage 1 of checked-route modeled recursor block preparation:
1. Store/level/unfold utilities (`basisEnv_ctor_nl_eq`, `basisStore_no_defn`,
   `eval_shiftLevel_substLevel`, `exprNonPwLpd_shiftExpr_exprInstLevels`,
   `unfoldAt_shift_exprEqPW_of_held`, `unfoldAt_levelEq_exprEqPW`, `stripPis_sort_unique`,
   `cbi_obs_bnl_eq`, `ind_nl_eq_of_paddr_load_obs`, `ctor_nl_eq_of_rules_ctor_load`,
   `ctor_lps_len_eq_ind_lps_len`, `exists_common_fuel`).
2. `ModeledRecsEntryTyped` and `extract_obs_and_typed`: runs `Decl.check_family_obs_of_rprj`
   on member `0`, lifts all `ReconView.ofStore t E₀` evaluations to `V := ReconView.ofStore t Ec`
   at a single common fuel `f`, and extracts per-recursor `ConstantValCheckJ`, `WrapRel`,
   `ExprLvEq` on member/constructor types, and level scoping `cty.allLevelParamsDefined` +
   `e.ek.levels.length = e.pInfo.nl`.
3. `ModeledRecsCertBundle` and `recover_cert_and_shift`: rules out basis and native blocks via
   `obs.rs_gt_one`, extracts `cert : ModeledBlockCertData t Ec env ib msB`, proves
   `cert.nP = obs.np` and `cert.bnl = obs.bnl`, and establishes
   `obs.flat = cert.derivedF.map (shiftFlatEntry obs.off)` via `derivedFlatAt_eq_map_shift_of_le`.
-/

universe u

set_option maxHeartbeats 2400000
set_option maxRecDepth 200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps RecRule RecRuleFire openPisAtFvars)
open Ix.Kernel.Semantics (NativeFam ConstantValCheckJ WrapRel letFree)
open Ix.Kernel.Model (rulesJ StoreArR ConstArR ArRes)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW ExprEqPW)
open IxVM.Refinement.Core (KExpr KLevel KKey ExprLvEq CoreGood CoreEnvFacts ScopedLoadFacts RCRep)
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (FlatEntry FlatView Held derivedFlatAt loadedAt
  exprInstLevels exprInstLevelsWalk mutsRoot)
open IxVM.Refinement.Binding.FamilyRecon (ReconView IndData StoreLevelsOk StoreIndParamsOk
  indDataAt ctorAt defnAt unfoldAt ctorOfAt wrapAt recTypeAt ruleBodies flatOwnParams
  flatTotalCtors ctorsBefore RKeysAt AddrIn elimLevel TmOExact recAddrs)
open IxVM.Refinement.Decl (ModeledRecsObsData ModeledRecEntryObs recLevelParams
  recLevelParams_length recLevelParams_perm invPosLevel invPosOf ruleGenPos
  ConstsAtLevels)
open IxVM.Refinement.Typing (FamRecRecord FoldClauseWith StepStore IndBlockFacts RecordsFor
  ModeledBlockCertData NativeCtorFlat reconOfStore_closedOn_agree held_of_agree
  recordOf_eq_recordAt_of_decoded)

/-! ## Section 1: Store, level, unfold, and observation utilities -/

private def basisRowAtMrp (a : _root_.Address) : Option Ixon.ConstantInfo :=
  (StoreInhabit.basisRows.find? (·.1 == a)).map (fun p => p.2.info)

private def basisCtorNlCheck : Bool :=
  TableInhabit.basisEnv.consts.all fun ci =>
    match ci with
    | .ctorInfo cv _ _ =>
      match cv.name with
      | .role r =>
        match RoleVal.committedDefaultRoleTable.addressOf? r with
        | some a =>
          match basisRowAtMrp a with
          | some (.cPrj cp) =>
            match basisRowAtMrp cp.block with
            | some (.muts ms) =>
              match ms[cp.idx.toNat]? with
              | some (.indc ind) => decide (cv.levelParams.length == ind.lvls.toNat)
              | _ => false
            | _ => false
          | _ => true
        | none => false
      | _ => false
    | _ => true

private theorem basisCtorNlCheck_true : basisCtorNlCheck = true := by
  decide +kernel

private theorem pinnedBasis_in_basisEnv_mrp {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r : Ix.Kernel.Role, r ∈ TableInhabit.basisRoleOrder ∧
      ci ∈ TableInhabit.basisEnv.consts ∧ ci.name = .role r := by
  let allKinds : List Ix.Kernel.BasisKind := [.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]
  have hdec : allKinds.all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun c =>
        TableInhabit.basisEnv.consts.contains c &&
        match c.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by decide +kernel
  obtain ⟨kind, hmem⟩ := h
  have hk_all : kind ∈ allKinds := by cases kind <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hmem
  simp only [Bool.and_eq_true] at hok
  have hmem_be : ci ∈ TableInhabit.basisEnv.consts := List.mem_of_elem_eq_true hok.1
  cases hn : ci.name with
  | role r =>
    rw [hn] at hok
    exact ⟨r, List.mem_of_elem_eq_true hok.2, hmem_be, rfl⟩
  | id _ | aux _ _ => rw [hn] at hok; cases hok.2

private theorem basisRowAtMrp_of_record {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf StoreInhabit.basisStore a = some c) :
    basisRowAtMrp a = some c.info := by
  unfold basisRowAtMrp
  have hinv := StoreInhabit.store_record_inv h
  cases hf : StoreInhabit.basisRows.find? (·.1 == a) with
  | none =>
    have := List.find?_eq_none.mp hf (a, c) hinv
    simp at this
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hf
    have hp_eq : p.1 = a := eq_of_beq (by simpa using List.find?_some hf)
    have hp2 : p.2 = c := by
      have h1 := StoreInhabit.store_record_of_mem hp_mem
      rw [hp_eq] at h1; exact Option.some.inj (h1.symm.trans h)
    simp [hp2]

private theorem reservedBasisNames_role_mrp :
    Ix.Kernel.reservedBasisNames.all (fun (k : KKey) =>
      match k with
      | .role r => TableInhabit.basisRoleOrder.contains r
      | _ => false) = true := by
  decide +kernel

/-- Every basis constructor in `TableInhabit.basisEnv` at a `cPrj` record matches `ind.lvls.toNat`. -/
theorem basisEnv_ctor_nl_eq {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    (hpin : PreludePinned t) {a : _root_.Address} {cm cb : Ixon.Constant}
    {cp : Ixon.ConstructorProj} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {cv : ConstantVal .anon} {nP nF : Nat}
    (hpb : PinnedBasis (.ctorInfo cv nP nF))
    (hname : cv.name = Core.keyOf t a)
    (hcm : recordOf StoreInhabit.basisStore a = some cm) (hcp : cm.info = .cPrj cp)
    (hcb : recordOf StoreInhabit.basisStore cp.block = some cb) (hms : cb.info = .muts ms)
    (hm : ms[cp.idx.toNat]? = some (.indc ind)) :
    cv.levelParams.length = ind.lvls.toNat := by
  obtain ⟨r, hr_bas, hmem_be, hname_r⟩ := pinnedBasis_in_basisEnv_mrp hpb
  have hchk := List.all_eq_true.mp basisCtorNlCheck_true (.ctorInfo cv nP nF) hmem_be
  dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hname_r
  dsimp only at hchk
  rw [hname_r] at hchk
  have hkey_a : Core.keyOf t a = .role r := hname.symm.trans hname_r
  have haddr_t : t.addressOf? r = some a := Core.addressOf_of_keyOf htwf hkey_a
  obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hpre_r : r ∈ preludeRoles :=
    List.mem_of_elem_eq_true
      (List.all_eq_true.mp (by decide : TableInhabit.basisRoleOrder.all preludeRoles.contains = true) r hr_bas)
  have haddr_comm : RoleVal.committedDefaultRoleTable.addressOf? r = some a := by
    have had_eq : t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
      rw [hpre r hpre_r, ht₀]
    exact had_eq.symm.trans haddr_t
  dsimp only at hchk
  rw [haddr_comm] at hchk
  have hrow_a := basisRowAtMrp_of_record hcm
  have hrow_b := basisRowAtMrp_of_record hcb
  simp only [hrow_a, hcp, hrow_b, hms, hm] at hchk
  simpa using hchk

private def basisNoDefnCheck : Bool :=
  StoreInhabit.basisRows.all fun (_, c) =>
    match c.info with
    | .defn _ | .dPrj _ => false
    | _ => true

private theorem basisNoDefnCheck_true : basisNoDefnCheck = true := by
  decide +kernel

/-- `StoreInhabit.basisStore` holds no `.defn` or `.dPrj` records. -/
theorem basisStore_no_defn {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf StoreInhabit.basisStore a = some c) :
    (∀ d, c.info ≠ .defn d) ∧ (∀ p, c.info ≠ .dPrj p) := by
  have hmem := StoreInhabit.store_record_inv h
  have hchk := List.all_eq_true.mp basisNoDefnCheck_true (a, c) hmem
  dsimp only at hchk
  exact And.intro
    (fun d hd => by rw [hd] at hchk; cases hchk)
    (fun p hp => by rw [hp] at hchk; cases hchk)

/-- Under `StoreLevelsOk t Ec (Held R_use)`, `unfoldAt t Ec` commutes with `shiftLevel off` up to
`ExprEqPW` on every key held in `R'` (where `R'` only adds the recursor block `rb` and its `.rPrj`
projections atop `R_use`). -/
theorem unfoldAt_shift_exprEqPW_of_held {t : Ix.Kernel.RoleTable} {R_use R' Ec : Ixon.Env}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} {off : Nat}
    (hcrb_muts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc)
    (hR'_cases : ∀ y c, recordOf R' y = some c →
      recordOf R_use y = some c ∨ (y = rb ∧ c = crb) ∨
      ∃ i m, rs[i]? = some m ∧ y = IxVM.V05.memberAddr rb i m ∧ c = memberProjection rb i m)
    (hR_cl : UsedClosed R_use)
    (hR_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_lv_Ec : StoreLevelsOk t Ec (Held R_use))
    (hR'_Ec : ∀ y c, recordOf R' y = some c → recordOf Ec y = some c)
    (k : KKey) (us : List Level)
    (hk : ∀ a, (ReconView.ofStore t Ec).addr k = some a → Held R' a) :
    match (ReconView.ofStore t Ec).unfold k us,
          (ReconView.ofStore t Ec).unfold k (us.map (shiftLevel off)) with
    | none, none => True
    | some none, some none => True
    | some (some v₁), some (some v₂) => ExprEqPW (shiftExpr off v₁) v₂
    | _, _ => False := by
  unfold ReconView.ofStore unfoldAt
  dsimp only
  cases hka : Binding.FamilyFlat.keyAddr t k with
  | none => trivial
  | some a =>
    have ha_held : Held R' a := hk a hka
    obtain ⟨c, hcR'⟩ := Option.isSome_iff_exists.mp ha_held
    have hcEc : recordOf Ec a = some c := hR'_Ec a c hcR'
    have hdefn_lpd : ∀ n v, defnAt t Ec a = some (some (n, v)) →
        v.allLevelParamsDefined (List.range n) = true := by
      intro n v hdef
      unfold defnAt at hdef
      rw [hcEc] at hdef; dsimp only at hdef
      have ha_Ru : (∃ d, c.info = .defn d) ∨ (∃ p, c.info = .dPrj p) → recordOf R_use a = some c := by
        intro hdp
        rcases hR'_cases a c hcR' with hRu | ⟨rfl, rfl⟩ | ⟨i, m, hm, -, rfl⟩
        · exact hRu
        · rcases hdp with ⟨d, hd⟩ | ⟨p, hp⟩ <;> rw [hcrb_muts] at * <;> cases ‹_›
        · obtain ⟨rc, rfl⟩ := hrecrs m (by simpa using Array.mem_of_getElem? hm)
          rcases hdp with ⟨d, hd⟩ | ⟨p, hp⟩ <;> simp [memberProjection] at *
      cases hci : c.info with
      | defn d =>
        rw [hci] at hdef; dsimp only at hdef
        cases hdk : d.kind with
        | defn =>
          rw [hdk] at hdef; dsimp only at hdef
          simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hdef
          obtain ⟨v', hv', rfl, rfl⟩ := hdef
          have hRu := ha_Ru (Or.inl ⟨d, hci⟩)
          have hheld_Ru : Held R_use a := Option.isSome_iff_exists.mpr ⟨c, hRu⟩
          exact hR_lv_Ec.defnValLoaded a c d v' hheld_Ru hcEc hci hdk hv'
        | _ => rw [hdk] at hdef; cases hdef
      | dPrj p =>
        rw [hci] at hdef; dsimp only at hdef
        have hRu := ha_Ru (Or.inr ⟨p, hci⟩)
        have hheld_Ru : Held R_use a := Option.isSome_iff_exists.mpr ⟨c, hRu⟩
        have hpb_Ru : Held R_use p.block := by
          have h1 := (hR_cl.1 a c hRu).1
          simpa [Held, Ix.Cert.ownerOf, hci] using h1
        obtain ⟨cb, hcbRu⟩ := Option.isSome_iff_exists.mp hpb_Ru
        have hcbEc : recordOf Ec p.block = some cb := hR_Ec p.block cb hcbRu
        rw [hcbEc] at hdef; dsimp only at hdef
        cases hcbi : cb.info with
        | muts ms =>
          rw [hcbi] at hdef; dsimp only at hdef
          cases hms : ms[p.idx.toNat]? with
          | none => rw [hms] at hdef; cases hdef
          | some m =>
            rw [hms] at hdef
            cases hm : m with
            | defn d =>
              rw [hm] at hdef; dsimp only at hdef
              cases hdk : d.kind with
              | defn =>
                rw [hdk] at hdef; dsimp only at hdef
                simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hdef
                obtain ⟨v', hv', rfl, rfl⟩ := hdef
                exact hR_lv_Ec.dPrjValLoaded a c p cb ms d v' hheld_Ru hcEc hci hcbEc hcbi
                  (by rw [hms, hm]) hdk hv'
              | _ => rw [hdk] at hdef; cases hdef
            | _ => rw [hm] at hdef; cases hdef
        | _ => rw [hcbi] at hdef; cases hdef
      | _ => rw [hci] at hdef; cases hdef
    cases hdef : defnAt t Ec a with
    | none => simp [hdef]
    | some opt =>
      cases opt with
      | none => simp [hdef]
      | some p =>
        rcases p with ⟨n, v⟩
        simp only [hdef, List.length_map]
        by_cases hlen : us.length = n
        · simp only [hlen, ↓reduceIte]
          exact ExprEqPW.of_eq (shiftExpr_exprInstLevels off us (hlen ▸ hdefn_lpd n v hdef)).symm
        · simp only [hlen, ↓reduceIte]

/-- `ReconView.ofStore.unfold` respects pointwise `Level.eval` equality up to `ExprEqPW`. -/
theorem unfoldAt_levelEq_exprEqPW {t : Ix.Kernel.RoleTable} {Ec : Ixon.Env}
    (k : KKey) (us₁ us₂ : List Level)
    (hlen : us₁.length = us₂.length)
    (heval : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) :
    match (ReconView.ofStore t Ec).unfold k us₁, (ReconView.ofStore t Ec).unfold k us₂ with
    | none, none => True
    | some none, some none => True
    | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
    | _, _ => False := by
  unfold ReconView.ofStore unfoldAt
  dsimp only
  cases Binding.FamilyFlat.keyAddr t k with
  | none => trivial
  | some a =>
    cases hdef : defnAt t Ec a with
    | none => simp [hdef]
    | some opt =>
      cases opt with
      | none => simp [hdef]
      | some p =>
        rcases p with ⟨n, v⟩
        simp only [hdef, hlen]
        by_cases h : us₂.length = n
        · simp only [h, ↓reduceIte]
          exact exprEqPW_exprInstLevels_levels hlen heval v
        · simp only [h, ↓reduceIte]

/-- `stripPis` to a `.sort` uniquely determines the number of binders stripped. -/
theorem stripPis_sort_unique :
    ∀ {k₁ k₂ : Nat} {e : KExpr} {bs₁ bs₂ : List (KExpr × BinderMeta)} {s₁ s₂ : Level},
      e.stripPis k₁ = some (bs₁, .sort s₁) →
      e.stripPis k₂ = some (bs₂, .sort s₂) →
      k₁ = k₂
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, _ + 1, .sort _, _, _, _, _, _, h2 => by simp [Expr.stripPis] at h2
  | 0, _ + 1, .forallE _ _ _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1
  | _ + 1, 0, .sort _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1
  | _ + 1, 0, .forallE _ _ _, _, _, _, _, _, h2 => by simp [Expr.stripPis] at h2
  | _ + 1, _ + 1, .forallE _ b _, _, _, _, _, h1, h2 => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨_, _⟩, h1', heq1⟩ := h1
    obtain ⟨⟨_, _⟩, h2', heq2⟩ := h2
    simp only [Prod.mk.injEq] at heq1 heq2
    exact congrArg Nat.succ (stripPis_sort_unique (heq1.2 ▸ h1') (heq2.2 ▸ h2'))
  | 0, _ + 1, .bvar _, _, _, _, _, h1, _ | 0, _ + 1, .fvar _ _, _, _, _, _, h1, _
  | 0, _ + 1, .const _ _, _, _, _, _, h1, _ | 0, _ + 1, .app _ _, _, _, _, _, h1, _
  | 0, _ + 1, .lam _ _ _, _, _, _, _, h1, _ | 0, _ + 1, .letE _ _ _ _, _, _, _, _, h1, _
  | 0, _ + 1, .lit _, _, _, _, _, h1, _ | 0, _ + 1, .proj _ _ _, _, _, _, _, h1, _
  | _ + 1, 0, .bvar _, _, _, _, _, h1, _ | _ + 1, 0, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, 0, .const _ _, _, _, _, _, h1, _ | _ + 1, 0, .app _ _, _, _, _, _, h1, _
  | _ + 1, 0, .lam _ _ _, _, _, _, _, h1, _ | _ + 1, 0, .letE _ _ _ _, _, _, _, _, h1, _
  | _ + 1, 0, .lit _, _, _, _, _, h1, _ | _ + 1, 0, .proj _ _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .bvar _, _, _, _, _, h1, _ | _ + 1, _ + 1, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .sort _, _, _, _, _, h1, _ | _ + 1, _ + 1, .const _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .app _ _, _, _, _, _, h1, _ | _ + 1, _ + 1, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _ + 1, .lit _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1

private theorem nat_eq_of_field_eq_lt32 {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (he : (a : F) = (b : F)) : a = b := by
  have ha' : a < 18446744069414584321 := by omega
  have hb' : b < 18446744069414584321 := by omega
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv

/-- From `check_modeled_block_info`'s observed output `(ta, np, bnl, off)`, recover
`bnl = cv0.levelParams.length` for member `0` of block `B`. -/
theorem cbi_obs_bnl_eq {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ Ec : Ixon.Env} {env : Env .anon} {B : _root_.Address} {lim : Option Nat}
    {cb : Ixon.Constant} {msB : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    {np bnl off : Nat} {cv0 : ConstantVal .anon} {caps0 : IndCaps .anon}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts msB)
    (hms0 : msB[0]? = some (.indc ind₀))
    (hlf : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : CoreGood (Core.Ctx.mk Ec env t lim).stored calls)
    (hf0 : env.find? (Core.keyOf t (Core.iprjAddr B 0)) = some (.indInfo cv0 caps0))
    (hbnl_lt : bnl < 4294967296)
    (hcbi : ∃ (h_cbi h_cbi' : Heap F) (xrc_cbi xb_cbi x_ta_cbi : SourceValue F)
        (bB_cbi : Bytes.Address) (cs_cbi : List (Call F)),
      (∀ cl ∈ cs_cbi, cl ∈ calls) ∧
      RCRep t lim h_cbi xrc_cbi ∧
      Bytes.RepAddressRef Core.addrTy h_cbi bB_cbi xb_cbi ∧
      Core.ixAddr bB_cbi = B ∧
      ObsFn Core.W "KernelModeled::check_modeled_block_info" [xrc_cbi, xb_cbi] h_cbi
        (.tuple [x_ta_cbi, .field (np : F), .field (bnl : F), .field (off : F)]) h_cbi' cs_cbi) :
    bnl = cv0.levelParams.length := by
  obtain ⟨h_cbi, h_cbi', xrc_cbi, xb_cbi, x_ta_cbi, bB_cbi, cs_cbi,
    hsub_cbi, hrc_cbi, hbB_cbi, hB_eq, ev_cbi⟩ := hcbi
  cases Obs.«KernelModeled::check_modeled_block_info».obs ev_cbi with
  | run v_adv m_rc cs_rc m_ld cs_ld _ _ _ _ x_members v_nt m_nt cs_nt v_ic m_ic cs_ic
      v_sf m_sf cs_sf v_np m_np cs_np v_ta m_ta cs_ta _ m_nr cs_nr x_t0 _
      m_ci p_ci cs_ci x_nl0 x_ty0 x_np0 x_ni0 _ _ _ _ v_lvl0 m_lvl0 cs_lvl0
      v_sum m_op v_uo m_uo cs_uo m_pt cs_pt m_ms _ x_ptypes _ m_pa cs_pa
      v_derived m_nw cs_nw v_orig m_bo cs_bo v_pl m_pl cs_pl m_brh cs_brh m_n1 m_n2
      x_types_root x_root_ars x_root_vals v_nmems m_lenta cs_lenta v_pc m_pc cs_pc
      v_au m_au cs_au
      ev_rc ev_ld ev_len ev_ic heq_ic ev_sf hv_sf ev_np ev_bra ev_nr ld_ta
      ev_ci ld_ci heq_np0 op_sum hm_op ev_gsl ev_lnz hm_ms ev_pt ev_pa
      ev_bo ev_nw ev_pl hm_n1 hm_n2 ev_brh ev_lenta ev_pc ev_au hr hh' hc =>
    injection hr with hlist
    injection hlist with _ hlist
    injection hlist with _ hlist
    injection hlist with hbnl_eq _
    have hsub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs_cbi) → ∀ cl ∈ cs', cl ∈ calls :=
      fun hs cl hcl => hsub_cbi cl (hs cl hcl)
    have hsub_ld : ∀ cl ∈ cs_ld, cl ∈ calls := hsub fun cl hcl => by rw [hc]; simp [hcl]
    have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := hsub fun cl hcl => by rw [hc]; simp [hcl]
    obtain ⟨cb', msB', hbl, hrep⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ Core.addrTy ev_rc.heap_extends hbB_cbi) ev_ld
    obtain ⟨hcbE', hmuts'⟩ := (hbl.mono hsub_ld).stored hH
    rw [hB_eq] at hcbE'
    have hcb_eq : cb' = cb := Option.some.inj (hcbE'.symm.trans hcb); subst cb'
    have hms_eq : msB' = msB := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hms); subst msB'
    have ext_ld_np : Heap.Extends m_ld m_np :=
      ev_len.heap_extends.trans (ev_ic.heap_extends.trans
        (ev_sf.heap_extends.trans ev_np.heap_extends))
    have hmem_np : Core.Specs.Callees.MembersRep m_np msB.toList x_members :=
      Route.membersRep_of_repMutConstList (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ext_ld_np hrep)
    have hbB_np : Bytes.RepAddressRef Core.addrTy m_np bB_cbi xb_cbi :=
      Bytes.repAddressRef_heapMono₂ Core.addrTy (ev_rc.heap_extends.trans (ev_ld.heap_extends.trans ext_ld_np)) hbB_cbi
    obtain ⟨_, as_t, has_t, hmap⟩ := Ingress.build_recur_addrs_spec hmem_np hbB_np ev_bra
    have has_t_nr := Aiur.Library.List.repList_heapMono₂ Core.addrListEnum
      (Bytes.repAddressRef_heapMono₂ Core.addrTy) ev_nr.heap_extends has_t
    obtain ⟨t0, trest, ht0_cons, rt0, -⟩ := Lib.rep_cons_of_load has_t_nr ld_ta
    have ht0_addr : Core.ixAddr t0 = Core.iprjAddr B 0 := by
      have hm0 := congrArg (fun l => l[0]?) hmap
      simp only [List.getElem?_map, ht0_cons, List.getElem?_cons_zero, Option.map_some,
        List.getElem?_mapIdx, Array.getElem?_toList, hms0, Option.some.injEq] at hm0
      rw [hm0, hB_eq]
      exact (LoadedReads.memberAddr_eq_projAddr B 0 (.indc ind₀)).symm.trans
        (LoadedReads.memberAddr_indc B 0 ind₀)
    let cS : Core.ScopedCtx := Core.Ctx.stored ⟨Ec, env, t, lim⟩
    have hκ0 : cS.κ (Core.ixAddr t0) = Core.keyOf t (Core.iprjAddr B 0) := by
      rw [ht0_addr]
      exact Core.Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) hf0
    have hres0 : cS.κ (Core.ixAddr t0) ≠ Core.unresolvedKey := by rw [hκ0]; exact Core.Resolved.ne
    obtain ⟨ci0, hci0_find, hci0_rep⟩ := hlf.getCI x_t0 p_ci m_nr m_ci cs_ci t0 ev_ci trivial hres0
      (hgood.sub hsub_ci) rt0
    rw [hκ0] at hci0_find
    have hci0_eq : ci0 = .indInfo cv0 caps0 := Option.some.inj (hci0_find.symm.trans hf0)
    subst hci0_eq
    obtain ⟨v_ci0, hld_ci0, hrep_ci0⟩ := hci0_rep
    have hv_eq := Except.ok.inj (hld_ci0.symm.trans ld_ci)
    cases hrep_ci0 with
    | induct hval _ _ =>
      injection hv_eq with _ _ hargs
      injection hargs with hnl_eq _
      have h1 : (Value.field (bnl : F) : SourceValue F) = .field (cv0.levelParams.length : F) :=
        hbnl_eq.trans (hnl_eq.symm.trans hval.1)
      exact nat_eq_of_field_eq_lt32 hbnl_lt hval.2.1 (Value.field.inj h1)
    | quot _ _ => injection hv_eq with _ htag _; exact absurd htag (by decide)

/-- From `e.paddr_load_obs`, recover `env.find? (Core.keyOf t paddr) = some (.indInfo cvM capsM)`
AND `cvM.levelParams.length = ind.lvls.toNat`. -/
theorem ind_find_and_nl_of_paddr_load_obs {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hlf : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {paddr : _root_.Address} {pInfoTy : KExpr}
    {cm cb : Ixon.Constant} {ip : Ixon.InductiveProj} {ms : Array Ixon.MutConst}
    {ind : Ixon.Inductive}
    (hcm : recordOf E₀ paddr = some cm) (hinfo : cm.info = .iPrj ip)
    (hcb : recordOf E₀ ip.block = some cb) (hms : cb.info = .muts ms)
    (hind : ms[ip.idx.toNat]? = some (.indc ind))
    (hobs : ∃ (h₁ h₂ : Heap F) (a_b : Bytes.Address) (ap ptr : SourceValue F)
      (cs₁ : List (Call F)) (nl ty_p np_v ni_v nc_v u_v blk_v idx_v : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef Core.addrTy h₁ a_b ap ∧
      Core.ixAddr a_b = paddr ∧
      ObsFn Core.W "Ingress::get_ci" [ap] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct Core.kciEnum "Induct"
        [nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v]) ∧
      TmOExact (Core.keyOf t) h₂ pInfoTy ty_p)
    (hfind_some : (env.find? (Core.keyOf t paddr)).isSome = true) :
    ∃ cvM capsM,
      env.find? (Core.keyOf t paddr) = some (.indInfo cvM capsM) ∧
      cvM.levelParams.length = ind.lvls.toNat := by
  obtain ⟨h₁, h₂, a_b, ap, ptr, cs₁, nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v,
    hsub, ha_b, hax, hev, hld, -⟩ := hobs
  -- From `Ingress.get_ci_spec` + `hS`: `nl = .field (ind.lvls.toNat : F)` and `< 2^32`
  obtain ⟨-, rawBytes, c', blobs, hh', ha', hex', -, -, -, hraw⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub) ha_b hev
  have hc'_eq : c' = cm := by
    have hcm_at : Ix.Cert.recordAt E₀ paddr = some cm := by rw [← hS.recordOf_eq_recordAt]; exact hcm
    exact hS.record_eq hcm_at (Core.hashed_mono hsub hh') (ha'.trans hax) hex'
  subst c'
  unfold Ingress.GetCIRawResult at hraw
  rw [hinfo] at hraw
  dsimp only at hraw
  obtain ⟨-, blkBytes, cb', ms', ind', v_raw, hhB, haB, hexB, -, hcb'_i, hms'_at, hld_raw, hrawInd⟩ := hraw
  have hcb'_eq : cb' = cb := by
    have hcb_at : Ix.Cert.recordAt E₀ ip.block = some cb := by rw [← hS.recordOf_eq_recordAt]; exact hcb
    exact hS.record_eq hcb_at (Core.hashed_mono hsub hhB) haB hexB
  subst cb'
  have hms'_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'_i.symm.trans hms)
  subst ms'
  have hind'_eq : ind' = ind := by
    rw [Array.getElem?_toList] at hms'_at
    exact Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hind))
  subst ind'
  have hnl_lt_ind : ind.lvls.toNat < 4294967296 := hrawInd.1
  obtain ⟨_, _, _, -, -, hv_raw_eq, -⟩ := hrawInd.2.2.2.2.2
  have hv_eq_raw := Except.ok.inj (hld.symm.trans hld_raw)
  rw [hv_raw_eq] at hv_eq_raw
  injection hv_eq_raw with _ _ hargs_raw
  injection hargs_raw with hnl_ind _
  -- From `hlf.getCI`: `ci = .indInfo cvM capsM` and `nl = .field (cvM.levelParams.length : F)`
  obtain ⟨ci0, hfind0⟩ := Option.isSome_iff_exists.mp hfind_some
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hκ : c.stored.κ (Core.ixAddr a_b) = Core.keyOf t paddr := by
    rw [hax]; exact Core.Ctx.stored_key_of_find (c := c) hfind0
  have hne : c.stored.κ (Core.ixAddr a_b) ≠ Core.unresolvedKey := by
    rw [hκ]; exact Core.Resolved.ne
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  obtain ⟨ci, hfci, hrep⟩ := hlf.getCI ap ptr h₁ h₂ cs₁ a_b hev trivial hne hcg ha_b
  rw [hκ] at hfci
  obtain ⟨v_ci, hld_ci, hrep_ci⟩ := hrep
  have hv_eq_ci := Except.ok.inj (hld_ci.symm.trans hld)
  cases hrep_ci with
  | induct hval _ _ =>
    injection hv_eq_ci with _ _ hargs_ci
    injection hargs_ci with hnl_ci _
    have hfe := Value.field.inj (hval.1.symm.trans (hnl_ci.trans hnl_ind))
    exact ⟨_, _, hfci, nat_eq_of_field_eq_lt32 hval.2.1 hnl_lt_ind hfe⟩
  | quot _ _ | defn _ _ | axio _ | opaq _ | thm _ _ | ctor _ _ _ _ _ | recr _ _ _ _ _ _ _ =>
    injection hv_eq_ci with _ htag _; exact absurd htag (by decide)

/-- From `e.rules_ctor_load`, recover `cvC.levelParams.length = ct.lvls.toNat`,
`nPc = ct.params.toNat`, and `nFj = ct.fields.toNat`. -/
theorem ctor_fields_of_rules_ctor_load {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hlf : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {blk : _root_.Address} {idx j : Nat} {cty : KExpr}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    {cvC : ConstantVal .anon} {nPc nFj : Nat}
    (hcb : recordOf E₀ blk = some cb) (hms : cb.info = .muts ms)
    (hind : ms[idx]? = some (.indc ind)) (hct : ind.ctors[j]? = some ct)
    (hfindM : env.find? (Core.keyOf t (Core.iprjAddr blk idx)) = some (.indInfo cvM capsM))
    (hfindC : env.find? (Core.keyOf t (Core.cprjAddr blk idx j)) = some (.ctorInfo cvC nPc nFj))
    (hobs : ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
      (cs₁ : List (Call F)) (cnl cnp cnf : Nat)
      (xty xblk' xcidx xuns : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef Core.addrTy h₁ b_b bp ∧
      Core.ixAddr b_b = blk ∧
      idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
      ObsFn Core.W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct Core.kciEnum "Ctor"
        [.field (cnl : F), xty, xblk', .field (idx : F), xcidx, .field (cnp : F),
          .field (cnf : F), xuns]) ∧
      TmOExact (Core.keyOf t) h₂ cty xty) :
    cvC.levelParams.length = ct.lvls.toNat ∧
      nPc = ct.params.toNat ∧ nFj = ct.fields.toNat := by
  obtain ⟨h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
    hsub, hb_b, hbx, hidx_lt, hj_lt, hev, hld, -⟩ := hobs
  have hval_i : ZMod.val (idx : F) = idx := ZMod.val_natCast_of_lt hidx_lt
  have hval_j : ZMod.val (j : F) = j := ZMod.val_natCast_of_lt hj_lt
  -- From `Ingress.get_ci_cprj_spec` + `hS`: raw ctor counts
  obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', blobs, v_raw, hhB, haB, hexB, -,
    hcb'_i, hms'_at, hct'_at, -, hld_raw, hrawCtor⟩ :=
    Ingress.get_ci_cprj_spec (RomBound.bounded_mono hbd hsub) hb_b hev
  have hcb'_eq : cb' = cb := by
    have hcb_at : Ix.Cert.recordAt E₀ blk = some cb := by rw [← hS.recordOf_eq_recordAt]; exact hcb
    exact hS.record_eq hcb_at (Core.hashed_mono hsub hhB) (haB.trans hbx) hexB
  subst hcb'_eq
  have hms'_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'_i.symm.trans hms)
  subst hms'_eq
  rw [hval_i, Array.getElem?_toList] at hms'_at
  have hind'_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hind))
  subst hind'_eq
  rw [hval_j, Array.getElem?_toList] at hct'_at
  have hct'_eq : ct' = ct := Option.some.inj (hct'_at.symm.trans hct)
  subst ct'
  have hnl_lt_ct : ct.lvls.toNat < 4294967296 := hrawCtor.1
  have hnp_lt_ct : ct.params.toNat < 72057594037927936 := hrawCtor.2.2.1
  have hnf_lt_ct : ct.fields.toNat < 72057594037927936 := hrawCtor.2.2.2.1
  obtain ⟨_, _, _, -, -, hv_raw_eq, -⟩ := hrawCtor.2.2.2.2.2
  have hv_eq_raw := Except.ok.inj (hld.symm.trans hld_raw)
  rw [hv_raw_eq] at hv_eq_raw
  injection hv_eq_raw with _ _ hargs_raw
  injection hargs_raw with hnl_raw hargs_raw
  injection hargs_raw with _ hargs_raw
  injection hargs_raw with _ hargs_raw
  injection hargs_raw with _ hargs_raw
  injection hargs_raw with _ hargs_raw
  injection hargs_raw with hnp_raw hargs_raw
  injection hargs_raw with hnf_raw _
  -- From `hlf.getCprj`: stored ctor counts
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hfam : c.stored.FamAt (Core.ixAddr b_b) (ZMod.val (idx : F)) := by
    left
    rw [hbx, hval_i, Core.Ctx.stored_key_of_find (c := c) hfindM]
    exact ⟨cvM, capsM, hfindM⟩
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  have ⟨_, hall⟩ := hlf.getCprj bp ptr (idx : F) (j : F) h₁ h₂ cs₁ b_b hev trivial hfam hcg hb_b
  have hfindC' : c.stored.env.find? (c.stored.κ (Core.cprjAddr (Core.ixAddr b_b) (ZMod.val (idx : F))
      (ZMod.val (j : F)))) = some (.ctorInfo cvC nPc nFj) := by
    rw [hbx, hval_i, hval_j, Core.Ctx.stored_key_of_find (c := c) hfindC]
    exact hfindC
  obtain ⟨v_ci, hld_ci, hrep_ci⟩ := hall cvC nPc nFj hfindC'
  have hv_eq_ci := Except.ok.inj (hld_ci.symm.trans hld)
  cases hrep_ci with
  | ctor hval hnp_ci hnf_ci hnp_lt hnf_lt =>
    injection hv_eq_ci with _ _ hargs_ci
    injection hargs_ci with hnl_ci hargs_ci
    injection hargs_ci with _ hargs_ci
    injection hargs_ci with _ hargs_ci
    injection hargs_ci with _ hargs_ci
    injection hargs_ci with _ hargs_ci
    injection hargs_ci with hnp_ci_eq hargs_ci
    injection hargs_ci with hnf_ci_eq _
    have hnl_eq := nat_eq_of_field_eq_lt32 hval.2.1 hnl_lt_ct
      (Value.field.inj (hval.1.symm.trans (hnl_ci.trans hnl_raw)))
    have hnp_eq : nPc = ct.params.toNat := by
      have hf := Value.field.inj (hnp_ci.symm.trans (hnp_ci_eq.trans hnp_raw))
      have hv := congrArg ZMod.val hf
      rwa [ZMod.val_natCast_of_lt (by omega : nPc < 18446744069414584321),
           ZMod.val_natCast_of_lt (by omega : ct.params.toNat < 18446744069414584321)] at hv
    have hnf_eq : nFj = ct.fields.toNat := by
      have hf := Value.field.inj (hnf_ci.symm.trans (hnf_ci_eq.trans hnf_raw))
      have hv := congrArg ZMod.val hf
      rwa [ZMod.val_natCast_of_lt (by omega : nFj < 18446744069414584321),
           ZMod.val_natCast_of_lt (by omega : ct.fields.toNat < 18446744069414584321)] at hv
    exact ⟨hnl_eq, hnp_eq, hnf_eq⟩
  | quot _ _ => injection hv_eq_ci with _ htag _; exact absurd htag (by decide)

private theorem constsAtLevels_getAppFn {names : List KKey} {us : List Level} {T : KKey}
    {vs : List Level} :
    ∀ {e : KExpr}, ConstsAtLevels names us e → e.getAppFn = .const T vs → T ∈ names → vs = us
  | .const c ls, hcal, hfn, hmem => by
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    rcases hfn with ⟨rfl, rfl⟩
    exact hcal hmem
  | .app f a, hcal, hfn, hmem => constsAtLevels_getAppFn hcal.1 hfn hmem
  | .bvar _, _, hfn, _ | .fvar _ _, _, hfn, _ | .sort _, _, hfn, _ | .lam _ _ _, _, hfn, _
  | .forallE _ _ _, _, hfn, _ | .letE _ _ _ _, _, hfn, _ | .lit _, _, hfn, _ | .proj _ _ _, _, hfn, _ => by
    simp [Expr.getAppFn] at hfn

private theorem constsAtLevels_piResult_getAppFn {names : List KKey} {us : List Level} {T : KKey}
    {vs : List Level} :
    ∀ {e : KExpr}, ConstsAtLevels names us e → e.piResult.getAppFn = .const T vs → T ∈ names → vs = us
  | .forallE _ b _, hcal, hfn, hmem => constsAtLevels_piResult_getAppFn hcal.2 hfn hmem
  | .bvar _, hcal, hfn, hmem | .fvar _ _, hcal, hfn, hmem | .sort _, hcal, hfn, hmem
  | .const _ _, hcal, hfn, hmem | .app _ _, hcal, hfn, hmem | .lam _ _ _, hcal, hfn, hmem
  | .letE _ _ _ _, hcal, hfn, hmem | .lit _, hcal, hfn, hmem | .proj _ _ _, hcal, hfn, hmem =>
    constsAtLevels_getAppFn hcal hfn hmem

private theorem nativeCtorFlat_piResult_getAppFn {T : KKey} :
    ∀ {e : KExpr}, NativeCtorFlat T e → ∃ us, e.piResult.getAppFn = .const T us
  | .forallE _ b _, h => nativeCtorFlat_piResult_getAppFn (e := b) h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => by
    obtain ⟨us, hfn, -⟩ := h; exact ⟨us, hfn⟩

private theorem arOk_stripPis {env : Env .anon} :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.arOk env = true → e.stripPis n = some (bs, body) →
      (∀ p ∈ bs, p.1.arOk env = true) ∧ body.arOk env = true
  | 0, e, bs, body, har, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact ⟨fun _ hm => (by cases hm), har⟩
  | n + 1, .forallE d b _, bs, body, har, hst => by
    simp only [Expr.arOk, Bool.and_eq_true] at har
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body'⟩, hst', hpair⟩ := hst
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    obtain ⟨hbs', hb'⟩ := arOk_stripPis har.2 hst'
    refine ⟨fun p hp => ?_, hb'⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact har.1
    · exact hbs' p hp'
  | n + 1, .bvar _, _, _, _, hst | n + 1, .fvar _ _, _, _, _, hst | n + 1, .sort _, _, _, _, hst
  | n + 1, .const _ _, _, _, _, hst | n + 1, .app _ _, _, _, _, hst | n + 1, .lam _ _ _, _, _, _, hst
  | n + 1, .letE _ _ _ _, _, _, _, hst | n + 1, .lit _, _, _, _, hst | n + 1, .proj _ _ _, _, _, _, hst => by
    simp [Expr.stripPis] at hst

private theorem arOk_piResult {env : Env .anon} :
    ∀ {e : KExpr}, e.arOk env = true → e.piResult.arOk env = true
  | .forallE _ b _, har => by
    simp only [Expr.arOk, Bool.and_eq_true] at har
    simp only [Expr.piResult]
    exact arOk_piResult (e := b) har.2
  | .bvar _, har | .fvar _ _, har | .sort _, har | .const _ _, har | .app _ _, har
  | .lam _ _ _, har | .letE _ _ _ _, har | .lit _, har | .proj _ _ _, har => har

private theorem piResult_of_stripPis {n : Nat} :
    ∀ {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.stripPis n = some (bs, body) → body.piResult = e.piResult := by
  induction n with
  | zero =>
    intro e bs body h
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | succ n ih =>
    intro e bs body h
    cases e with
    | forallE d b m =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', body'⟩, hst, hpair⟩ := h
      simp only [Prod.mk.injEq] at hpair
      simp only [Expr.piResult]
      rw [← hpair.2]; exact ih hst
    | _ => simp [Expr.stripPis] at h

private theorem stripPis_add_left {a b : Nat} :
    ∀ {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.stripPis (a + b) = some (bs, body) →
      ∃ bs₁ body₁, e.stripPis a = some (bs₁, body₁) := by
  induction a with
  | zero => intro e _ _ _; exact ⟨[], e, rfl⟩
  | succ a ih =>
    intro e bs body h
    rw [Nat.succ_add] at h
    cases e with
    | forallE d body' m =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', res'⟩, hst', -⟩ := h
      obtain ⟨bs₁, body₁, h1⟩ := ih hst'
      exact ⟨(d, m) :: bs₁, body₁, by simp [Expr.stripPis, h1]⟩
    | _ => simp [Expr.stripPis] at h

/-- Every stored constructor of a stored inductive (basis, native, or modeled) has the same
universe-parameter count as its parent inductive. -/
theorem ctor_lps_len_eq_ind_lps_len {t : Ix.Kernel.RoleTable} {Ec : Ixon.Env} {env : Env .anon}
    (htwf : t.wf = true) (hpin : PreludePinned t) (hdec : Ingress.EnvDecoded Ec)
    (hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c)
    (hstore : Ix.Kernel.Open.StoreInv env)
    (hInd : IndBlockFacts t Ec env) (har : StoreArR env)
    {a : _root_.Address} {cm cb : Ixon.Constant} {ip : Ixon.InductiveProj}
    {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {j : Nat} {ct : Ixon.Constructor}
    {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    {cvC : ConstantVal .anon} {nPc nFj : Nat}
    (ha_canon : a = Core.iprjAddr ip.block ip.idx.toNat)
    (hcm : recordOf Ec a = some cm) (hinfo : cm.info = .iPrj ip)
    (hcb : recordOf Ec ip.block = some cb) (hms : cb.info = .muts ms)
    (hind : ms[ip.idx.toNat]? = some (.indc ind)) (hct : ind.ctors[j]? = some ct)
    (hfindM : env.find? (Core.keyOf t a) = some (.indInfo cvM capsM))
    (hfindC : env.find? (Core.keyOf t (Core.cprjAddr ip.block ip.idx.toNat j)) = some (.ctorInfo cvC nPc nFj))
    (hnl_M : cvM.levelParams.length = ind.lvls.toNat)
    (hnl_C : cvC.levelParams.length = ct.lvls.toNat)
    (hstrip_nPc : (cvC.type.stripPis nPc).isSome = true) :
    cvC.levelParams.length = cvM.levelParams.length := by
  cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) with
  | true =>
    have hmem_res : Core.keyOf t a ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
    have hrole_ok := List.all_eq_true.mp reservedBasisNames_role_mrp (Core.keyOf t a) hmem_res
    cases hk : Core.keyOf t a with
    | role r =>
      rw [hk] at hrole_ok
      have hr_bas : r ∈ TableInhabit.basisRoleOrder := List.mem_of_elem_eq_true hrole_ok
      obtain ⟨a', cm', haddr', hk', hcm'_bas⟩ := basisRole_in_basisStore_mr htwf hpin hr_bas
      have ha_eq : a = a' := Core.keyOf_inj htwf (hk.trans hk'.symm)
      subst ha_eq
      have hcm_eq : cm' = cm := Option.some.inj ((hEc_bas a cm' hcm'_bas).symm.trans hcm)
      subst hcm_eq
      have hpb_bas : Held StoreInhabit.basisStore ip.block := by
        simpa [Held, Ix.Cert.ownerOf, hinfo] using (StoreInhabit.store_usedClosed.1 a cm' hcm'_bas).1
      obtain ⟨cb', hcb'_bas⟩ := Option.isSome_iff_exists.mp hpb_bas
      have hcb_eq : cb' = cb := Option.some.inj ((hEc_bas ip.block cb' hcb'_bas).symm.trans hcb)
      subst hcb_eq
      have hct_lv : ct.lvls.toNat = ind.lvls.toNat :=
        congrArg UInt64.toNat (basisStore_ctor_lvls_eq hcb'_bas hms hind hct)
      omega
    | id _ | aux _ _ => rw [hk] at hrole_ok; cases hrole_ok
  | false =>
    have hcmAt : Ix.Cert.recordAt Ec a = some cm :=
      (recordOf_eq_recordAt_of_decoded hdec a).symm.trans hcm
    obtain ⟨cb', ms', ak, hcbAt', hcb'_i, hak_pos, hak_le, _, hpref, hmems, harm⟩ :=
      hInd.nonBasisBlocks hfindM hres hcmAt hinfo
    have hcb' : recordOf Ec ip.block = some cb' :=
      (recordOf_eq_recordAt_of_decoded hdec ip.block).trans hcbAt'
    have hcb_eq : cb' = cb := Option.some.inj (hcb'.symm.trans hcb); subst cb'
    have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'_i.symm.trans hms); subst ms'
    have hip_lt_ms : ip.idx.toNat < ms.size := (Array.getElem?_eq_some_iff.mp hind).1
    have hip_lt_ak : ip.idx.toNat < ak := (hpref ip.idx.toNat hip_lt_ms).mp ⟨ind, hind⟩
    have hj_lt : j < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hct).1
    obtain ⟨⟨cvM', capsM', hfM', -, -, -⟩, hctors_blk⟩ := hmems ip.idx.toNat hip_lt_ak ind hind
    obtain ⟨cvC', nPc', nFj', hfC', hcal⟩ := hctors_blk j hj_lt
    have hciC_eq : ConstantInfo.ctorInfo cvC' nPc' nFj' = .ctorInfo cvC nPc nFj :=
      Option.some.inj (hfC'.symm.trans hfindC)
    injection hciC_eq with hcvC_eq hnPc_eq hnFj_eq
    subst cvC' nPc' nFj'
    have hcvC_ar : cvC.type.arOk env = true := (har.const hfindC).type.1
    obtain ⟨⟨pbs, body⟩, hst_nPc⟩ := Option.isSome_iff_exists.mp hstrip_nPc
    have hcal_body := hcal pbs body hst_nPc
    have hbody_ar : body.arOk env = true := (arOk_stripPis hcvC_ar hst_nPc).2
    have hT_mem : Core.keyOf t a ∈ (List.range ak).map fun m => Core.keyOf t (Core.iprjAddr ip.block m) := by
      rw [ha_canon]
      exact List.mem_map.mpr ⟨ip.idx.toNat, List.mem_range.mpr hip_lt_ak, rfl⟩
    rcases harm with ⟨rfl, hnat⟩ | ⟨rfl, hcert_ne⟩
    · have hip0 : ip.idx.toNat = 0 := by omega
      have hnc : NativeCtorFlat (Core.keyOf t a) body := by
        rw [ha_canon, hip0]
        exact hnat ind (hip0 ▸ hind) j hj_lt cvC nPc nFj (hip0 ▸ hfindC) pbs body hst_nPc
      obtain ⟨us, hfn⟩ := nativeCtorFlat_piResult_getAppFn hnc
      have hus_eq : us = cvC.levelParams.map .param :=
        constsAtLevels_piResult_getAppFn hcal_body hfn hT_mem
      have hfn_ar : (body.piResult.getAppFn).arOk env = true :=
        arOk_getAppFn (arOk_piResult hbody_ar)
      rw [hfn] at hfn_ar
      simp only [Expr.arOk, hfindM, ConstantInfo.toConstantVal, beq_iff_eq] at hfn_ar
      rw [hus_eq, List.length_map] at hfn_ar
      exact hfn_ar
    · obtain ⟨cert'⟩ := hcert_ne
      obtain ⟨cvC2, nFj2, openedCur, tyC, sC, ords, domNfs, resArgs,
        hfC2, hcr, _, _, htele⟩ := cert'.root_pos ip.idx.toNat hip_lt_ak ind hind j hj_lt
      have hciC2_eq : ConstantInfo.ctorInfo cvC2 cert'.nP nFj2 = .ctorInfo cvC nPc nFj :=
        Option.some.inj (hfC2.symm.trans hfindC)
      injection hciC2_eq with hcvC2_eq hnPc2_eq hnFj2_eq
      subst cvC2 nFj2
      rw [← hnPc2_eq] at hst_nPc hfindC
      obtain ⟨cv0', caps0', _, _, _, hf0', -⟩ := cert'.member_syn 0 cert'.ms_pos
      obtain ⟨rest0', hopen0'⟩ := cert'.fvsP_open cv0' caps0' hf0'
      have hfvsP_ok : ∀ d ∈ cert'.fvsP, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow cert'.nP := by
        have hgo : ∀ (n d0 : Nat) (e : KExpr) (fs : List KExpr) (r : KExpr),
            openPisAtFvars n e d0 = some (fs, r) →
            ∀ x ∈ fs, x.looseBVarsBounded 0 = true ∧ x.fvarsBelow (d0 + n) := by
          intro n
          induction n with
          | zero =>
            intro d0 e fs r hop x hx
            simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
            rw [← hop.1] at hx; cases hx
          | succ n' ih =>
            intro d0 e fs r hop x hx
            cases e with
            | forallE dm bo _ =>
              simp only [openPisAtFvars] at hop
              cases hop' : openPisAtFvars n' (bo.instantiate1 (.fvar d0 dm)) (d0 + 1) with
              | none => rw [hop'] at hop; cases hop
              | some p =>
                rw [hop'] at hop
                simp only [Option.some.injEq, Prod.mk.injEq] at hop
                rw [← hop.1] at hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨rfl, by show d0 < d0 + (n' + 1); omega⟩
                · have h1 := ih (d0 + 1) _ p.1 p.2 hop' x hx'
                  exact ⟨h1.1, by have := h1.2; rwa [show d0 + 1 + n' = d0 + (n' + 1) by omega] at this⟩
            | _ => cases hop
        intro d hd
        simpa [Nat.zero_add] using hgo cert'.nP 0 cv0'.type cert'.fvsP rest0' hopen0' d hd
      have hcvC_fv : cvC.type.hasFvar = false :=
        (hstore.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindC)).1
      have ⟨_, hpiRes⟩ := ctorTeleOk_and_piResult_of_uNestCrest_raw (base := cert'.nP)
        (mHole := ip.idx.toNat) (mLoc := ip.idx.toNat)
        hcvC_fv (by rw [cert'.holes0_len, List.length_map, List.length_range])
        hfvsP_ok
        (fun m hm => by
          have hm' : m < ms.size := by rwa [cert'.holes0_len] at hm
          obtain ⟨_, _, _, _, instM, _, _, _, _, _, hh⟩ := cert'.member_syn m hm'
          exact ⟨instM, hh⟩)
        (by rw [List.length_map, List.length_range]; exact hip_lt_ak)
        rfl
        (by simp [Ix.Kernel.Model.Uniform.PosCtx.hi, Ix.Kernel.Model.Uniform.PosCtx.totalHoles,
              Ix.Kernel.Model.Uniform.PosCtx.k]; omega)
        hcr htele
      have hpi_body : body.piResult = cvC.type.piResult := piResult_of_stripPis hst_nPc
      rw [← hpi_body] at hpiRes
      have hget_name : ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr ip.block i)).getD
          ip.idx.toNat default = Core.keyOf t a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hip_lt_ak,
          Option.map_some, Option.getD_some, ha_canon]
      rw [hget_name] at hpiRes
      have hus_eq : (List.range cert'.bnl).map Level.param = cvC.levelParams.map .param :=
        constsAtLevels_piResult_getAppFn hcal_body hpiRes hT_mem
      have hlen_eq : cert'.bnl = cvC.levelParams.length := by
        have h := congrArg List.length hus_eq
        simpa using h
      obtain ⟨ind', hind', _, hlv_eq, _⟩ := cert'.ms_indc ip.idx.toNat hip_lt_ak
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hind'.symm.trans hind))
      subst hind_eq
      omega

private theorem constsResolve_stripPis {env : Env .anon} :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.constsResolve env = true → e.stripPis n = some (bs, body) →
      (∀ p ∈ bs, p.1.constsResolve env = true) ∧ body.constsResolve env = true
  | 0, e, bs, body, hcr, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact ⟨fun _ hm => (by cases hm), hcr⟩
  | n + 1, .forallE d b _, bs, body, hcr, hst => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body'⟩, hst', hpair⟩ := hst
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    obtain ⟨hbs', hb'⟩ := constsResolve_stripPis hcr.2 hst'
    refine ⟨fun p hp => ?_, hb'⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hcr.1
    · exact hbs' p hp'
  | n + 1, .bvar _, _, _, _, hst | n + 1, .fvar _ _, _, _, _, hst | n + 1, .sort _, _, _, _, hst
  | n + 1, .const _ _, _, _, _, hst | n + 1, .app _ _, _, _, _, hst | n + 1, .lam _ _ _, _, _, _, hst
  | n + 1, .letE _ _ _ _, _, _, _, hst | n + 1, .lit _, _, _, _, hst | n + 1, .proj _ _ _, _, _, _, hst => by
    simp [Expr.stripPis] at hst

private theorem constsResolve_getAppFn_mrp {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → e.getAppFn.constsResolve env = true
  | .app f _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsResolve_getAppFn_mrp (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem constsResolve_getAppArgs_mrp {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f x, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    intro a ha
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact constsResolve_getAppArgs_mrp (e := f) h.1 a hf
    · exact h.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ =>
    fun _ ha => by simp [Expr.getAppArgs] at ha

private theorem constsResolve_lowerBVars {env : Env .anon} (s c : Nat) :
    ∀ {e : KExpr}, e.constsResolve env = true → (e.lowerBVars s c).constsResolve env = true
  | .bvar i, _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | .fvar _ _, h => h
  | .sort _, h | .const _ _, h | .lit _, h => by simpa [Expr.lowerBVars] using h
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_lowerBVars s c h.1, constsResolve_lowerBVars s c h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_lowerBVars s c h.1, constsResolve_lowerBVars s (c + 1) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨constsResolve_lowerBVars s c h.1.1, constsResolve_lowerBVars s c h.1.2⟩,
      constsResolve_lowerBVars s (c + 1) h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_lowerBVars s c h.2⟩

private theorem binderDomAfter_eq_of_stripPis {n : Nat} :
    ∀ {e : KExpr} {bs : List (KExpr × BinderMeta)} {dom body : KExpr} {bm : BinderMeta},
      e.stripPis n = some (bs, .forallE dom body bm) →
      Binding.FamilyFlat.binderDomAfter n e = some dom := by
  induction n with
  | zero =>
    intro e bs dom body bm h
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | succ n ih =>
    intro e bs dom body bm h
    cases e with
    | forallE d b m =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', res'⟩, hst, hpair⟩ := h
      simp only [Prod.mk.injEq] at hpair
      rw [hpair.2] at hst
      simpa only [Binding.FamilyFlat.binderDomAfter, Binding.FamilyFlat.peelForalls] using ih hst
    | _ => simp [Expr.stripPis] at h

private theorem stripPis_of_instantiate1_fvar {n k idx : Nat} {ty : KExpr} :
    ∀ {e : KExpr}, ((e.instantiate1 (.fvar idx ty) k).stripPis n).isSome = true →
      (e.stripPis n).isSome = true := by
  induction n generalizing k with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro e h
    cases e with
    | forallE d b m =>
      simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
      exact ih (k := k + 1) h
    | bvar j =>
      simp only [Expr.instantiate1] at h
      split at h
      · simp [Expr.stripPis] at h
      · split at h <;> simp [Expr.stripPis] at h
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.instantiate1, Expr.stripPis] at h

private theorem stripPis_of_uInstPisWith_fvars {fvs : List KExpr}
    (hfv : ∀ v ∈ fvs, ∃ i ty, v = .fvar i ty) :
    ∀ {e res : KExpr}, Ix.Kernel.Model.Uniform.uInstPisWith fvs e = some res →
      (e.stripPis fvs.length).isSome = true := by
  induction fvs with
  | nil => intro _ _ _; rfl
  | cons v rest ih =>
    intro e res h
    cases e with
    | forallE d b m =>
      simp only [Ix.Kernel.Model.Uniform.uInstPisWith] at h
      obtain ⟨i, ty, rfl⟩ := hfv v (List.mem_cons_self ..)
      have h1 := ih (fun x hx => hfv x (List.mem_cons_of_mem _ hx)) h
      simp only [List.length_cons, Expr.stripPis, Option.isSome_map]
      exact stripPis_of_instantiate1_fvar h1
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Ix.Kernel.Model.Uniform.uInstPisWith] at h

private theorem stripPis_instantiateLevelParams_iff {n : Nat} {ks : List LevelParam} {us : List Level} :
    ∀ {e : KExpr}, ((e.instantiateLevelParams ks us).stripPis n).isSome = (e.stripPis n).isSome := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro e
    cases e with
    | forallE d b m =>
      simp only [Expr.instantiateLevelParams, Expr.stripPis, Option.isSome_map]
      exact ih
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rfl

private theorem stripPis_of_uNestCrest {names : List KKey} {us : List Level}
    {ds holes : List KExpr} {e cur : KExpr}
    (h : Ix.Kernel.Model.Uniform.uNestCrest names us ds holes e = some cur) :
    (e.stripPis ds.length).isSome = true := by
  unfold Ix.Kernel.Model.Uniform.uNestCrest Ix.Kernel.Model.Uniform.uNestCanonCrest at h
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at h
  obtain ⟨e₀, hu, -⟩ := h
  have h1 := stripPis_of_uInstPisWith_fvars (fvs := Ix.Kernel.Model.Uniform.uNestPhs ds.length)
    (fun v hv => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨i, .sort .zero, rfl⟩) hu
  simpa [Ix.Kernel.Model.Uniform.uNestPhs] using h1

private theorem stripPis_of_peelForalls {n : Nat} :
    ∀ {e b : KExpr}, Binding.FamilyFlat.peelForalls n e = some b →
      (e.stripPis n).isSome = true := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro e b h
    cases e with
    | forallE d body m =>
      simp only [Binding.FamilyFlat.peelForalls] at h
      simp only [Expr.stripPis, Option.isSome_map]
      exact ih h
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Binding.FamilyFlat.peelForalls] at h

private theorem stripPis_exprLvEq_isSome {n : Nat} :
    ∀ {e₁ e₂ : KExpr}, ExprLvEq e₁ e₂ → (e₁.stripPis n).isSome = (e₂.stripPis n).isSome := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro e₁ e₂ h
    cases h with
    | forallE _ hb =>
      simp only [Expr.stripPis, Option.isSome_map]
      exact ih hb
    | _ => rfl

private theorem stripPis_exprInstLevels_isSome {n : Nat} {us : List Level} :
    ∀ {e : KExpr}, ((exprInstLevels us e).stripPis n).isSome = (e.stripPis n).isSome := by
  have hwalk : ∀ (k : Nat) (e : KExpr),
      ((exprInstLevelsWalk us e).stripPis k).isSome = (e.stripPis k).isSome := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro e
      cases e with
      | forallE d b m =>
        simp only [exprInstLevelsWalk, Expr.stripPis, Option.isSome_map]
        exact ih b
      | _ => rfl
  intro e
  unfold exprInstLevels
  split
  · rfl
  · exact hwalk n e

private theorem constsResolve_of_exprLvEq {env : Env .anon} {e₁ e₂ : KExpr}
    (h : ExprLvEq e₁ e₂) : e₁.constsResolve env = e₂.constsResolve env := by
  induction h with
  | bvar | sort | const | lit => rfl
  | fvar _ ih => exact ih
  | app _ _ ihf iha => simp only [Expr.constsResolve, ihf, iha]
  | lam _ _ iht ihb | forallE _ _ iht ihb => simp only [Expr.constsResolve, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp only [Expr.constsResolve, iht, ihv, ihb]
  | proj _ ih => simp only [Expr.constsResolve, ih]

private theorem hasFvar_of_exprLvEq {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) :
    e₁.hasFvar = e₂.hasFvar := by
  induction h with
  | bvar | sort | const | lit => rfl
  | fvar _ _ => rfl
  | app _ _ ihf iha => simp only [Expr.hasFvar, ihf, iha]
  | lam _ _ iht ihb | forallE _ _ iht ihb => simp only [Expr.hasFvar, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp only [Expr.hasFvar, iht, ihv, ihb]
  | proj _ ih => exact ih

private theorem looseBVarsBounded_of_exprLvEq {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) :
    ∀ n : Nat, e₁.looseBVarsBounded n = e₂.looseBVarsBounded n := by
  induction h with
  | bvar | sort | const | lit => intro _; rfl
  | fvar _ _ => intro _; rfl
  | app _ _ ihf iha => intro n; simp only [Expr.looseBVarsBounded, ihf n, iha n]
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    intro n; simp only [Expr.looseBVarsBounded, iht n, ihb (n + 1)]
  | letE _ _ _ iht ihv ihb =>
    intro n; simp only [Expr.looseBVarsBounded, iht n, ihv n, ihb (n + 1)]
  | proj _ ih => intro n; exact ih n

private theorem indDataAt_inv_full {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {a : _root_.Address} {i : IndData} (h : indDataAt t E a = some (some i)) :
    ∃ c p cb ms ind, recordOf E a = some c ∧ c.info = .iPrj p ∧ recordOf E p.block = some cb ∧
      cb.info = .muts ms ∧ ms[p.idx.toNat]? = some (.indc ind) ∧
      loadedAt t (fun y => E.blobs.get? y) cb (blockSelf t p.block ms) ind.lvls.toNat
        (mutsRoot ms p.idx.toNat) ind.typ = some i.ty ∧
      i.blk = p.block ∧ i.idx = p.idx.toNat ∧
      i.nl = ind.lvls.toNat ∧ i.np = ind.params.toNat ∧
      i.ni = ind.indices.toNat ∧ i.nctors = ind.ctors.size := by
  unfold indDataAt at h
  cases hc : recordOf E a with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h; simp only at h
    cases hci : c.info with
    | iPrj p =>
      simp only [hci] at h
      cases hcb : recordOf E p.block with
      | none => simp [hcb] at h
      | some cb =>
        rw [hcb] at h; simp only at h
        cases hcbi : cb.info with
        | muts ms =>
          simp only [hcbi] at h
          cases hm : ms[p.idx.toNat]? with
          | none => simp [hm] at h
          | some m =>
            cases m with
            | indc ind =>
              simp only [hm] at h
              cases hr : loadedAt t (fun y => E.blobs.get? y) cb (blockSelf t p.block ms)
                  ind.lvls.toNat (mutsRoot ms p.idx.toNat) ind.typ with
              | none => rw [hr] at h; simp at h
              | some ty =>
                rw [hr] at h; simp only [Option.some.injEq] at h; subst h
                exact ⟨c, p, cb, ms, ind, rfl, hci, hcb, hcbi, hm, hr, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | defn _ | recr _ => simp [hm] at h
        | _ => simp [hcbi] at h
    | _ => simp [hci] at h

/-- Combine finitely many `Eventually` bounds over `0 ..< n` into one common fuel `f`. -/
theorem exists_common_fuel_fin (n : Nat) (P : Nat → Nat → Prop)
    (hmono : ∀ k < n, ∀ f₁ f₂, f₁ ≤ f₂ → P k f₁ → P k f₂)
    (hev : ∀ k < n, ∃ f, P k f) :
    ∃ f, ∀ k < n, P k f := by
  induction n with
  | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨f₁, hf₁⟩ := ih
      (fun k hk => hmono k (Nat.lt_succ_of_lt hk))
      (fun k hk => hev k (Nat.lt_succ_of_lt hk))
    obtain ⟨f₂, hf₂⟩ := hev m (Nat.lt_succ_self m)
    refine ⟨max f₁ f₂, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hmono k (Nat.lt_succ_of_lt hlt) f₁ (max f₁ f₂) (Nat.le_max_left _ _) (hf₁ k hlt)
    · exact hmono k (Nat.lt_succ_self k) f₂ (max f₁ f₂) (Nat.le_max_right _ _) hf₂

/-! ## Section 2: `ModeledRecsEntryTyped` and `extract_obs_and_typed` -/

/-- Per-constructor metadata and typing bundle for constructor `j` of recursor entry `k`. -/
structure ModeledRecRuleTyped (t : Ix.Kernel.RoleTable) (E₀ Ec : Ixon.Env) (env : Env .anon)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (np bnl off : Nat) (k : Nat) (rc : Ixon.Recursor)
    (pInfo : IndData) (indM : Ixon.Inductive) (Rty : KExpr) (selfOff : Nat)
    (bodies : List KExpr) (j : Nat) (ru : Ixon.RecursorRule) : Type where
  ct : Ixon.Constructor
  cty : KExpr
  cnp : Nat
  hct : indM.ctors[j]? = some ct
  hru_nf : ru.fields.toNat = ct.fields.toNat
  hctor_E₀ : ctorAt t E₀ pInfo.blk pInfo.idx j = some (cty, cnp)
  hctor_Ec : ctorAt t Ec pInfo.blk pInfo.idx j = some (cty, cnp)
  hcnp_eq : cnp = pInfo.np
  cvC : ConstantVal .anon
  nPc : Nat
  nFj : Nat
  hfindC : env.find? (Core.keyOf t (Core.cprjAddr pInfo.blk pInfo.idx j)) =
    some (.ctorInfo cvC nPc nFj)
  hcvC_pos : cvC.levelParams = List.range cvC.levelParams.length
  hcvC_nl_ct : cvC.levelParams.length = ct.lvls.toNat
  hnPc_eq : nPc = pInfo.np
  hnFj_eq : nFj = ct.fields.toNat
  hcvC_lvEq : ExprLvEq cvC.type cty
  hcty_fv : cty.hasFvar = false
  hcty_lb : cty.looseBVarsBounded 0 = true
  hcty_cr : cty.constsResolve env = true
  rhs : KExpr
  cb_r : KExpr
  gen : KExpr
  hld : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
    (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs
  hcb : bodies[j]? = some cb_r
  hgen : ruleGenPos Rty np rs.size (rc.minors.toNat) (selfOff + j) ru.fields.toNat
    (elimLevel off) cb_r = some gen
  hwrap_rule : WrapRel env.find? (invPosOf (recLevelParams bnl off) gen)
    (invPosOf (recLevelParams bnl off) rhs)
  hlet_rhs : letFree (invPosOf (recLevelParams bnl off) rhs) = true
  hannot_rhs : Ix.Kernel.Rules.Annot 0 (invPosOf (recLevelParams bnl off) rhs)
    (invPosOf (recLevelParams bnl off) rhs)
  hrhs_fv : rhs.hasFvar = false
  hrhs_lb : rhs.looseBVarsBounded 0 = true
  hrhs_lpd : rhs.allLevelParamsDefined (List.range (bnl + off)) = true
  hrhs_lf : letFree rhs = true

/-- Per-recursor typed observation record at common fuel `f` over target store `Ec`. -/
structure ModeledRecsEntryTyped (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R_use Ec : Ixon.Env) (env : Env .anon)
    (ib rb : _root_.Address) (cib crb : Ixon.Constant)
    (msB rs : Array Ixon.MutConst) (lim : Option Nat)
    (obs : ModeledRecsObsData calls t E₀ R_use ib rb cib crb msB rs lim)
    (f k : Nat) (rc : Ixon.Recursor) : Type where
  e : ModeledRecEntryObs calls t E₀ obs.R' ib rb cib crb msB rs obs.np obs.bnl obs.off lim
    obs.flat obs.fop obs.tot k rc
  cm : Ixon.Constant
  ip : Ixon.InductiveProj
  cbM : Ixon.Constant
  msM : Array Ixon.MutConst
  indM : Ixon.Inductive
  hcm₀ : recordOf E₀ e.paddr = some cm
  hcmEc : recordOf Ec e.paddr = some cm
  hcm_info : cm.info = .iPrj ip
  hblk_eq : e.pInfo.blk = ip.block
  hidx_eq : e.pInfo.idx = ip.idx.toNat
  hpaddr_canon : e.paddr = Core.iprjAddr e.pInfo.blk e.pInfo.idx
  hcbM₀ : recordOf E₀ e.pInfo.blk = some cbM
  hcbMEc : recordOf Ec e.pInfo.blk = some cbM
  hcbM_muts : cbM.info = .muts msM
  hmsM_at : msM[e.pInfo.idx]? = some (.indc indM)
  hpInfo_nl : e.pInfo.nl = indM.lvls.toNat
  hpInfo_np : e.pInfo.np = indM.params.toNat
  hpInfo_ni : e.pInfo.ni = indM.indices.toNat
  hpInfo_nctors : e.pInfo.nctors = indM.ctors.size
  cvM : ConstantVal .anon
  capsM : IndCaps .anon
  hfindM : env.find? (Core.keyOf t e.paddr) = some (.indInfo cvM capsM)
  hcvM_lps : cvM.levelParams = List.range e.pInfo.nl
  hcvM_lvEq : ExprLvEq cvM.type e.pInfo.ty
  hpInfo_cr : e.pInfo.ty.constsResolve env = true
  hek_lvls_len : e.ek.levels.length = e.pInfo.nl
  hRty_Ec : recTypeAt (ReconView.ofStore t Ec) f obs.flat obs.off obs.np k = some e.Rty
  hbodies_Ec : ruleBodies (ReconView.ofStore t Ec) f obs.flat obs.fop (recAddrs rb rs)
    obs.np rs.size obs.tot e.ek.levels ((List.range rc.lvls.toNat).map .param)
    e.ek.aux e.ek.params (elimLevel obs.off) e.pInfo.blk e.pInfo.idx e.selfOff
    (List.range e.pInfo.nctors) = some e.bodies
  hselfOff_Ec : ctorsBefore (ReconView.ofStore t Ec) obs.flat k = some e.selfOff
  hpInfo_Ec : indDataAt t Ec e.paddr = some (some e.pInfo)
  hcv_check : ConstantValCheckJ rulesJ env
    ⟨Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), recLevelParams obs.bnl obs.off,
      invPosOf (recLevelParams obs.bnl obs.off) e.ty⟩
    ⟨Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), recLevelParams obs.bnl obs.off,
      invPosOf (recLevelParams obs.bnl obs.off) e.ty⟩
  hty_ar : e.ty.arOk env = true
  hty_cr : e.ty.constsResolve env = true
  hwrap_raw : WrapRel env.find? e.Rty e.ty
  hwrap_ty : WrapRel env.find? (invPosOf (recLevelParams obs.bnl obs.off) e.Rty)
    (invPosOf (recLevelParams obs.bnl obs.off) e.ty)
  hlet_ty : letFree (invPosOf (recLevelParams obs.bnl obs.off) e.ty) = true
  hrule_typed : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ModeledRecRuleTyped t E₀ Ec env rb crb rs obs.np obs.bnl obs.off k rc
      e.pInfo indM e.Rty e.selfOff e.bodies j ru

/-- Combined Stage-1 observation + typing payload for a checked modeled recursor block `rb`. -/
structure ModeledRecsObsBundle (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R_use Ec : Ixon.Env) (env : Env .anon)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (lim : Option Nat) : Type where
  ib : _root_.Address
  cib : Ixon.Constant
  msB : Array Ixon.MutConst
  hib_held : Held R_use ib
  hcib₀ : recordOf E₀ ib = some cib
  hcibEc : recordOf Ec ib = some cib
  hmsB : cib.info = .muts msB
  obs : ModeledRecsObsData calls t E₀ R_use ib rb cib crb msB rs lim
  hR'_Ec : ∀ y c, recordOf obs.R' y = some c → recordOf Ec y = some c
  f : Nat
  hfop_Ec : flatOwnParams (ReconView.ofStore t Ec) obs.flat = some obs.fop
  htot_Ec : flatTotalCtors (ReconView.ofStore t Ec) obs.flat = some obs.tot
  entries : ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
    ModeledRecsEntryTyped calls t E₀ R_use Ec env ib rb cib crb msB rs lim obs f k rc

/-- **Stage 1A**: Run `Decl.check_family_obs_of_rprj` on member `0` of `rb`, lift all
`ReconView.ofStore t E₀` observations to `ReconView.ofStore t Ec` at a single common fuel `f`,
and extract per-recursor typing, `WrapRel`, `ExprLvEq`, and arity/resolution facts. -/
theorem extract_obs_and_typed {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_use Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hrs_pos : 0 < rs.size)
    (hmem : ∀ k < rs.size, Claim.MemberCheckedLimAt calls bAddr t rb rs k lim)
    (hused₀ : Decl.UsedRefsStored t env crb)
    (hfresh : ∀ x, Typing.ConstAddrOf rb crb x → env.find? (Core.keyOf t x) = none)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hR_par : StoreIndParamsOk E₀ (Held R_use))
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    Nonempty (ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim) := by
  have hgood := hst.good env lim
  have hbd : Bounded calls := hgood.2
  have hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c :=
    fun y c hy => hst.held hy
  have hE₀_Ec_blob : ∀ y b, E₀.blobs.get? y = some b → Ec.blobs.get? y = some b :=
    fun y b hb => hst.runBlob y b hb
  have hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c :=
    fun y c hy => hR_le_Ec y c (hR_bas y c hy)
  -- 1. Extract `obs : ModeledRecsObsData` from `hmem 0 hrs_pos` via `check_family_obs_of_rprj`
  obtain ⟨rc0, hrc0_eq⟩ := hfr.recrs (rs[0]'hrs_pos) (by simp)
  have hrc0 : rs[0]? = some (.recr rc0) := by rw [Array.getElem?_eq_getElem hrs_pos, hrc0_eq]
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc_v, x_members, x_block, ap, ptr, v_ci, r_chk,
    cs_pa, cs_ci, cs_chk, hmems_pa, hblk_pa, ev_pa, -, -, hrc_pre, -,
    ev_ci, -, hsub_ci, hld_ci, ev_chk, -, hsub_chk⟩ := hmem 0 hrs_pos
  obtain ⟨b_blk, hb_blk, hblk_ix⟩ := hblk_pa
  obtain ⟨-, -, -, mc0, a_m0, hmc0, ha_m0, hixa_m0⟩ :=
    Ingress.projection_addr_spec hmems_pa hb_blk ev_pa
  have hmc0_eq : mc0 = .recr rc0 := by
    rw [Nat.cast_zero, ZMod.val_zero, Array.getElem?_toList] at hmc0
    exact Option.some.inj (hmc0.symm.trans hrc0)
  subst hmc0_eq
  have hx_addr : Core.BaseSeams.addr h_pre ap (IxVM.V05.memberAddr rb 0 (.recr rc0)) := by
    refine ⟨a_m0, ha_m0, ?_⟩
    rw [hixa_m0, Nat.cast_zero, ZMod.val_zero, hblk_ix]
    exact (LoadedReads.memberAddr_eq_projAddr rb 0 (.recr rc0)).symm
  have hm0_rec : recordOf E₀ (IxVM.V05.memberAddr rb 0 (.recr rc0)) = some (memberProjection rb 0 (.recr rc0)) :=
    hfr.members 0 (.recr rc0) hrc0
  have hRefsHeld : ∀ y, Typing.UsedRef E₀ rb y → Held R_use y := by
    intro y hy
    obtain ⟨c', i, hc', hi, hget_i⟩ := hy
    have hc'_eq : c' = crb := Option.some.inj (hc'.symm.trans hfr.record)
    subst c'
    have hstored_y := hused₀ i hi y (by rwa [Array.getElem?_toList])
    exact hR_env y (Option.isSome_iff_exists.mpr hstored_y)
  have hrprj0 : (memberProjection rb 0 (.recr rc0)).info = .rPrj ⟨(0 : Nat).toUInt64, rb⟩ := rfl
  obtain ⟨-, ca, ib, t0, cib, ct0, msB, j0, ind0, cs_fam,
      hca, -, hcib₀, hmsB, -, hct0, hiprj_t0, href_t0, -, -, hobs_fn⟩ :=
    Decl.check_family_obs_of_rprj ht htwf hS hH hbd hR_agree hR_cl hR_lv hR_par hst
      hrc_pre hx_addr hm0_rec hrprj0 ev_ci hld_ci ev_chk hsub_ci hsub_chk hRefsHeld
  have hib_held : Held R_use ib := by
    have ht0_held : Held R_use t0 := hRefsHeld t0 href_t0
    obtain ⟨ct0', hct0R⟩ := Option.isSome_iff_exists.mp ht0_held
    have heq : ct0' = ct0 := hR_agree t0 ct0' ct0 hct0R hct0
    subst ct0'
    simpa [Held, Ix.Cert.ownerOf, hiprj_t0] using (hR_cl.1 t0 ct0 hct0R).1
  have hca_eq : ca = crb := Option.some.inj (hca.symm.trans hfr.record); subst ca
  obtain ⟨obs⟩ := hobs_fn hfr
  have hR'_Ec : ∀ y c, recordOf obs.R' y = some c → recordOf Ec y = some c := by
    intro y c hy
    rcases obs.R'_rec_cases y c hy with hRu | ⟨rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl⟩
    · exact hR_le_Ec y c hRu
    · exact hE₀_Ec y c hfr.record
    · exact hE₀_Ec _ _ (hfr.members i m hm)
  -- 2. Lift `ReconView.ofStore t E₀` evaluations to `ReconView.ofStore t Ec`
  have hV_le : (ReconView.ofStore t E₀).LeOn (fun _ => True) (ReconView.ofStore t Ec) :=
    FamilyRecon.reconOfStore_le hE₀_Ec hE₀_Ec_blob
  have hV_cl : (ReconView.ofStore t E₀).ClosedOn (fun _ => True) :=
    FamilyRecon.ReconView.closedOn_true _
  have hfop_Ec : flatOwnParams (ReconView.ofStore t Ec) obs.flat = some obs.fop :=
    FamilyRecon.flatOwnParams_leOn hV_le obs.flat obs.fop (fun e _ => FamilyRecon.rEntryAt_univ _ e) obs.fop_eq
  have htot_Ec : flatTotalCtors (ReconView.ofStore t Ec) obs.flat = some obs.tot := by
    -- `flatTotalCtors V es = ctorsBefore V es es.length` or lift directly
    have hgo : ∀ (es : List FlatEntry) (n : Nat),
        flatTotalCtors (ReconView.ofStore t E₀) es = some n →
        flatTotalCtors (ReconView.ofStore t Ec) es = some n := by
      intro es
      induction es with
      | nil => intro _ h; exact h
      | cons e rest ih =>
        intro n h
        simp only [flatTotalCtors] at h ⊢
        cases hi : (ReconView.ofStore t E₀).ind e.addr with
        | none => rw [hi] at h; cases h
        | some opt =>
          rw [hi] at h
          have hi' := hV_le.ind e.addr opt trivial hi
          rw [hi']
          cases opt with
          | none => cases h
          | some info =>
            cases ht' : flatTotalCtors (ReconView.ofStore t E₀) rest with
            | none => rw [ht'] at h; cases h
            | some m =>
              rw [ht'] at h; rw [ih m ht']; exact h
    exact hgo obs.flat obs.tot obs.tot_eq
  -- Extract raw entries via choice so all `k < rs.size` share one `ModeledRecEntryObs`
  have hrec_at : ∀ k < rs.size, ∃ rc, rs[k]? = some (.recr rc) := by
    intro k hk
    obtain ⟨rc, hrc⟩ := hfr.recrs (rs[k]'hk) (by simp)
    exact ⟨rc, by rw [Array.getElem?_eq_getElem hk, hrc]⟩
  let rcOf (k : Nat) (hk : k < rs.size) : Ixon.Recursor := Classical.choose (hrec_at k hk)
  have hrcOf : ∀ k (hk : k < rs.size), rs[k]? = some (.recr (rcOf k hk)) :=
    fun k hk => Classical.choose_spec (hrec_at k hk)
  let eOf (k : Nat) (hk : k < rs.size) :
      ModeledRecEntryObs calls t E₀ obs.R' ib rb cib crb msB rs obs.np obs.bnl obs.off lim
        obs.flat obs.fop obs.tot k (rcOf k hk) :=
    Classical.choice (obs.recs k (rcOf k hk) (hrcOf k hk))
  -- 3. Common fuel `f` over all `k < rs.size` for both `recTypeAt` and `ruleBodies` at `Ec`
  have hcommon_fuel : ∃ f, ∀ k (hk : k < rs.size),
      recTypeAt (ReconView.ofStore t Ec) f obs.flat obs.off obs.np k = some (eOf k hk).Rty ∧
      ruleBodies (ReconView.ofStore t Ec) f obs.flat obs.fop (recAddrs rb rs)
        obs.np rs.size obs.tot (eOf k hk).ek.levels ((List.range (rcOf k hk).lvls.toNat).map .param)
        (eOf k hk).ek.aux (eOf k hk).ek.params (elimLevel obs.off)
        (eOf k hk).pInfo.blk (eOf k hk).pInfo.idx (eOf k hk).selfOff
        (List.range (eOf k hk).pInfo.nctors) = some (eOf k hk).bodies := by
    have hP_mono : ∀ k < rs.size, ∀ f₁ f₂, f₁ ≤ f₂ →
        (∀ hk : k < rs.size,
          recTypeAt (ReconView.ofStore t Ec) f₁ obs.flat obs.off obs.np k = some (eOf k hk).Rty ∧
          ruleBodies (ReconView.ofStore t Ec) f₁ obs.flat obs.fop (recAddrs rb rs)
            obs.np rs.size obs.tot (eOf k hk).ek.levels ((List.range (rcOf k hk).lvls.toNat).map .param)
            (eOf k hk).ek.aux (eOf k hk).ek.params (elimLevel obs.off)
            (eOf k hk).pInfo.blk (eOf k hk).pInfo.idx (eOf k hk).selfOff
            (List.range (eOf k hk).pInfo.nctors) = some (eOf k hk).bodies) →
        (∀ hk : k < rs.size,
          recTypeAt (ReconView.ofStore t Ec) f₂ obs.flat obs.off obs.np k = some (eOf k hk).Rty ∧
          ruleBodies (ReconView.ofStore t Ec) f₂ obs.flat obs.fop (recAddrs rb rs)
            obs.np rs.size obs.tot (eOf k hk).ek.levels ((List.range (rcOf k hk).lvls.toNat).map .param)
            (eOf k hk).ek.aux (eOf k hk).ek.params (elimLevel obs.off)
            (eOf k hk).pInfo.blk (eOf k hk).pInfo.idx (eOf k hk).selfOff
            (List.range (eOf k hk).pInfo.nctors) = some (eOf k hk).bodies) := by
      intro k hk f₁ f₂ hle h1 hk'
      have hV_refl : (ReconView.ofStore t Ec).LeOn (fun _ => True) (ReconView.ofStore t Ec) :=
        FamilyRecon.reconOfStore_le (fun _ _ h => h) (fun _ _ h => h)
      have hV_clEc : (ReconView.ofStore t Ec).ClosedOn (fun _ => True) :=
        FamilyRecon.ReconView.closedOn_true _
      exact ⟨FamilyRecon.recTypeAt_leOn hV_refl hV_clEc hle (fun e _ => FamilyRecon.rEntryAt_univ _ e) (h1 hk').1,
             FamilyRecon.ruleBodies_leOn hV_refl hV_clEc hle trivial (fun p _ => FamilyRecon.rKeysAt_univ _ p) _ _ (h1 hk').2⟩
    have hP_ev : ∀ k < rs.size, ∃ f, ∀ hk : k < rs.size,
        recTypeAt (ReconView.ofStore t Ec) f obs.flat obs.off obs.np k = some (eOf k hk).Rty ∧
        ruleBodies (ReconView.ofStore t Ec) f obs.flat obs.fop (recAddrs rb rs)
          obs.np rs.size obs.tot (eOf k hk).ek.levels ((List.range (rcOf k hk).lvls.toNat).map .param)
          (eOf k hk).ek.aux (eOf k hk).ek.params (elimLevel obs.off)
          (eOf k hk).pInfo.blk (eOf k hk).pInfo.idx (eOf k hk).selfOff
          (List.range (eOf k hk).pInfo.nctors) = some (eOf k hk).bodies := by
      intro k hk
      obtain ⟨f₁, hf₁⟩ := (eOf k hk).Rty_ev
      obtain ⟨f₂, hf₂⟩ := (eOf k hk).bodies_ev
      refine ⟨max f₁ f₂, fun hk' => ?_⟩
      exact ⟨FamilyRecon.recTypeAt_leOn hV_le hV_cl (Nat.le_refl _) (fun e _ => FamilyRecon.rEntryAt_univ _ e)
               (hf₁ (max f₁ f₂) (Nat.le_max_left _ _)),
             FamilyRecon.ruleBodies_leOn hV_le hV_cl (Nat.le_refl _) trivial (fun p _ => FamilyRecon.rKeysAt_univ _ p)
               _ _ (hf₂ (max f₁ f₂) (Nat.le_max_right _ _))⟩
    obtain ⟨f, hf⟩ := exists_common_fuel_fin rs.size _ hP_mono hP_ev
    exact ⟨f, fun k hk => hf k hk hk⟩
  obtain ⟨f, hf_all⟩ := hcommon_fuel
  -- 4. First pass over all `k < rs.size`: `ConstantValCheckJ`, `e.ty.{arOk,constsResolve}`,
  --    `e.paddr` lookup, `cvM`, `ExprLvEq cvM.type e.pInfo.ty`, and `e.ek.params` resolution.
  let cS : Core.ScopedCtx := (Core.Ctx.mk Ec env t lim).stored
  have hagree_used : ∀ a : _root_.Address, (∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some a) →
      cS.κ a = Core.keyOf t a ∧ Core.ProjPermitted cS.κ a := by
    intro a ⟨i, hi, hget⟩
    obtain ⟨ci, hci⟩ := hused₀ i hi a hget
    exact ⟨Core.Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) hci,
           Core.Ctx.stored_projPermitted_of_find (c := ⟨Ec, env, t, lim⟩) hci⟩
  have hef : CoreEnvFacts cS.toCtx :=
    Decl.FoldStoreInv.toCoreEnvFacts (c := ⟨Ec, env, t, lim⟩) hC.foldStore hC.tableWf hC.companions
  have hcv_all : ∀ k (hk : k < rs.size),
      ConstantValCheckJ rulesJ env
        ⟨Core.keyOf t (IxVM.V05.memberAddr rb k (.recr (rcOf k hk))), recLevelParams obs.bnl obs.off,
          invPosOf (recLevelParams obs.bnl obs.off) (eOf k hk).ty⟩
        ⟨Core.keyOf t (IxVM.V05.memberAddr rb k (.recr (rcOf k hk))), recLevelParams obs.bnl obs.off,
          invPosOf (recLevelParams obs.bnl obs.off) (eOf k hk).ty⟩ := by
    intro k hk
    have hfr_k : env.find? (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr (rcOf k hk)))) = none :=
      hfresh (IxVM.V05.memberAddr rb k (.recr (rcOf k hk)))
        (Or.inr ⟨rs, k, .recr (rcOf k hk), hfr.muts, hrcOf k hk, Or.inl rfl⟩)
    exact Decl.check_family_rec_cvCheck obs (hrcOf k hk) (eOf k hk) (c := cS) rfl rfl
      hagree_used hfr_k hC.store hC.thmLevels hC.storeArR.toStoreAr hef hC.loads
      (CoreGood.ofRaw hgood (fun _ _ => trivial))
  have hty_arRes_all : ∀ k (hk : k < rs.size),
      (eOf k hk).ty.arOk env = true ∧ (eOf k hk).ty.constsResolve env = true := by
    intro k hk
    have hres := Ix.Kernel.Model.arRes_of_cvCheck (hcv_all k hk)
    dsimp only at hres
    refine ⟨?_, ?_⟩
    · simpa only [invPosOf, arOk_instantiateLevelParams] using hres.1
    · simpa only [Decl.invPosOf_constsResolve] using hres.2
  -- Extract per-`k` `indDataAt_inv`, `cvM`, `ExprLvEq`, and `e.ek.levels.length = e.pInfo.nl`
  have hmeta_all : ∀ k (hk : k < rs.size),
      ∃ (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (cbM : Ixon.Constant)
        (msM : Array Ixon.MutConst) (indM : Ixon.Inductive)
        (cvM : ConstantVal .anon) (capsM : IndCaps .anon),
        recordOf E₀ (eOf k hk).paddr = some cm ∧
        recordOf Ec (eOf k hk).paddr = some cm ∧
        cm.info = .iPrj ip ∧
        (eOf k hk).pInfo.blk = ip.block ∧
        (eOf k hk).pInfo.idx = ip.idx.toNat ∧
        (eOf k hk).paddr = Core.iprjAddr (eOf k hk).pInfo.blk (eOf k hk).pInfo.idx ∧
        recordOf E₀ (eOf k hk).pInfo.blk = some cbM ∧
        recordOf Ec (eOf k hk).pInfo.blk = some cbM ∧
        cbM.info = .muts msM ∧
        msM[(eOf k hk).pInfo.idx]? = some (.indc indM) ∧
        (eOf k hk).pInfo.nl = indM.lvls.toNat ∧
        (eOf k hk).pInfo.np = indM.params.toNat ∧
        (eOf k hk).pInfo.ni = indM.indices.toNat ∧
        (eOf k hk).pInfo.nctors = indM.ctors.size ∧
        env.find? (Core.keyOf t (eOf k hk).paddr) = some (.indInfo cvM capsM) ∧
        cvM.levelParams = List.range (eOf k hk).pInfo.nl ∧
        ExprLvEq cvM.type (eOf k hk).pInfo.ty ∧
        (eOf k hk).pInfo.ty.constsResolve env = true ∧
        (eOf k hk).ek.levels.length = (eOf k hk).pInfo.nl := by
    intro k hk
    set e := eOf k hk
    obtain ⟨cm, ip, cbM, msM, indM, hcm₀, hcm_i, hcbM₀, hcbM_m, hmsM_at, -, hblk, hidx, hnl, hnp, hni, hnc⟩ :=
      indDataAt_inv_full e.pInfo_at
    have hty_ar := (hty_arRes_all k hk).1
    have hty_cr := (hty_arRes_all k hk).2
    have hmaj_ar : e.maj_dom.arOk env = true := by
      have h1 := (arOk_stripPis hty_ar e.maj_strip).2
      simp only [Expr.arOk, Bool.and_eq_true] at h1
      exact h1.1
    have hmaj_cr : e.maj_dom.constsResolve env = true := by
      have h1 := (constsResolve_stripPis hty_cr e.maj_strip).2
      simp only [Expr.constsResolve, Bool.and_eq_true] at h1
      exact h1.1
    have hfn_cr : e.maj_dom.getAppFn.constsResolve env = true :=
      constsResolve_getAppFn_mrp hmaj_cr
    rw [e.maj_fn] at hfn_cr
    have hfind_some : (env.find? (Core.keyOf t e.paddr)).isSome = true := by
      simpa [Expr.constsResolve] using hfn_cr
    obtain ⟨cvM, capsM, hfindM, hcvM_nl⟩ :=
      ind_find_and_nl_of_paddr_load_obs hS hbd hC.loads hgood hcm₀ hcm_i hcbM₀ hcbM_m hmsM_at
        e.paddr_load_obs hfind_some
    have hcvM_pos : cvM.levelParams = List.range cvM.levelParams.length :=
      hC.indBlocks.ind_pos_lps hfindM
    have hcvM_lps : cvM.levelParams = List.range e.pInfo.nl := by
      rw [hcvM_pos, hcvM_nl, hnl]
    have hcvM_lvEq : ExprLvEq cvM.type e.pInfo.ty :=
      ind_exprLvEq_of_paddr_load_obs hC.loads hgood hfindM hcvM_pos e.paddr_load_obs
    have hpInfo_cr : e.pInfo.ty.constsResolve env = true := by
      rw [← constsResolve_of_exprLvEq hcvM_lvEq]
      exact (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindM)).2.2.1
    have hfn_ar : e.maj_dom.getAppFn.arOk env = true := arOk_getAppFn hmaj_ar
    rw [e.maj_fn] at hfn_ar
    have hek_lvls_len : e.ek.levels.length = e.pInfo.nl := by
      simp only [Expr.arOk, hfindM, ConstantInfo.toConstantVal, beq_iff_eq] at hfn_ar
      rw [e.ek_levels]; omega
    have hcanon := iprj_canon_and_indKeyAt_of_prov_mr htwf hpin hR_agree hR_bas hprov
      hfind_some (Binding.FamilyFlat.keyAddr_keyOf htwf e.paddr) hcm₀ hcm_i hcbM₀ hcbM_m hmsM_at
    exact ⟨cm, ip, cbM, msM, indM, cvM, capsM,
      hcm₀, hE₀_Ec _ _ hcm₀, hcm_i, hblk, hidx, by rw [hblk, hidx]; exact hcanon.1,
      hblk ▸ hcbM₀, hE₀_Ec _ _ (hblk ▸ hcbM₀), hcbM_m, hidx ▸ hmsM_at,
      hnl, hnp, hni, hnc, hfindM, hcvM_lps, hcvM_lvEq, hpInfo_cr, hek_lvls_len⟩
  -- 5. Prove `e.Rty.constsResolve env = true` for all `k < rs.size`, hence `WrapRel` and `check_family_rec_typed`!
  have hflat_cr_E₀ : ∀ ef ∈ obs.flat,
      (env.find? ((ReconView.ofStore t E₀).key ef.addr)).isSome = true ∧
      (∀ s ∈ ef.params, s.constsResolve env = true) ∧
      (∀ indD, (ReconView.ofStore t E₀).ind ef.addr = some (some indD) →
        indD.ty.constsResolve env = true ∧
        ∀ j cty np, (ReconView.ofStore t E₀).ctor indD.blk indD.idx j = some (cty, np) →
          (env.find? ((ReconView.ofStore t E₀).key ((ReconView.ofStore t E₀).ctorAddr indD.blk indD.idx j))).isSome = true ∧
          cty.constsResolve env = true) := by
    intro ef hef
    obtain ⟨k, hk_fl, rfl⟩ := List.getElem_of_mem hef
    have hk : k < rs.size := obs.flat_len ▸ hk_fl
    set e := eOf k hk
    have hef_eq : obs.flat[k]'hk_fl = e.ek :=
      Option.some.inj ((List.getElem?_eq_getElem hk_fl).symm.trans e.ek_at)
    rw [hef_eq]
    obtain ⟨cm, ip, cbM, msM, indM, cvM, capsM, hcm₀, hcmEc, hcm_i, hblk, hidx, hpaddr_canon,
      hcbM₀, hcbMEc, hcbM_m, hmsM_at, hnl, hnp, hni, hnc, hfindM, hcvM_lps, hcvM_lvEq,
      hpInfo_cr, hek_lvls_len⟩ := hmeta_all k hk
    have hkey_find : (env.find? (Core.keyOf t e.ek.addr)).isSome = true := by
      rw [e.ek_addr, hfindM]; rfl
    have hparams_cr : ∀ s ∈ e.ek.params, s.constsResolve env = true := by
      intro s hs
      cases haux : e.ek.aux with
      | false =>
        have hk_os : k < obs.os.length := (obs.flat_aux_iff k e.ek e.ek_at).mp haux
        have hk_msB : k < msB.size := obs.os_len ▸ hk_os
        -- Wait: `obs.flat_orig_at` needs `msB[k]? = some (.indc ind)` — from `obs.os_eq` + `obs.flat_take_os`
        -- Even simpler: `e.ek.params = []` because `obs.flat_take_os` + `obs.os_eq`!
        have hek_in_os : e.ek ∈ obs.os := by
          have h1 : (obs.flat.take obs.os.length)[k]? = some e.ek := by
            rw [List.getElem?_take_of_lt hk_os]; exact e.ek_at
          rw [obs.flat_take_os] at h1
          exact List.mem_of_getElem? h1
        have hnil : ∀ (addrs : List _root_.Address) (es : List FlatEntry),
            Binding.FamilyFlat.originals (FlatView.ofStore t E₀) obs.off addrs = some es →
            ∀ x ∈ es, x.params = [] := by
          intro addrs
          induction addrs with
          | nil =>
            intro es h x hx; simp only [Binding.FamilyFlat.originals, Option.some.injEq] at h
            subst h; cases hx
          | cons a rest ih =>
            intro es h x hx
            simp only [Binding.FamilyFlat.originals] at h
            cases hci : (FlatView.ofStore t E₀).ci a with
            | none => rw [hci] at h; cases h
            | some opt =>
              rw [hci] at h
              cases opt with
              | none => cases h
              | some info =>
                cases hrest : Binding.FamilyFlat.originals (FlatView.ofStore t E₀) obs.off rest with
                | none => rw [hrest] at h; cases h
                | some es' =>
                  rw [hrest] at h; injection h with h; subst h
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · rfl
                  · exact ih es' hrest x hx'
        rw [hnil _ obs.os obs.os_eq e.ek hek_in_os] at hs
        cases hs
      | true =>
        obtain ⟨ty_r, d_r, info_r, hty_r, hd_r, -, -, hpar_r⟩ :=
          obs.flat_record_aux.2.2 k (rcOf k hk) e.ek (hrcOf k hk) e.ek_at
        have hty_eq : ty_r = e.ty := Option.some.inj (hty_r.symm.trans e.ty_loaded)
        subst hty_eq
        have hsum_eq : (rcOf k hk).params.toNat + (rcOf k hk).motives.toNat +
            (rcOf k hk).minors.toNat + (rcOf k hk).indices.toNat =
            obs.np + rs.size + obs.tot + e.pInfo.ni := by
          rw [e.params_eq, e.motives_eq, e.minors_eq, e.indices_eq]
        rw [hsum_eq] at hd_r
        have hd_eq : d_r = e.maj_dom :=
          Option.some.inj (hd_r.symm.trans (binderDomAfter_eq_of_stripPis e.maj_strip))
        subst hd_eq
        rw [← hpar_r haux] at hs
        obtain ⟨p, hp_take, rfl⟩ := List.mem_map.mp hs
        have hp_arg : p ∈ e.maj_dom.getAppArgs := List.mem_of_mem_take hp_take
        have hmaj_cr : e.maj_dom.constsResolve env = true := by
          have h1 := (constsResolve_stripPis (hty_arRes_all k hk).2 e.maj_strip).2
          simp only [Expr.constsResolve, Bool.and_eq_true] at h1; exact h1.1
        exact constsResolve_lowerBVars _ _ (constsResolve_getAppArgs_mrp hmaj_cr p hp_arg)
    refine ⟨hkey_find, hparams_cr, fun indD hindD => ?_⟩
    have hindD_eq : indD = e.pInfo :=
      Option.some.inj (Option.some.inj (hindD.symm.trans (e.ek_addr ▸ e.pInfo_at)))
    subst hindD_eq
    refine ⟨hpInfo_cr, fun j cty np hctor => ?_⟩
    obtain ⟨cb', ms', ind', ct', hcb', hcb'_m, hms'_at, hct', -⟩ := FamilyRecon.ctorAt_inv hctor
    have hcb'_eq : cb' = cbM := Option.some.inj (hcb'.symm.trans hcbM₀); subst cb'
    have hms'_eq : ms' = msM := Ixon.ConstantInfo.muts.inj (hcb'_m.symm.trans hcbM_m); subst ms'
    have hind'_eq : ind' = indM := Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hmsM_at)); subst ind'
    have hj_lt : j < indM.ctors.size := (Array.getElem?_eq_some_iff.mp hct').1
    have hj_ru : j < (rcOf k hk).rules.size := by rw [e.rules_len, hnc]; exact hj_lt
    have hru_get : (rcOf k hk).rules[j]? = some ((rcOf k hk).rules[j]'hj_ru) :=
      Array.getElem?_eq_getElem hj_ru
    obtain ⟨cb_s, ms_s, ak_s, hcb_s, hms_s, _, _, hip_lt_ak, _, hmems_s⟩ :=
      stored_ind_block_meta htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
        hfindM hcmEc hcm_i
        (fun cb2 ms2 hcb2 hms2 => by
          have hc2 : cb2 = cbM := Option.some.inj (hcb2.symm.trans (hblk ▸ hcbMEc)); subst cb2
          have hm2 : ms2 = msM := Ixon.ConstantInfo.muts.inj (hms2.symm.trans hcbM_m); subst ms2
          exact ⟨indM, hidx ▸ hmsM_at⟩)
    have hcb_s_eq : cb_s = cbM := Option.some.inj (hcb_s.symm.trans (hblk ▸ hcbMEc)); subst cb_s
    have hms_s_eq : ms_s = msM := Ixon.ConstantInfo.muts.inj (hms_s.symm.trans hcbM_m); subst ms_s
    obtain ⟨ind_s, hind_s, _, hctors_s⟩ := hmems_s ip.idx.toNat hip_lt_ak
    have hind_s_eq : ind_s = indM := Ixon.MutConst.indc.inj (Option.some.inj (hind_s.symm.trans (hidx ▸ hmsM_at)))
    subst hind_s_eq
    obtain ⟨cvC, nPc, nFj, hfindC⟩ := hctors_s j hj_lt
    have hfindC' : env.find? (Core.keyOf t (Core.cprjAddr e.pInfo.blk e.pInfo.idx j)) =
        some (.ctorInfo cvC nPc nFj) := by rw [hblk, hidx]; exact hfindC
    have hfindM' : env.find? (Core.keyOf t (Core.iprjAddr e.pInfo.blk e.pInfo.idx)) =
        some (.indInfo cvM capsM) := by rw [← hpaddr_canon]; exact hfindM
    obtain ⟨h₁, h₂, b_b, bp, ptr, cs₁, cty_l, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
      hsub_l, hb_b, hbx, hi_lt, hj_lt_f, hev_l, hct_l, hld_l, htmO_l⟩ :=
      e.rules_ctor_load j _ hru_get
    have hcty_eq : cty_l = cty := (Prod.mk.inj (Option.some.inj (hct_l.symm.trans hctor))).1
    subst hcty_eq
    have hcvC_lvEq : ExprLvEq cvC.type cty_l :=
      ctor_exprLvEq_of_rules_ctor_load hC.loads hgood hfindM' hfindC'
        (hC.indBlocks.ctor_pos_lps hfindC')
        ⟨h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
          hsub_l, hb_b, hbx, hi_lt, hj_lt_f, hev_l, hld_l, htmO_l⟩
    have hcty_cr : cty_l.constsResolve env = true := by
      rw [← constsResolve_of_exprLvEq hcvC_lvEq]
      exact (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindC')).2.2.1
    exact ⟨by show (env.find? (Core.keyOf t (Core.cprjAddr e.pInfo.blk e.pInfo.idx j))).isSome = true
              rw [hfindC']; rfl,
           hcty_cr⟩
  have hUnf_cr : ∀ k us v, (env.find? k).isSome = true →
      (ReconView.ofStore t E₀).unfold k us = some (some v) → v.constsResolve env = true :=
    unfold_constsResolve_of_prov_mr htwf hpin hC.store.wf hR_agree hR_blob hR_bas hprov
  -- 6. Assemble `ModeledRecsEntryTyped` for every `k < rs.size`
  have hentries : ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
      Nonempty (ModeledRecsEntryTyped calls t E₀ R_use Ec env ib rb cib crb msB rs lim obs f k rc) := by
    intro k rc hrc
    have hk : k < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    have hrc_eq : rc = rcOf k hk := Ixon.MutConst.recr.inj (Option.some.inj (hrc.symm.trans (hrcOf k hk)))
    subst hrc_eq
    set e := eOf k hk
    obtain ⟨cm, ip, cbM, msM, indM, cvM, capsM, hcm₀, hcmEc, hcm_i, hblk, hidx, hpaddr_canon,
      hcbM₀, hcbMEc, hcbM_m, hmsM_at, hnl, hnp, hni, hnc, hfindM, hcvM_lps, hcvM_lvEq,
      hpInfo_cr, hek_lvls_len⟩ := hmeta_all k hk
    obtain ⟨f0, hf0⟩ := e.Rty_ev
    have hRty_cr : e.Rty.constsResolve env = true :=
      recTypeAt_constsResolve hUnf_cr hflat_cr_E₀ (hf0 f0 (Nat.le_refl f0))
    have hwrap_raw : WrapRel env.find? e.Rty e.ty :=
      Decl.wrapConsObs_toWrapRel_resolved hC.loads hgood hRty_cr e.Rty_wrap.toWrapConsObs
    have hfr_k : env.find? (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr (rcOf k hk)))) = none :=
      hfresh (IxVM.V05.memberAddr rb k (.recr (rcOf k hk)))
        (Or.inr ⟨rs, k, .recr (rcOf k hk), hfr.muts, hrcOf k hk, Or.inl rfl⟩)
    obtain ⟨hcv_check, hwrap_ty, hlet_ty, hrules_chk⟩ :=
      Decl.check_family_rec_typed obs (hrcOf k hk) e (c := cS) rfl rfl
        hagree_used hfr_k hC.store hC.thmLevels hC.storeArR.toStoreAr hef hC.loads
        (CoreGood.ofRaw hgood (fun _ _ => trivial)) hwrap_raw
    -- Build `ModeledRecRuleTyped` for every `j, ru`
    have hrule_typed : ∀ (j : Nat) (ru : Ixon.RecursorRule), (rcOf k hk).rules[j]? = some ru →
        ModeledRecRuleTyped t E₀ Ec env rb crb rs obs.np obs.bnl obs.off k (rcOf k hk)
          e.pInfo indM e.Rty e.selfOff e.bodies j ru := by
      intro j ru hru
      have hru_ex := e.rules_ctor_info j ru hru
      have hload_ex := e.rules_ctor_load j ru hru
      have hws_ex := e.rules_ws j ru hru
      have hchk_ex := hrules_chk j ru hru
      have hct_ex : ∃ ct, indM.ctors[j]? = some ct := by
        obtain ⟨cb', ms', ind', ct', -, -, hcb', hcb'_m, hms'_at, hct', -, -⟩ := hru_ex
        have := Option.some.inj (hcb'.symm.trans hcbM₀); subst cb'
        have := Ixon.ConstantInfo.muts.inj (hcb'_m.symm.trans hcbM_m); subst ms'
        have := Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hmsM_at)); subst ind'
        exact ⟨ct', hct'⟩
      let ct := Classical.choose hct_ex
      have hct : indM.ctors[j]? = some ct := Classical.choose_spec hct_ex
      have hj_lt : j < indM.ctors.size := (Array.getElem?_eq_some_iff.mp hct).1
      have hru_nf : ru.fields.toNat = ct.fields.toNat := by
        obtain ⟨cb', ms', ind', ct', -, -, hcb', hcb'_m, hms'_at, hct', hnf, -⟩ := hru_ex
        have := Option.some.inj (hcb'.symm.trans hcbM₀); subst cb'
        have := Ixon.ConstantInfo.muts.inj (hcb'_m.symm.trans hcbM_m); subst ms'
        have := Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hmsM_at)); subst ind'
        have := Option.some.inj (hct'.symm.trans hct); subst ct'
        exact hnf
      have hctor_ex : ∃ p, ctorAt t E₀ e.pInfo.blk e.pInfo.idx j = some p := by
        obtain ⟨-, -, -, -, cty, cnp, -, -, -, -, -, hc⟩ := hru_ex
        exact ⟨(cty, cnp), hc⟩
      let cpair := Classical.choose hctor_ex
      have hctor_E₀ : ctorAt t E₀ e.pInfo.blk e.pInfo.idx j = some (cpair.1, cpair.2) :=
        Classical.choose_spec hctor_ex
      have hctor_Ec : ctorAt t Ec e.pInfo.blk e.pInfo.idx j = some (cpair.1, cpair.2) :=
        hV_le.ctor e.pInfo.blk e.pInfo.idx j (cpair.1, cpair.2) trivial hctor_E₀
      have hcnp_eq : cpair.2 = e.pInfo.np := by
        obtain ⟨cb', ms', ind', ct', hcb', hcb'_m, hms'_at, hct', -⟩ := FamilyRecon.ctorAt_inv hctor_E₀
        have := Option.some.inj (hcb'.symm.trans hcbM₀); subst cb'
        have := Ixon.ConstantInfo.muts.inj (hcb'_m.symm.trans hcbM_m); subst ms'
        have := Ixon.MutConst.indc.inj (Option.some.inj (hms'_at.symm.trans hmsM_at)); subst ind'
        have := Option.some.inj (hct'.symm.trans hct); subst ct'
        have hcpar : ct.params = indM.params :=
          obs.R'_params.ctorParams e.pInfo.blk cbM msM e.pInfo.idx indM j ct e.pblk_held
            hcbM₀ hcbM_m hmsM_at hct
        have hcnp_def : cpair.2 = ct.params.toNat := by
          have hc := hctor_E₀
          unfold ctorAt at hc
          rw [hcbM₀] at hc; dsimp only at hc
          rw [hcbM_m] at hc; dsimp only at hc
          rw [hmsM_at] at hc; dsimp only at hc
          rw [hct] at hc; dsimp only at hc
          cases hld : loadedAt t (fun x => E₀.blobs.get? x) cbM (blockSelf t e.pInfo.blk msM)
              ct.lvls.toNat (mutsRoot msM e.pInfo.idx + 1 + ((j : Nat) : F)) ct.typ with
          | none => rw [hld] at hc; cases hc
          | some cty' =>
            rw [hld] at hc
            exact (Prod.mk.inj (Option.some.inj hc)).2.symm
        rw [hcnp_def, hcpar, hnp]
      have hfindC_ex : ∃ cvC nPc nFj,
          env.find? (Core.keyOf t (Core.cprjAddr e.pInfo.blk e.pInfo.idx j)) = some (.ctorInfo cvC nPc nFj) := by
        obtain ⟨cb_s, ms_s, ak_s, hcb_s, hms_s, _, _, hip_lt_ak, _, hmems_s⟩ :=
          stored_ind_block_meta htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
            hfindM hcmEc hcm_i
            (fun cb2 ms2 hcb2 hms2 => by
              have hc2 : cb2 = cbM := Option.some.inj (hcb2.symm.trans (hblk ▸ hcbMEc)); subst cb2
              have hm2 : ms2 = msM := Ixon.ConstantInfo.muts.inj (hms2.symm.trans hcbM_m); subst ms2
              exact ⟨indM, hidx ▸ hmsM_at⟩)
        have := Option.some.inj (hcb_s.symm.trans (hblk ▸ hcbMEc)); subst cb_s
        have := Ixon.ConstantInfo.muts.inj (hms_s.symm.trans hcbM_m); subst ms_s
        obtain ⟨ind_s, hind_s, _, hctors_s⟩ := hmems_s ip.idx.toNat hip_lt_ak
        have := Ixon.MutConst.indc.inj (Option.some.inj (hind_s.symm.trans (hidx ▸ hmsM_at))); subst ind_s
        obtain ⟨cvC, nPc, nFj, hfindC⟩ := hctors_s j hj_lt
        exact ⟨cvC, nPc, nFj, by rw [hblk, hidx]; exact hfindC⟩
      let cvC := Classical.choose hfindC_ex
      let nPc := Classical.choose (Classical.choose_spec hfindC_ex)
      let nFj := Classical.choose (Classical.choose_spec (Classical.choose_spec hfindC_ex))
      have hfindC : env.find? (Core.keyOf t (Core.cprjAddr e.pInfo.blk e.pInfo.idx j)) =
          some (.ctorInfo cvC nPc nFj) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hfindC_ex))
      have hfindM' : env.find? (Core.keyOf t (Core.iprjAddr e.pInfo.blk e.pInfo.idx)) =
          some (.indInfo cvM capsM) := by rw [← hpaddr_canon]; exact hfindM
      have hload_obs : ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
          (cs₁ : List (Call F)) (cnl cnp cnf : Nat)
          (xty xblk' xcidx xuns : SourceValue F),
          (∀ cl ∈ cs₁, cl ∈ calls) ∧
          Bytes.RepAddressRef Core.addrTy h₁ b_b bp ∧
          Core.ixAddr b_b = e.pInfo.blk ∧
          e.pInfo.idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
          ObsFn Core.W "Ingress::get_ci_cprj" [bp, .field (e.pInfo.idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
          loadValue h₂ ptr = .ok (.construct Core.kciEnum "Ctor"
            [.field (cnl : F), xty, xblk', .field (e.pInfo.idx : F), xcidx, .field (cnp : F),
              .field (cnf : F), xuns]) ∧
          TmOExact (Core.keyOf t) h₂ cpair.1 xty := by
        obtain ⟨h₁, h₂, b_b, bp, ptr, cs₁, cty_l, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
          hsub_l, hb_b, hbx, hi_lt, hj_lt_f, hev_l, hct_l, hld_l, htmO_l⟩ := hload_ex
        have hcty_eq : cty_l = cpair.1 := (Prod.mk.inj (Option.some.inj (hct_l.symm.trans hctor_E₀))).1
        subst hcty_eq
        exact ⟨h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
          hsub_l, hb_b, hbx, hi_lt, hj_lt_f, hev_l, hld_l, htmO_l⟩
      obtain ⟨hcvC_nl_ct, hnPc_ct, hnFj_ct⟩ :=
        ctor_fields_of_rules_ctor_load hS hbd hC.loads hgood hcbM₀ hcbM_m hmsM_at hct
          hfindM' hfindC hload_obs
      have hcpar : ct.params = indM.params :=
        obs.R'_params.ctorParams e.pInfo.blk cbM msM e.pInfo.idx indM j ct e.pblk_held
          hcbM₀ hcbM_m hmsM_at hct
      have hcvC_pos : cvC.levelParams = List.range cvC.levelParams.length :=
        hC.indBlocks.ctor_pos_lps hfindC
      have hcvC_lvEq : ExprLvEq cvC.type cpair.1 :=
        ctor_exprLvEq_of_rules_ctor_load hC.loads hgood hfindM' hfindC hcvC_pos hload_obs
      have hcty_fv : cpair.1.hasFvar = false := by
        have h1 := (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindC)).1
        rw [← hasFvar_of_exprLvEq hcvC_lvEq]; exact h1
      have hcty_lb : cpair.1.looseBVarsBounded 0 = true := by
        have h1 := (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindC)).2.2.2.1
        rw [← looseBVarsBounded_of_exprLvEq hcvC_lvEq 0]; exact h1
      have hcty_cr : cpair.1.constsResolve env = true := by
        rw [← constsResolve_of_exprLvEq hcvC_lvEq]
        exact (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfindC)).2.2.1
      let rhs := Classical.choose hchk_ex
      let cb_r := Classical.choose (Classical.choose_spec hchk_ex)
      let gen := Classical.choose (Classical.choose_spec (Classical.choose_spec hchk_ex))
      obtain ⟨hld, hcb, hgen, hwrap_rule, hlet_rhs, hannot_rhs⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hchk_ex))
      have hws_rhs : rhs.hasFvar = false ∧ rhs.looseBVarsBounded 0 = true ∧
          rhs.allLevelParamsDefined (List.range (obs.bnl + obs.off)) = true ∧ letFree rhs = true := by
        obtain ⟨rhs', hld', h1, h2, h3, h4⟩ := hws_ex
        have heq : rhs' = rhs := Option.some.inj (hld'.symm.trans hld); subst rhs'
        exact ⟨h1, h2, h3, h4⟩
      exact {
        ct := ct, cty := cpair.1, cnp := cpair.2
        hct := hct, hru_nf := hru_nf, hctor_E₀ := hctor_E₀, hctor_Ec := hctor_Ec
        hcnp_eq := hcnp_eq, cvC := cvC, nPc := nPc, nFj := nFj
        hfindC := hfindC, hcvC_pos := hcvC_pos, hcvC_nl_ct := hcvC_nl_ct
        hnPc_eq := by rw [hnPc_ct, hcpar, hnp]
        hnFj_eq := hnFj_ct, hcvC_lvEq := hcvC_lvEq
        hcty_fv := hcty_fv, hcty_lb := hcty_lb, hcty_cr := hcty_cr
        rhs := rhs, cb_r := cb_r, gen := gen
        hld := hld, hcb := hcb, hgen := e.minors_eq.symm ▸ hgen
        hwrap_rule := hwrap_rule, hlet_rhs := hlet_rhs, hannot_rhs := hannot_rhs
        hrhs_fv := hws_rhs.1, hrhs_lb := hws_rhs.2.1
        hrhs_lpd := hws_rhs.2.2.1, hrhs_lf := hws_rhs.2.2.2
      }
    exact ⟨{
      e := e, cm := cm, ip := ip, cbM := cbM, msM := msM, indM := indM
      hcm₀ := hcm₀, hcmEc := hcmEc, hcm_info := hcm_i
      hblk_eq := hblk, hidx_eq := hidx, hpaddr_canon := hpaddr_canon
      hcbM₀ := hcbM₀, hcbMEc := hcbMEc, hcbM_muts := hcbM_m, hmsM_at := hmsM_at
      hpInfo_nl := hnl, hpInfo_np := hnp, hpInfo_ni := hni, hpInfo_nctors := hnc
      cvM := cvM, capsM := capsM, hfindM := hfindM
      hcvM_lps := hcvM_lps, hcvM_lvEq := hcvM_lvEq, hpInfo_cr := hpInfo_cr
      hek_lvls_len := hek_lvls_len
      hRty_Ec := (hf_all k hk).1
      hbodies_Ec := (hf_all k hk).2
      hselfOff_Ec := FamilyRecon.ctorsBefore_leOn hV_le obs.flat k e.selfOff
        (fun e' _ => FamilyRecon.rEntryAt_univ _ e') e.selfOff_eq
      hpInfo_Ec := hV_le.ind e.paddr (some e.pInfo) trivial e.pInfo_at
      hcv_check := hcv_check
      hty_ar := (hty_arRes_all k hk).1
      hty_cr := (hty_arRes_all k hk).2
      hwrap_raw := hwrap_raw, hwrap_ty := hwrap_ty, hlet_ty := hlet_ty
      hrule_typed := hrule_typed
    }⟩
  exact ⟨{
    ib := ib, cib := cib, msB := msB, hib_held := hib_held
    hcib₀ := hcib₀, hcibEc := hE₀_Ec ib cib hcib₀, hmsB := hmsB
    obs := obs, hR'_Ec := hR'_Ec, f := f
    hfop_Ec := hfop_Ec, htot_Ec := htot_Ec
    entries := fun k rc hrc => Classical.choice (hentries k rc hrc)
  }⟩

/-! ## Section 3: `ModeledRecsCertBundle` and `recover_cert_and_shift` -/

/-- Stage-1B bundle adding the recovered `ModeledBlockCertData`, parameter/level alignment,
exact shift relation `obs.flat = cert.derivedF.map (shiftFlatEntry obs.off)`, auxiliary group-head
membership in `cert.derivedF`, and full level-scoping `cty.allLevelParamsDefined` on every
constructor. -/
structure ModeledRecsCertBundle (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R_use Ec : Ixon.Env) (env : Env .anon)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (lim : Option Nat)
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim) : Type where
  cert : ModeledBlockCertData t Ec env B.ib B.msB
  hnp_eq : cert.nP = B.obs.np
  hbnl_eq : cert.bnl = B.obs.bnl
  hflat_eq : B.obs.flat = cert.derivedF.map (shiftFlatEntry B.obs.off)
  haux_head : ∀ eF ∈ cert.derivedF, eF.aux = true →
    ∀ bCblk aidx cmC,
      eF.addr = Core.iprjAddr bCblk aidx →
      recordOf Ec eF.addr = some cmC →
      cmC.info = .iPrj ⟨aidx.toUInt64, bCblk⟩ →
      (⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ : FlatEntry) ∈ cert.derivedF
  hctor_lpd : ∀ (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let T := B.entries k rc hrc
      let R := T.hrule_typed j ru hru
      R.cvC.levelParams = List.range T.e.pInfo.nl ∧
      R.cty.allLevelParamsDefined (List.range T.e.pInfo.nl) = true

private theorem indcAddrs_len_eq_all_indc :
    ∀ (B : _root_.Address) (i : Nat) (ms : List Ixon.MutConst),
      (Binding.FamilyFlat.indcAddrs B i ms).length ≤ ms.length ∧
      ((Binding.FamilyFlat.indcAddrs B i ms).length = ms.length →
        ∀ m ∈ ms, ∃ ind, m = .indc ind)
  | _, _, [] => ⟨Nat.le_refl 0, fun _ _ hm => nomatch hm⟩
  | B, i, m :: rest => by
    obtain ⟨hle, hall⟩ := indcAddrs_len_eq_all_indc B (i + 1) rest
    cases m with
    | indc ind =>
      simp only [Binding.FamilyFlat.indcAddrs, List.length_cons]
      refine ⟨Nat.succ_le_succ hle, fun heq x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ind, rfl⟩
      · exact hall (Nat.succ.inj heq) x hx'
    | defn _ | recr _ =>
      simp only [Binding.FamilyFlat.indcAddrs, List.length_cons]
      exact ⟨Nat.le_succ_of_le hle, fun heq => by omega⟩

private theorem originals_length {V : FlatView} {off : Nat} :
    ∀ {addrs : List _root_.Address} {es : List FlatEntry},
      Binding.FamilyFlat.originals V off addrs = some es → es.length = addrs.length
  | [], _, h => by simp only [Binding.FamilyFlat.originals, Option.some.injEq] at h; subst h; rfl
  | a :: rest, _, h => by
    simp only [Binding.FamilyFlat.originals] at h
    cases hci : V.ci a with
    | none => rw [hci] at h; cases h
    | some opt =>
      rw [hci] at h
      cases opt with
      | none => cases h
      | some info =>
        cases hrest : Binding.FamilyFlat.originals V off rest with
        | none => rw [hrest] at h; cases h
        | some es' =>
          rw [hrest] at h; injection h with h; subst h
          simp [originals_length hrest]

private theorem peelForalls_stripPis_rel :
    ∀ {n : Nat} {e₁ e₂ b₂ : KExpr},
      ExprLvEq e₁ e₂ →
      Binding.FamilyFlat.peelForalls n e₂ = some b₂ →
      ∃ bs₁ b₁, e₁.stripPis n = some (bs₁, b₁) ∧ ExprLvEq b₁ b₂
  | 0, e₁, e₂, b₂, hlv, hp => by
    simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at hp
    subst hp; exact ⟨[], e₁, rfl, hlv⟩
  | n + 1, _, _, b₂, hlv, hp => by
    cases hlv with
    | @forallE t₁ t₂ b₁ b₂' m _ hb =>
      simp only [Binding.FamilyFlat.peelForalls] at hp
      obtain ⟨bs₁, b₁', hst, hlv'⟩ := peelForalls_stripPis_rel hb hp
      exact ⟨(t₁, m) :: bs₁, b₁', by simp [Expr.stripPis, hst], hlv'⟩
    | _ => simp [Binding.FamilyFlat.peelForalls] at hp

private theorem constsResolve_of_peelForalls {env : Env .anon} :
    ∀ {n : Nat} {e b : KExpr},
      e.constsResolve env = true →
      Binding.FamilyFlat.peelForalls n e = some b →
      b.constsResolve env = true
  | 0, _, _, hcr, hp => by
    simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at hp; exact hp ▸ hcr
  | n + 1, .forallE _ body _, _, hcr, hp => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_of_peelForalls hcr.2 hp
  | n + 1, .bvar _, _, _, hp | n + 1, .fvar _ _, _, _, hp | n + 1, .sort _, _, _, hp
  | n + 1, .const _ _, _, _, hp | n + 1, .app _ _, _, _, hp | n + 1, .lam _ _ _, _, _, hp
  | n + 1, .letE _ _ _ _, _, _, hp | n + 1, .lit _, _, _, hp | n + 1, .proj _ _ _, _, _, hp => by
    simp [Binding.FamilyFlat.peelForalls] at hp

private theorem constsResolve_keyIn_some {env : Env .anon} {k : KKey} :
    ∀ {e : KExpr}, e.constsResolve env = true → Binding.KeyIn k e →
      (env.find? k).isSome = true
  | .const _ _, hcr, .const _ => by simpa [Expr.constsResolve] using hcr
  | .fvar _ t, hcr, .fvarTy hk => constsResolve_keyIn_some (e := t) hcr hk
  | .app _ _, hcr, .appFn hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.1 hk
  | .app _ _, hcr, .appArg hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.2 hk
  | .lam _ _ _, hcr, .lamTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.1 hk
  | .lam _ _ _, hcr, .lamBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.2 hk
  | .forallE _ _ _, hcr, .allTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.1 hk
  | .forallE _ _ _, hcr, .allBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.2 hk
  | .letE _ _ _ _, hcr, .letTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.1.1 hk
  | .letE _ _ _ _, hcr, .letVal hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.1.2 hk
  | .letE _ _ _ _, hcr, .letBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.2 hk
  | .proj _ _ _, hcr, .proj _ _ => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr; exact hcr.1
  | .proj _ _ _, hcr, .projBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact constsResolve_keyIn_some hcr.2 hk

/-- **Stage 1B**: Rule out basis and native blocks via `obs.rs_gt_one`, recover
`cert : ModeledBlockCertData t Ec env B.ib B.msB`, align `cert.nP = obs.np` and
`cert.bnl = obs.bnl`, and establish `obs.flat = cert.derivedF.map (shiftFlatEntry obs.off)`
plus constructor level scoping for every recursor entry. -/
theorem recover_cert_and_shift {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_use Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    Nonempty (ModeledRecsCertBundle calls t E₀ R_use Ec env rb crb rs lim B) := by
  have hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c :=
    fun y c hy => hst.held hy
  have hE₀_Ec_blob : ∀ y b, E₀.blobs.get? y = some b → Ec.blobs.get? y = some b :=
    fun y b hb => hst.runBlob y b hb
  have hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c :=
    fun y c hy => hR_le_Ec y c (hR_bas y c hy)
  have hgood := hst.good env lim
  have hib_R' : Held B.obs.R' B.ib := B.obs.R'_held_mono B.ib B.hib_held
  -- Every member of `B.msB` is an `.indc` (from `obs.os_eq` and `obs.os_len`)
  have hall_indc : ∀ m ∈ B.msB.toList, ∃ ind, m = .indc ind := by
    have hlen : (Binding.FamilyFlat.indcAddrs B.ib 0 B.msB.toList).length = B.msB.toList.length := by
      rw [← originals_length B.obs.os_eq, B.obs.os_len]; simp
    exact (indcAddrs_len_eq_all_indc B.ib 0 B.msB.toList).2 hlen
  have hrs_pos : 0 < rs.size := by have := B.obs.rs_gt_one; omega
  obtain ⟨rc0, hrc0_eq⟩ := hfr.recrs (rs[0]'hrs_pos) (by simp)
  have hrc0 : rs[0]? = some (.recr rc0) := by rw [Array.getElem?_eq_getElem hrs_pos, hrc0_eq]
  set T0 := B.entries 0 rc0 hrc0
  obtain ⟨ind0, hind0_eq⟩ := hall_indc (B.msB[0]'B.obs.msB_pos) (by simp)
  have hmsB0 : B.msB[0]? = some (.indc ind0) := by
    rw [Array.getElem?_eq_getElem B.obs.msB_pos, hind0_eq]
  obtain ⟨e0_orig, he0_at, -, -, he0_addr, -⟩ := B.obs.flat_orig_at 0 ind0 hmsB0
  have he0_eq : e0_orig = T0.e.ek := Option.some.inj (he0_at.symm.trans T0.e.ek_at)
  have hT0_paddr : T0.e.paddr = Core.iprjAddr B.ib 0 := by
    rw [← T0.e.ek_addr, ← he0_eq, he0_addr, LoadedReads.memberAddr_indc]
  have hm0_R' : recordOf B.obs.R' (Core.iprjAddr B.ib 0) = some (memberProjection B.ib 0 (.indc ind0)) := by
    have hcibR' : recordOf B.obs.R' B.ib = some B.cib := held_of_agree B.obs.R'_agree hib_R' B.hcib₀
    simpa [LoadedReads.memberAddr_indc] using (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB 0 (.indc ind0) hmsB0).1
  have hT0_cm : T0.cm = memberProjection B.ib 0 (.indc ind0) :=
    (B.obs.R'_agree (Core.iprjAddr B.ib 0) _ _ hm0_R' (hT0_paddr ▸ T0.hcm₀)).symm
  have hT0_ip : T0.ip = ⟨(0 : Nat).toUInt64, B.ib⟩ := by
    have h1 := T0.hcm_info
    rw [hT0_cm] at h1
    exact Ixon.ConstantInfo.iPrj.inj h1.symm
  have hT0_blk : T0.e.pInfo.blk = B.ib := by rw [T0.hblk_eq, hT0_ip]
  have hT0_idx : T0.e.pInfo.idx = 0 := by rw [T0.hidx_eq, hT0_ip]; rfl
  have hT0_ind : T0.indM = ind0 := by
    have hcb_eq : T0.cbM = B.cib := Option.some.inj ((hT0_blk ▸ T0.hcbM₀).symm.trans B.hcib₀)
    have hms_eq : T0.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T0.hcbM_muts).symm.trans B.hmsB)
    exact Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ hT0_idx ▸ T0.hmsM_at).symm.trans hmsB0))
  -- 1. Rule out basis blocks (`reservedBasisNames.contains (Core.keyOf t (Core.iprjAddr B.ib 0)) = false`)
  have hnot_res : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t T0.e.paddr) = false := by
    cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t T0.e.paddr) with
    | false => rfl
    | true =>
      exfalso
      have hmem_res : Core.keyOf t T0.e.paddr ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
      have hrole_ok := List.all_eq_true.mp reservedBasisNames_role_mrp (Core.keyOf t T0.e.paddr) hmem_res
      cases hk : Core.keyOf t T0.e.paddr with
      | role r =>
        rw [hk] at hrole_ok
        have hr_bas : r ∈ TableInhabit.basisRoleOrder := List.mem_of_elem_eq_true hrole_ok
        obtain ⟨a', cm', -, hk', hcm'_bas⟩ := basisRole_in_basisStore_mr htwf hpin hr_bas
        have ha_eq : T0.e.paddr = a' := Core.keyOf_inj htwf (hk.trans hk'.symm)
        subst ha_eq
        have hcm_eq : cm' = T0.cm := Option.some.inj ((hEc_bas T0.e.paddr cm' hcm'_bas).symm.trans T0.hcmEc)
        subst cm'
        have hib_bas : Held StoreInhabit.basisStore B.ib := by
          have h1 := (StoreInhabit.store_usedClosed.1 T0.e.paddr T0.cm hcm'_bas).1
          simpa [Held, Ix.Cert.ownerOf, T0.hcm_info, hT0_ip] using h1
        obtain ⟨cib_b, hcib_b⟩ := Option.isSome_iff_exists.mp hib_bas
        have hcib_eq : cib_b = B.cib := Option.some.inj ((hEc_bas B.ib cib_b hcib_b).symm.trans B.hcibEc)
        subst cib_b
        obtain ⟨hms_sz1, hrefs_emp⟩ := basisRows_muts_single_no_refs hcib_b B.hmsB
        have hms_sing : B.msB = #[.indc ind0] := by
          apply Array.ext
          · simpa using hms_sz1
          · intro i hi1 hi2
            have hi0 : i = 0 := by omega
            subst hi0; simpa using hind0_eq
        obtain ⟨n_der, hder⟩ := B.obs.flat_derived
        have hfl_one := derivedFlatAt_length_eq_one_of_no_refs_single ht htwf
          B.hcib₀ (hms_sing ▸ B.hmsB) hrefs_emp (hT0_paddr ▸ hT0_cm ▸ T0.hcm₀) hder
        have := B.obs.flat_len
        have := B.obs.rs_gt_one
        omega
      | id _ | aux _ _ => rw [hk] at hrole_ok; cases hrole_ok
  -- 2. Apply `hC.indBlocks.nonBasisBlocks`, rule out native, extract `cert : ModeledBlockCertData`
  have hT0_cmAt : Ix.Cert.recordAt Ec T0.e.paddr = some T0.cm :=
    (recordOf_eq_recordAt_of_decoded hRc.1 T0.e.paddr).symm.trans T0.hcmEc
  obtain ⟨cb_nb, ms_nb, ak_nb, hcbAt_nb, hms_nb, hak_pos, hak_le, -, hpref_nb, hmems_nb, harm_nb⟩ :=
    hC.indBlocks.nonBasisBlocks T0.hfindM hnot_res hT0_cmAt T0.hcm_info
  rw [hT0_ip] at hcbAt_nb hmems_nb harm_nb
  dsimp only at hcbAt_nb hmems_nb harm_nb
  have hcb_nb_rec : recordOf Ec B.ib = some cb_nb := by
    rw [recordOf_eq_recordAt_of_decoded hRc.1 B.ib]; exact hcbAt_nb
  have hcb_nb_eq : cb_nb = B.cib := Option.some.inj (hcb_nb_rec.symm.trans B.hcibEc); subst cb_nb
  have hms_nb_eq : ms_nb = B.msB := Ixon.ConstantInfo.muts.inj (hms_nb.symm.trans B.hmsB); subst ms_nb
  have hak_eq_msB : ak_nb = B.msB.size := by
    apply Nat.le_antisymm hak_le
    by_contra hlt
    have hlt' : ak_nb < B.msB.size := Nat.lt_of_not_ge hlt
    obtain ⟨ind_x, hind_x⟩ := hall_indc (B.msB[ak_nb]'hlt') (by simp)
    have := (hpref_nb ak_nb hlt').mp ⟨ind_x, by rw [Array.getElem?_eq_getElem hlt', hind_x]⟩
    omega
  have hcert_ne : Typing.ModeledBlockCert t Ec env B.ib B.msB := by
    rcases harm_nb with ⟨hak1, hnat⟩ | ⟨-, hcert_ne⟩
    · exfalso
      have hmsB_sz1 : B.msB.size = 1 := by omega
      have hmsB_sing : B.msB = #[.indc ind0] := by
        apply Array.ext
        · simpa using hmsB_sz1
        · intro i hi1 hi2
          have hi0 : i = 0 := by omega
          subst hi0
          simpa using hind0_eq
      obtain ⟨n_der, hder⟩ := B.obs.flat_derived
      have hfl_one := derivedFlatAt_length_eq_one_of_nativeCtorFlat htwf B.hcib₀
        (hmsB_sing ▸ B.hmsB) (hT0_paddr ▸ hT0_cm ▸ T0.hcm₀)
        (fun j hj cty body hct_flat hpeel => by
          have hj_ru : j < rc0.rules.size := by rw [T0.e.rules_len, T0.hpInfo_nctors, hT0_ind]; exact hj
          have hru_get : rc0.rules[j]? = some (rc0.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
          set R0 := T0.hrule_typed j _ hru_get
          have hctor_eq : ctorAt t E₀ B.ib 0 j = some (R0.cty, R0.cnp) := by
            have h1 := R0.hctor_E₀; rw [hT0_blk, hT0_idx] at h1; exact h1
          have hcty_eq : R0.cty = cty := by
            unfold FlatView.ofStore FamilyFlat.ctorTypeAt at hct_flat
            unfold ctorAt at hctor_eq
            dsimp only at hct_flat
            rw [B.hcib₀] at hct_flat hctor_eq
            dsimp only at hct_flat hctor_eq
            rw [B.hmsB] at hct_flat hctor_eq
            dsimp only at hct_flat hctor_eq
            rw [hmsB0] at hct_flat hctor_eq
            dsimp only at hct_flat hctor_eq
            have hct_j : ind0.ctors[j]? = some R0.ct := hT0_ind ▸ R0.hct
            rw [hct_j] at hct_flat hctor_eq
            dsimp only at hct_flat hctor_eq
            cases hld : loadedAt t (fun x => E₀.blobs.get? x) B.cib (blockSelf t B.ib B.msB)
                R0.ct.lvls.toNat (mutsRoot B.msB 0 + 1 + ((j : Nat) : F)) R0.ct.typ with
            | none => rw [hld] at hct_flat; cases hct_flat
            | some cty' =>
              rw [hld] at hct_flat hctor_eq
              have h1 := Option.some.inj hct_flat
              have h2 := (Prod.mk.inj (Option.some.inj hctor_eq)).1
              exact h2.symm.trans h1
          subst hcty_eq
          have hnPc_eq : R0.nPc = ind0.params.toNat := by
            rw [R0.hnPc_eq, T0.hpInfo_np, hT0_ind]
          obtain ⟨pbs, bodyC, hstC, hlv_body⟩ :=
            peelForalls_stripPis_rel R0.hcvC_lvEq (hnPc_eq ▸ hpeel)
          have hnc_C : NativeCtorFlat (Core.keyOf t (Core.iprjAddr B.ib 0)) bodyC := by
            have hfC' : env.find? (Core.keyOf t (Core.cprjAddr B.ib 0 j)) =
                some (.ctorInfo R0.cvC R0.nPc R0.nFj) := by
              have h1 := R0.hfindC; rw [hT0_blk, hT0_idx] at h1; exact h1
            exact hnat ind0 hmsB0 j hj R0.cvC R0.nPc R0.nFj hfC' pbs bodyC hstC
          refine ⟨exprEqPW_nativeCtorFlat (exprLvEq_to_exprEqPW hlv_body) hnc_C, fun k a i hk_in hka hci hi_blk => ?_⟩
          have hbody_cr : body.constsResolve env = true := constsResolve_of_peelForalls R0.hcty_cr hpeel
          have hf_some : (env.find? k).isSome = true := constsResolve_keyIn_some hbody_cr hk_in
          obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', hget', hinf'⟩ := FamilyFlat.indInfoAt_inv hci
          have hpr_blk : pr.block = B.ib := by rw [← hi_blk, hinf']
          have hcb'_eq : cb' = B.cib := Option.some.inj ((hpr_blk ▸ hcb').symm.trans B.hcib₀); subst cb'
          have hms'_eq : ms' = B.msB := Ixon.ConstantInfo.muts.inj (hms'.symm.trans B.hmsB); subst ms'
          have hpr_idx0 : pr.idx.toNat = 0 := by
            have hlt := (Array.getElem?_eq_some_iff.mp hget').1; omega
          have hcan := iprj_canon_and_indKeyAt_of_prov_mr htwf hpin hR_agree hR_bas hprov
            hf_some hka hca hpr hcb' hms' hget'
          rw [← hcan.2.1, hcan.1, hpr_blk, hpr_idx0]) hder
      have := B.obs.flat_len
      have := B.obs.rs_gt_one
      omega
    · exact hcert_ne
  obtain ⟨cert⟩ := hcert_ne
  -- 3. Align `cert.nP = B.obs.np` and `cert.bnl = B.obs.bnl`
  obtain ⟨ind0_c, hms0_c, hnp_c, hbnl_c, -⟩ := cert.ms_indc 0 cert.ms_pos
  have hind0_c_eq : ind0_c = ind0 := Ixon.MutConst.indc.inj (Option.some.inj (hms0_c.symm.trans hmsB0))
  subst ind0_c
  have hnp_eq : cert.nP = B.obs.np := hnp_c.symm.trans (B.obs.block_ind_np 0 ind0 hmsB0)
  have hbnl_eq : cert.bnl = B.obs.bnl := by
    have hcbi_eq := cbi_obs_bnl_eq hH B.hcib₀ B.hmsB hmsB0 hC.loads
      (CoreGood.ofRaw hgood (fun _ _ => trivial)) (hT0_paddr ▸ T0.hfindM) B.obs.bnl_lt B.obs.cbi_obs
    have hlen_T0 : T0.cvM.levelParams.length = cert.bnl := by
      rw [T0.hcvM_lps, List.length_range, T0.hpInfo_nl, hT0_ind, hbnl_c]
    exact hlen_T0.symm.trans hcbi_eq.symm
  -- 4. Prove `B.obs.flat = cert.derivedF.map (shiftFlatEntry B.obs.off)` via `derivedFlatAt_eq_map_shift_of_le`
  have hV_fl_le : FlatView.Le (FlatView.ofStore t E₀) (FlatView.ofStore t Ec) :=
    flatView_le_of_store_mono hE₀_Ec hE₀_Ec_blob
  have hV_fl_cl : (FlatView.ofStore t E₀).ClosedOn (Held B.obs.R') :=
    Typing.flatView_ofStore_closedOn_agree ht htwf B.obs.R'_agree B.obs.R'_usedClosed
  -- Helper: from an `eF ∈ cert.derivedF` and a matching `k < rs.size` in `B.obs.flat`,
  -- plus `eF`'s auxiliary group closure in `cert.derivedF`, prove `cvC.levelParams = List.range e.pInfo.nl`
  -- and `cty.allLevelParamsDefined (List.range e.pInfo.nl) = true` for every constructor `j` of `k`.
  have hctor_lpd_at : ∀ (eF : FlatEntry) (heF : eF ∈ cert.derivedF)
      (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc))
      (heF_at : B.obs.flat[k]? = some (shiftFlatEntry B.obs.off eF))
      (hgrp : eF.aux = true → ∃ blk ms, Held B.obs.R' blk ∧
        (FlatView.ofStore t E₀).members blk = some ms ∧ eF.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, eF.params, eF.levels⟩ : FlatEntry) ∈ cert.derivedF)
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let T := B.entries k rc hrc
      let R := T.hrule_typed j ru hru
      R.cvC.levelParams = List.range T.e.pInfo.nl ∧
      R.cty.allLevelParamsDefined (List.range T.e.pInfo.nl) = true := by
    intro eF heF k rc hrc heF_at hgrp j ru hru
    set T := B.entries k rc hrc
    set R := T.hrule_typed j ru hru
    have hek_eq : T.e.ek = shiftFlatEntry B.obs.off eF := Option.some.inj (T.e.ek_at.symm.trans heF_at)
    have haddr_eq : T.e.paddr = eF.addr := by rw [← T.e.ek_addr, hek_eq]; rfl
    have hj_lt : j < T.indM.ctors.size := (Array.getElem?_eq_some_iff.mp R.hct).1
    -- Establish `(R.cvC.type.stripPis R.nPc).isSome = true` via `cert.root_pos` (aux=false) or `cert.aux_pos` (aux=true)
    have hstrip_nPc : (R.cvC.type.stripPis R.nPc).isSome = true := by
      cases haux : eF.aux with
      | false =>
        have hk_os : k < B.obs.os.length :=
          (B.obs.flat_aux_iff k T.e.ek T.e.ek_at).mp (by rw [hek_eq]; exact haux)
        have hk_msB : k < B.msB.size := B.obs.os_len ▸ hk_os
        obtain ⟨indk, hmsBk, hnp_k, -, -⟩ := cert.ms_indc k hk_msB
        obtain ⟨ek_o, hek_o, -, -, hek_o_addr, -⟩ := B.obs.flat_orig_at k indk hmsBk
        have haddr_k : T.e.paddr = Core.iprjAddr B.ib k := by
          have := Option.some.inj (hek_o.symm.trans T.e.ek_at)
          rw [← T.e.ek_addr, ← this, hek_o_addr, LoadedReads.memberAddr_indc]
        have hmk_R' : recordOf B.obs.R' (Core.iprjAddr B.ib k) = some (memberProjection B.ib k (.indc indk)) := by
          have hcibR' : recordOf B.obs.R' B.ib = some B.cib := held_of_agree B.obs.R'_agree hib_R' B.hcib₀
          simpa [LoadedReads.memberAddr_indc] using (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB k (.indc indk) hmsBk).1
        have hTk_cm : T.cm = memberProjection B.ib k (.indc indk) :=
          (B.obs.R'_agree (Core.iprjAddr B.ib k) _ _ hmk_R' (haddr_k ▸ T.hcm₀)).symm
        have hTk_ip : T.ip = ⟨k.toUInt64, B.ib⟩ := by
          have h1 := T.hcm_info; rw [hTk_cm] at h1; exact Ixon.ConstantInfo.iPrj.inj h1.symm
        have hk_u64 : k.toUInt64.toNat = k := by
          have h1 := B.obs.msB_lt
          exact UInt64.toNat_ofNat_of_lt (by change k < 2 ^ 64; omega)
        have hTk_blk : T.e.pInfo.blk = B.ib := by rw [T.hblk_eq, hTk_ip]
        have hTk_idx : T.e.pInfo.idx = k := by rw [T.hidx_eq, hTk_ip, hk_u64]
        have hTk_ind : T.indM = indk := by
          have hcb_eq : T.cbM = B.cib := Option.some.inj ((hTk_blk ▸ T.hcbM₀).symm.trans B.hcib₀)
          have hms_eq : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T.hcbM_muts).symm.trans B.hmsB)
          exact Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ hTk_idx ▸ T.hmsM_at).symm.trans hmsBk))
        obtain ⟨cvC', nFj', openedCur, -, -, -, -, -, hfC', hcr', -, -, -⟩ :=
          cert.root_pos k hk_msB indk hmsBk j (hTk_ind ▸ hj_lt)
        have hfC_R : env.find? (Core.keyOf t (Core.cprjAddr B.ib k j)) =
            some (.ctorInfo R.cvC R.nPc R.nFj) := by
          have h1 := R.hfindC; rw [hTk_blk, hTk_idx] at h1; exact h1
        have hfC_eq : ConstantInfo.ctorInfo cvC' cert.nP nFj' = .ctorInfo R.cvC R.nPc R.nFj :=
          Option.some.inj (hfC'.symm.trans hfC_R)
        injection hfC_eq with h1 h2 _
        rw [← h1, ← h2, ← cert.fvsP_len]
        exact stripPis_of_uNestCrest hcr'
      | true =>
        obtain ⟨eSp, bCblk, aidx, cvC_i, capsC_i, nPc_i, -, -, hfC_i, -, haddr_i,
          ⟨cmC, hcmC_Ec, hcmC_info, haidx_u64⟩, -, -, -, -⟩ := cert.aux_pos eF heF haux
        have hcmC_eq : cmC = T.cm := Option.some.inj (hcmC_Ec.symm.trans (haddr_eq ▸ T.hcmEc))
        subst hcmC_eq
        have hip_i : T.ip = ⟨aidx.toUInt64, bCblk⟩ :=
          Ixon.ConstantInfo.iPrj.inj (T.hcm_info.symm.trans hcmC_info)
        have haidx_toNat : aidx.toUInt64.toNat = aidx := UInt64.toNat_ofNat_of_lt haidx_u64
        have hT_blk : T.e.pInfo.blk = bCblk := by rw [T.hblk_eq, hip_i]
        have hT_idx : T.e.pInfo.idx = aidx := by rw [T.hidx_eq, hip_i, haidx_toNat]
        -- Recover `eF₀ := ⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ ∈ cert.derivedF`
        obtain ⟨blk', ms_a, hSblk', hmb', heF_in, hgrp_all⟩ := hgrp haux
        obtain ⟨cb', arr', hcb'_E₀, hcb'_muts, rfl⟩ := FamilyFlat.membersAt_inv hmb'
        obtain ⟨i', m', hm', heF_m⟩ := FamilyFlat.mem_indcAddrs arr'.toList 0 heF_in
        rw [Array.getElem?_toList] at hm'
        rw [Nat.zero_add] at heF_m
        have hcb'_R' : recordOf B.obs.R' blk' = some cb' := held_of_agree B.obs.R'_agree hSblk' hcb'_E₀
        have hm'_R' : recordOf B.obs.R' (IxVM.V05.memberAddr blk' i' m') = some (memberProjection blk' i' m') :=
          (B.obs.R'_usedClosed.2 blk' cb' arr' hcb'_R' hcb'_muts i' m' hm').1
        have hcm_m : T.cm = memberProjection blk' i' m' :=
          (B.obs.R'_agree eF.addr _ _ (heF_m ▸ hm'_R') (haddr_eq ▸ T.hcm₀)).symm
        have hblk'_eq : blk' = bCblk := by
          cases m' with
          | indc ind' =>
            have h1 := hcmC_info; rw [hcm_m] at h1
            exact congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj h1)
          | defn _ | recr _ =>
            have h1 := T.hcm_info; rw [hcm_m] at h1; simp [memberProjection] at h1
        subst blk'
        have hcb'_eq : cb' = T.cbM := Option.some.inj (hcb'_E₀.symm.trans (hT_blk ▸ T.hcbM₀)); subst cb'
        have harr'_eq : arr' = T.msM := Ixon.ConstantInfo.muts.inj (hcb'_muts.symm.trans T.hcbM_muts); subst arr'
        -- By `stored_ind_block_meta`, `0 < ak` and `T.msM[0]? = some (.indc ind₀)`!
        obtain ⟨cb_s, ms_s, ak_s, hcb_s, hms_s, hak_s_pos, -, haidx_lt_ak, -, hmems_s⟩ :=
          stored_ind_block_meta htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
            T.hfindM T.hcmEc T.hcm_info
            (fun cb2 ms2 hcb2 hms2 => by
              have hc2 : cb2 = T.cbM := Option.some.inj (hcb2.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb2
              have hm2 : ms2 = T.msM := Ixon.ConstantInfo.muts.inj (hms2.symm.trans T.hcbM_muts); subst ms2
              exact ⟨T.indM, T.hidx_eq ▸ T.hmsM_at⟩)
        have hcb_s_eq : cb_s = T.cbM := Option.some.inj (hcb_s.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb_s
        have hms_s_eq : ms_s = T.msM := Ixon.ConstantInfo.muts.inj (hms_s.symm.trans T.hcbM_muts); subst ms_s
        obtain ⟨ind_s0, hind_s0, -, -⟩ := hmems_s 0 hak_s_pos
        have hm0_in_ms : Core.iprjAddr bCblk 0 ∈ FamilyFlat.indcAddrs bCblk 0 T.msM.toList := by
          cases htl : T.msM.toList with
          | nil =>
            have : T.msM[0]? = none := by rw [← Array.getElem?_toList, htl]; rfl
            rw [this] at hind_s0; cases hind_s0
          | cons hd tl =>
            have hhd : hd = .indc ind_s0 := by
              have : T.msM[0]? = some hd := by rw [← Array.getElem?_toList, htl]; rfl
              exact Option.some.inj (this.symm.trans hind_s0)
            subst hhd
            simp only [FamilyFlat.indcAddrs, LoadedReads.memberAddr_indc]
            exact List.mem_cons_self ..
        have heF0_mem : (⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ : FlatEntry) ∈ cert.derivedF :=
          hgrp_all _ hm0_in_ms
        obtain ⟨eSp0, bCblk0, aidx0, cvC0, capsC0, nPc0, -, -, hfC0, -, haddr0,
          ⟨cmC0, hcmC0_Ec, hcmC0_info, haidx0_u64⟩, -, -, -, hhead0⟩ :=
          cert.aux_pos ⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ heF0_mem rfl
        have hm0_R' : recordOf B.obs.R' (Core.iprjAddr bCblk 0) = some (memberProjection bCblk 0 (.indc ind_s0)) := by
          simpa [LoadedReads.memberAddr_indc] using
            (B.obs.R'_usedClosed.2 bCblk T.cbM T.msM hcb'_R' T.hcbM_muts 0 (.indc ind_s0) hind_s0).1
        have hcmC0_eq : cmC0 = memberProjection bCblk 0 (.indc ind_s0) :=
          Option.some.inj (hcmC0_Ec.symm.trans (B.hR'_Ec _ _ hm0_R'))
        have hpair0 : aidx0 = 0 ∧ bCblk0 = bCblk := by
          rw [hcmC0_eq] at hcmC0_info
          have h1 := (Ixon.ConstantInfo.iPrj.inj hcmC0_info).symm
          have hi0 : (UInt64.ofNat aidx0).toNat = 0 := congrArg (fun x => x.idx.toNat) h1
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx0_u64] at hi0
          exact ⟨hi0, congrArg Ixon.InductiveProj.block h1⟩
        obtain ⟨haidx0_eq, hbCblk0_eq⟩ := hpair0
        subst aidx0; subst bCblk0
        obtain ⟨ak0, cIdxs0, instTys0, -, -, hcaps0_all, hcaps0_np, -, -, -, -, -, hcmem0⟩ := hhead0 rfl
        obtain ⟨ind_s0', hind_s0', ⟨cvM0', capsM0', hfM0', hcapsM0'_all, -, -⟩, -⟩ := hmems_s 0 hak_s_pos
        have hcapsC0_eq : capsC0 = capsM0' := by
          have hfM0'' : env.find? (Core.keyOf t (Core.iprjAddr bCblk 0)) = some (.indInfo cvM0' capsM0') := by
            rw [hip_i] at hfM0'; exact hfM0'
          exact (ConstantInfo.indInfo.inj (Option.some.inj (hfC0.symm.trans hfM0''))).2
        have hak0_eq : ak0 = ak_s := by
          have h := congrArg List.length (hcaps0_all.symm.trans (hcapsC0_eq ▸ hcapsM0'_all))
          simpa [List.length_map, List.length_range] using h
        have haidx_lt_ak0 : aidx < ak0 := by
          rw [hak0_eq, ← haidx_toNat]
          rw [hip_i] at haidx_lt_ak
          exact haidx_lt_ak
        obtain ⟨ind_sa, hind_sa, ⟨cvMa, capsMa, hfMa, -, -, hcapsMa_ctors⟩, -⟩ :=
          hmems_s aidx (hak0_eq ▸ haidx_lt_ak0)
        have hind_sa_eq : ind_sa = T.indM :=
          Ixon.MutConst.indc.inj (Option.some.inj (hind_sa.symm.trans (hT_idx ▸ T.hmsM_at)))
        subst hind_sa_eq
        match hcmem0 aidx haidx_lt_ak0 with
        | .mk (capsCm := capsCm) (ctors := ctors_cm) hf_cm _ _ _ _ _ hclen hctors_cm =>
          have hget_a : ((List.range ak0).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)).getD aidx default =
              Core.keyOf t (Core.iprjAddr bCblk aidx) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range haidx_lt_ak0]; rfl
          rw [hget_a] at hf_cm
          have hfMa' : env.find? (Core.keyOf t (Core.iprjAddr bCblk aidx)) = some (.indInfo cvMa capsMa) := by
            rw [hip_i] at hfMa; exact hfMa
          have hcapsCm_eq : capsCm = capsMa :=
            (ConstantInfo.indInfo.inj (Option.some.inj (hf_cm.symm.trans hfMa'))).2
          have hj_cm : j < ctors_cm.length := by
            rw [hclen, hcapsCm_eq, hcapsMa_ctors, List.length_map, List.length_range]; exact hj_lt
          match hctors_cm j hj_cm with
          | .mk (cvCj := cvCj) (nFj := nFj_cm) hf_cj hcr_cj _ _ _ =>
            have hget_c : capsCm.ctors.getD j default = Core.keyOf t (Core.cprjAddr bCblk aidx j) := by
              rw [hcapsCm_eq, hcapsMa_ctors, hip_i, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj_lt]; rfl
            rw [hget_c] at hf_cj
            have hfC' : env.find? (Core.keyOf t (Core.cprjAddr bCblk aidx j)) =
                some (.ctorInfo R.cvC R.nPc R.nFj) := by rw [← hT_blk, ← hT_idx]; exact R.hfindC
            have hcj_eq : ConstantInfo.ctorInfo cvCj _ nFj_cm = .ctorInfo R.cvC R.nPc R.nFj :=
              Option.some.inj (hf_cj.symm.trans hfC')
            injection hcj_eq with h1 h2 _
            have hst1 := stripPis_of_uNestCrest hcr_cj
            rw [stripPis_instantiateLevelParams_iff, h1, h2] at hst1
            exact hst1
    have hcv_len_eq : R.cvC.levelParams.length = T.cvM.levelParams.length :=
      ctor_lps_len_eq_ind_lps_len htwf hpin hRc.1 hEc_bas hC.store hC.indBlocks hC.storeArR
        (by rw [← T.hblk_eq, ← T.hidx_eq]; exact T.hpaddr_canon)
        T.hcmEc T.hcm_info (T.hblk_eq ▸ T.hcbMEc) T.hcbM_muts (T.hidx_eq ▸ T.hmsM_at) R.hct
        T.hfindM (by rw [← T.hblk_eq, ← T.hidx_eq]; exact R.hfindC)
        (by rw [T.hcvM_lps, List.length_range, T.hpInfo_nl]) R.hcvC_nl_ct hstrip_nPc
    have hct_nl : R.ct.lvls.toNat = T.e.pInfo.nl := by
      have h1 : T.cvM.levelParams.length = T.e.pInfo.nl := by rw [T.hcvM_lps, List.length_range]
      have h2 := R.hcvC_nl_ct
      omega
    have hcvC_lps : R.cvC.levelParams = List.range T.e.pInfo.nl := by
      rw [R.hcvC_pos, R.hcvC_nl_ct, hct_nl]
    have hcty_lpd : R.cty.allLevelParamsDefined (List.range T.e.pInfo.nl) = true := by
      have hlv_ct := (B.obs.R'_lvls.ctorTy T.e.pInfo.blk T.cbM T.msM T.e.pInfo.idx T.indM j R.ct
        T.e.pblk_held T.hcbM₀ T.hcbM_muts T.hmsM_at R.hct).2
      have hld_ct : loadedAt t (fun x => E₀.blobs.get? x) T.cbM (blockSelf t T.e.pInfo.blk T.msM)
          R.ct.lvls.toNat (mutsRoot T.msM T.e.pInfo.idx + 1 + ((j : Nat) : F)) R.ct.typ = some R.cty := by
        have hc := R.hctor_E₀
        unfold ctorAt at hc
        rw [T.hcbM₀] at hc; dsimp only at hc
        rw [T.hcbM_muts] at hc; dsimp only at hc
        rw [T.hmsM_at] at hc; dsimp only at hc
        rw [R.hct] at hc; dsimp only at hc
        cases hld : loadedAt t (fun x => E₀.blobs.get? x) T.cbM (blockSelf t T.e.pInfo.blk T.msM)
            R.ct.lvls.toNat (mutsRoot T.msM T.e.pInfo.idx + 1 + ((j : Nat) : F)) R.ct.typ with
        | none => rw [hld] at hc; cases hc
        | some cty' =>
          rw [hld] at hc
          exact congrArg some (Prod.mk.inj (Option.some.inj hc)).1
      have h1 := loadedAt_allLevelParamsDefined_of_exprLvEq hld_ct hlv_ct R.hcvC_lvEq
        (by rw [← R.hcvC_nl_ct, ← R.hcvC_pos]
            exact (hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)).2.1)
      rwa [hct_nl] at h1
    exact ⟨hcvC_lps, hcty_lpd⟩
  obtain ⟨n₀, hder0⟩ := cert.derived_eq
  obtain ⟨n₁, hder1⟩ := B.obs.flat_derived
  have hflat_eq : B.obs.flat = cert.derivedF.map (shiftFlatEntry B.obs.off) := by
    refine derivedFlatAt_eq_map_shift_of_le hV_fl_le hV_fl_cl hib_R' hder0 hder1 ?_ ?_
    · intro eF heF hsh_mem hgrp info c cty hci₀ hct₀
      obtain ⟨k, hk_fl, hk_eq⟩ := List.getElem_of_mem hsh_mem
      have hk : k < rs.size := B.obs.flat_len ▸ hk_fl
      obtain ⟨rc, hrc_eq⟩ := hfr.recrs (rs[k]'hk) (by simp)
      have hrc : rs[k]? = some (.recr rc) := by rw [Array.getElem?_eq_getElem hk, hrc_eq]
      have heF_at : B.obs.flat[k]? = some (shiftFlatEntry B.obs.off eF) := by
        rw [List.getElem?_eq_getElem hk_fl, hk_eq]
      set T := B.entries k rc hrc
      have hek_eq : T.e.ek = shiftFlatEntry B.obs.off eF := Option.some.inj (T.e.ek_at.symm.trans heF_at)
      have haddr_eq : T.e.paddr = eF.addr := by rw [← T.e.ek_addr, hek_eq]; rfl
      have hinfo_eq : info.nl = T.e.pInfo.nl ∧ info.blk = T.e.pInfo.blk ∧ info.idx = T.e.pInfo.idx ∧
          info.nctors = T.e.pInfo.nctors := by
        obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', hget', hinf'⟩ := FamilyFlat.indInfoAt_inv hci₀
        have hca_eq : ca = T.cm := Option.some.inj (hca.symm.trans (haddr_eq ▸ T.hcm₀)); subst ca
        have hpr_eq : pr = T.ip := Ixon.ConstantInfo.iPrj.inj (hpr.symm.trans T.hcm_info); subst pr
        have hcb'_eq : cb' = T.cbM := Option.some.inj (hcb'.symm.trans (T.hblk_eq ▸ T.hcbM₀)); subst cb'
        have hms'_eq : ms' = T.msM := Ixon.ConstantInfo.muts.inj (hms'.symm.trans T.hcbM_muts); subst ms'
        have hind'_eq : ind' = T.indM := Ixon.MutConst.indc.inj (Option.some.inj (hget'.symm.trans (T.hidx_eq ▸ T.hmsM_at)))
        subst ind'
        rw [hinf']
        exact ⟨T.hpInfo_nl.symm, T.hblk_eq.symm, T.hidx_eq.symm, T.hpInfo_nctors.symm⟩
      have hc_lt : c < T.indM.ctors.size := by
        unfold FlatView.ofStore FamilyFlat.ctorTypeAt at hct₀; dsimp only at hct₀
        rw [hinfo_eq.2.1, hinfo_eq.2.2.1, T.hcbM₀] at hct₀; dsimp only at hct₀
        rw [T.hcbM_muts] at hct₀; dsimp only at hct₀
        rw [T.hmsM_at] at hct₀; dsimp only at hct₀
        cases hct_c : T.indM.ctors[c]? with
        | none => rw [hct_c] at hct₀; cases hct₀
        | some ct_c => exact (Array.getElem?_eq_some_iff.mp hct_c).1
      have hc_ru : c < rc.rules.size := by rw [T.e.rules_len, T.hpInfo_nctors]; exact hc_lt
      have hru_c : rc.rules[c]? = some (rc.rules[c]'hc_ru) := Array.getElem?_eq_getElem hc_ru
      set R := T.hrule_typed c _ hru_c
      have hcty_eq : R.cty = cty := by
        have h1 := R.hctor_E₀
        unfold ctorAt at h1
        unfold FlatView.ofStore FamilyFlat.ctorTypeAt at hct₀; dsimp only at hct₀
        rw [hinfo_eq.2.1, hinfo_eq.2.2.1] at hct₀
        rw [T.hcbM₀] at h1 hct₀; dsimp only at h1 hct₀
        rw [T.hcbM_muts] at h1 hct₀; dsimp only at h1 hct₀
        rw [T.hmsM_at] at h1 hct₀; dsimp only at h1 hct₀
        rw [R.hct] at h1 hct₀; dsimp only at h1 hct₀
        cases hld : loadedAt t (fun x => E₀.blobs.get? x) T.cbM (blockSelf t T.e.pInfo.blk T.msM)
            R.ct.lvls.toNat (mutsRoot T.msM T.e.pInfo.idx + 1 + ((c : Nat) : F)) R.ct.typ with
        | none => rw [hld] at h1; cases h1
        | some cty' =>
          rw [hld] at h1 hct₀
          exact (Prod.mk.inj (Option.some.inj h1)).1.symm.trans (Option.some.inj hct₀)
      rw [hinfo_eq.1, ← hcty_eq]
      exact (hctor_lpd_at eF heF k rc hrc heF_at hgrp c _ hru_c).2
    · intro eF heF hsh_mem info hci₀
      obtain ⟨k, hk_fl, hk_eq⟩ := List.getElem_of_mem hsh_mem
      have hk : k < rs.size := B.obs.flat_len ▸ hk_fl
      obtain ⟨rc, hrc_eq⟩ := hfr.recrs (rs[k]'hk) (by simp)
      have hrc : rs[k]? = some (.recr rc) := by rw [Array.getElem?_eq_getElem hk, hrc_eq]
      have heF_at : B.obs.flat[k]? = some (shiftFlatEntry B.obs.off eF) := by
        rw [List.getElem?_eq_getElem hk_fl, hk_eq]
      set T := B.entries k rc hrc
      have hek_eq : T.e.ek = shiftFlatEntry B.obs.off eF := Option.some.inj (T.e.ek_at.symm.trans heF_at)
      have haddr_eq : T.e.paddr = eF.addr := by rw [← T.e.ek_addr, hek_eq]; rfl
      have hinfo_nl : info.nl = T.e.pInfo.nl := by
        obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', hget', hinf'⟩ := FamilyFlat.indInfoAt_inv hci₀
        have hca_eq : ca = T.cm := Option.some.inj (hca.symm.trans (haddr_eq ▸ T.hcm₀)); subst ca
        have hpr_eq : pr = T.ip := Ixon.ConstantInfo.iPrj.inj (hpr.symm.trans T.hcm_info); subst pr
        have hcb'_eq : cb' = T.cbM := Option.some.inj (hcb'.symm.trans (T.hblk_eq ▸ T.hcbM₀)); subst cb'
        have hms'_eq : ms' = T.msM := Ixon.ConstantInfo.muts.inj (hms'.symm.trans T.hcbM_muts); subst ms'
        have hind'_eq : ind' = T.indM := Ixon.MutConst.indc.inj (Option.some.inj (hget'.symm.trans (T.hidx_eq ▸ T.hmsM_at)))
        subst ind'
        rw [hinf', T.hpInfo_nl]
      have hlen_sh : eF.levels.length = T.e.ek.levels.length := by rw [hek_eq, shiftFlatEntry, List.length_map]
      rw [hlen_sh, T.hek_lvls_len, hinfo_nl]
  -- 5. Derive `haux_head` and `hctor_lpd` globally from `hflat_eq` + `derivedFlatAt_aux_group_closed_on`
  have hgrp_all_cert : ∀ eF ∈ cert.derivedF, eF.aux = true →
      ∃ blk ms, Held B.obs.R' blk ∧ (FlatView.ofStore t E₀).members blk = some ms ∧ eF.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, eF.params, eF.levels⟩ : FlatEntry) ∈ cert.derivedF := by
    intro eF heF haux
    have hsh_mem : shiftFlatEntry B.obs.off eF ∈ B.obs.flat := by
      rw [hflat_eq]; exact List.mem_map_of_mem heF
    obtain ⟨blk, ms, hSblk, hmb, hin, hall⟩ :=
      derivedFlatAt_aux_group_closed_on hV_fl_cl hib_R' hder1 (shiftFlatEntry B.obs.off eF) hsh_mem haux
    refine ⟨blk, ms, hSblk, hmb, hin, fun m hm => ?_⟩
    have hm_in := hall m hm
    rw [hflat_eq] at hm_in
    obtain ⟨x, hx_cert, hx_sh⟩ := List.mem_map.mp hm_in
    have hx_eq : x = ⟨m, true, eF.params, eF.levels⟩ := shiftFlatEntry_inj B.obs.off hx_sh
    exact hx_eq ▸ hx_cert
  have haux_head : ∀ eF ∈ cert.derivedF, eF.aux = true →
      ∀ bCblk aidx cmC,
        eF.addr = Core.iprjAddr bCblk aidx →
        recordOf Ec eF.addr = some cmC →
        cmC.info = .iPrj ⟨aidx.toUInt64, bCblk⟩ →
        (⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ : FlatEntry) ∈ cert.derivedF := by
    intro eF heF haux bCblk aidx cmC haddr_eF hcmC_Ec hcmC_info
    have hsh_mem : shiftFlatEntry B.obs.off eF ∈ B.obs.flat := by
      rw [hflat_eq]; exact List.mem_map_of_mem heF
    obtain ⟨k, hk_fl, hk_eq⟩ := List.getElem_of_mem hsh_mem
    have hk : k < rs.size := B.obs.flat_len ▸ hk_fl
    obtain ⟨rc, hrc_eq⟩ := hfr.recrs (rs[k]'hk) (by simp)
    have hrc : rs[k]? = some (.recr rc) := by rw [Array.getElem?_eq_getElem hk, hrc_eq]
    set T := B.entries k rc hrc
    have hek_eq : T.e.ek = shiftFlatEntry B.obs.off eF :=
      Option.some.inj (T.e.ek_at.symm.trans (by rw [List.getElem?_eq_getElem hk_fl, hk_eq]))
    have haddr_T : T.e.paddr = eF.addr := by rw [← T.e.ek_addr, hek_eq]; rfl
    have hcm_eq : cmC = T.cm := Option.some.inj (hcmC_Ec.symm.trans (haddr_T ▸ T.hcmEc))
    subst hcm_eq
    have hip_eq : T.ip = ⟨aidx.toUInt64, bCblk⟩ :=
      Ixon.ConstantInfo.iPrj.inj (T.hcm_info.symm.trans hcmC_info)
    obtain ⟨blk', ms_a, hSblk', hmb', heF_in, hall⟩ := hgrp_all_cert eF heF haux
    obtain ⟨cb', arr', hcb'_E₀, hcb'_muts, rfl⟩ := FamilyFlat.membersAt_inv hmb'
    obtain ⟨i', m', hm', heF_m⟩ := FamilyFlat.mem_indcAddrs arr'.toList 0 heF_in
    rw [Array.getElem?_toList] at hm'
    rw [Nat.zero_add] at heF_m
    have hcb'_R' : recordOf B.obs.R' blk' = some cb' := held_of_agree B.obs.R'_agree hSblk' hcb'_E₀
    have hm'_R' : recordOf B.obs.R' (IxVM.V05.memberAddr blk' i' m') = some (memberProjection blk' i' m') :=
      (B.obs.R'_usedClosed.2 blk' cb' arr' hcb'_R' hcb'_muts i' m' hm').1
    have hcm_m : T.cm = memberProjection blk' i' m' :=
      (B.obs.R'_agree eF.addr _ _ (heF_m ▸ hm'_R') (haddr_T ▸ T.hcm₀)).symm
    have hblk'_eq : blk' = bCblk := by
      cases m' with
      | indc ind' =>
        have h1 := hcmC_info; rw [hcm_m] at h1
        exact congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj h1)
      | defn _ | recr _ =>
        have h1 := T.hcm_info; rw [hcm_m] at h1; simp [memberProjection] at h1
    subst blk'
    have hT_blk' : T.e.pInfo.blk = bCblk := by rw [T.hblk_eq, hip_eq]
    have hcb'_eq : cb' = T.cbM := Option.some.inj (hcb'_E₀.symm.trans (hT_blk' ▸ T.hcbM₀))
    subst cb'
    have harr'_eq : arr' = T.msM := Ixon.ConstantInfo.muts.inj (hcb'_muts.symm.trans T.hcbM_muts); subst arr'
    obtain ⟨cb_s, ms_s, ak_s, hcb_s, hms_s, hak_s_pos, -, -, -, hmems_s⟩ :=
      stored_ind_block_meta htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
        T.hfindM T.hcmEc T.hcm_info
        (fun cb2 ms2 hcb2 hms2 => by
          have hc2 : cb2 = T.cbM := Option.some.inj (hcb2.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb2
          have hm2 : ms2 = T.msM := Ixon.ConstantInfo.muts.inj (hms2.symm.trans T.hcbM_muts); subst ms2
          exact ⟨T.indM, T.hidx_eq ▸ T.hmsM_at⟩)
    have hcb_s_eq : cb_s = T.cbM := Option.some.inj (hcb_s.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb_s
    have hms_s_eq : ms_s = T.msM := Ixon.ConstantInfo.muts.inj (hms_s.symm.trans T.hcbM_muts); subst ms_s
    obtain ⟨ind_s0, hind_s0, -, -⟩ := hmems_s 0 hak_s_pos
    have hm0_in_ms : Core.iprjAddr bCblk 0 ∈ FamilyFlat.indcAddrs bCblk 0 T.msM.toList := by
      cases htl : T.msM.toList with
      | nil =>
        have : T.msM[0]? = none := by rw [← Array.getElem?_toList, htl]; rfl
        rw [this] at hind_s0; cases hind_s0
      | cons hd tl =>
        have hhd : hd = .indc ind_s0 := by
          have : T.msM[0]? = some hd := by rw [← Array.getElem?_toList, htl]; rfl
          exact Option.some.inj (this.symm.trans hind_s0)
        subst hhd
        simp only [FamilyFlat.indcAddrs, LoadedReads.memberAddr_indc]
        exact List.mem_cons_self ..
    exact hall _ hm0_in_ms
  refine ⟨{
    cert := cert, hnp_eq := hnp_eq, hbnl_eq := hbnl_eq, hflat_eq := hflat_eq
    haux_head := haux_head
    hctor_lpd := fun k rc hrc j ru hru => by
      have hk : k < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      have hk_der : k < cert.derivedF.length := by
        have := B.obs.flat_len; rw [hflat_eq, List.length_map] at this; omega
      have heF_mem : cert.derivedF[k]'hk_der ∈ cert.derivedF := List.getElem_mem hk_der
      have heF_at : B.obs.flat[k]? = some (shiftFlatEntry B.obs.off (cert.derivedF[k]'hk_der)) := by
        rw [hflat_eq, List.getElem?_map, List.getElem?_eq_getElem hk_der]; rfl
      exact hctor_lpd_at (cert.derivedF[k]'hk_der) heF_mem k rc hrc heF_at
        (hgrp_all_cert _ heF_mem) j ru hru
  }⟩

end IxVM.Refinement.Assembly
