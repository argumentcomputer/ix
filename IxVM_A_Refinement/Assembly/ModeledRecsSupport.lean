import IxVM_A_Refinement.Assembly.ModeledBlockHelpers
import IxVM_A_Refinement.Assembly.ModeledRecsCertLift
import IxVM_A_Refinement.Assembly.NativeAliasSort
import IxVM_A_Refinement.Assembly.NativeBlockCtorSpecs
import IxVM_A_Refinement.Assembly.TypingRecLateFamilyKey
import IxVM_A_Refinement.Assembly.TypingRecLateNativeRead
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.Decl.ModeledRecsSpec
import IxVM_A_Refinement.Decl.ModeledRecsObs
import IxVM_A_Refinement.Decl.NativeFront

/-! # Support Lemmas for Modeled Recursor Blocks

Provides the pure algebraic, store, observation, and transport lemmas consumed by
`ModeledRecsHelpers` and `ModeledRecsStep`:

1. **Store & basis helpers**: `unionBasis_storeIndParamsOk`, `basisRows_muts_single_no_refs`,
   `basisStore_inLogic`, `basisEnv_ind_constsAtLevels`, `indKeyAt_of_prov_mr`,
   `iprj_addr_canonical_of_prov_mr`.
2. **`ExprEqPW` & `derivedFlatAt` helpers**:
   - `exprEqPW_constsResolve`, `exprEqPW_nativeDomFlat`, `exprEqPW_nativeCtorFlat`,
     `exprInstLevels_nativeDomFlat`, `exprInstLevels_nativeCtorFlat`,
     `constsAtLevels_stripPis_getAppFn_eq`.
   - `derivedFlatAt_length_eq_one_of_nativeCtorFlat` &
     `derivedFlatAt_length_eq_one_of_no_refs_single` (ruling out native and basis blocks from
     multi-recursor families `1 < rs.size`).
   - `derivedFlatAt_aux_group_closed` (every auxiliary container entry brings its entire mutual
     block `0 ..< ak` at identical `(levels, params)`).
3. **Unfold & `constsResolve` closure**: `unfold_constsResolve_of_prov_mr`,
   `hnfSpine_constsResolve`, `whnfTele_constsResolve`, `collectDoms_constsResolve`,
   `fieldsClassify_constsResolve`, `recTypeAt_constsResolve`, `ruleBody_constsResolve`,
   `ruleGenPos_constsResolve`.
4. **Elimination-offset, canonical reader, and header-let extractions**:
   - `off_one_implies_resSort_ne_zero` (from `check_modeled_block_info`'s `get_result_sort_level`
     and `level_is_not_zero`).
   - `loadedAt_to_recParam_canonAnn` & `canonRules_of_loadedAt`.
   - `head_has_let_rawTm`, `rec_header_lets_major_rawTm`, `familyKey_and_majorKey_of_header_lets`.
5. **`RecCtorFieldsCheckedJ` transport across `ClassGenEqPW`**:
   - `recCtorFieldsCheckedJ_of_classGenEqPW`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.Decl
open IxVM.Refinement.Typing
open IxVM.Refinement.Binding (StoreLevelsParams KeyIn)
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon hiding KeyIn
open Ix.Kernel (Mode ConstantInfo ConstantVal IndCaps RecRule ProjTable Key Level LevelParam
  Expr Env EnvExt BinderMeta openPisAtFvars ClassGen TargetMajor ClassCtor instPisWith
  targetCtorAt ClassField)
open Ix.Kernel.Model.Uniform
open Ix.Kernel.Semantics (WrapRel WrapDom WrapT ConsumeStar letFree)

/-! ## Section 1: Store, basis, and provenance helpers -/

/-- Counterpart to `unionBasis_storeLevelsOk` for `StoreIndParamsOk`. -/
theorem unionBasis_storeIndParamsOk {t : Ix.Kernel.RoleTable} {R₁ E₀ Ec : Ixon.Env}
    (hRc : RecordsFor R₁ Ec)
    (hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c)
    (hLP : StoreLevelsParams t R₁) :
    StoreIndParamsOk E₀ (Held (unionBasis R₁)) := by
  have hR_Ec : ∀ y c, recordOf R₁ y = some c → recordOf Ec y = some c :=
    fun y c hy => (recordOf_eq_recordAt_of_decoded hRc.1 y).trans (hRc.2.1 y c hy)
  have hagree : ∀ y c₁ c₂, recordOf (unionBasis R₁) y = some c₁ → recordOf E₀ y = some c₂ →
      c₁ = c₂ := by
    intro y c₁ c₂ h1 h2
    exact (unionBasis_agree hRc (fun a c ha => by
      rw [← recordOf_eq_recordAt_of_decoded hRc.1 a]; exact hE₀_Ec a c ha)).2 y c₁ c₂ h1 h2
  have hparR : StoreIndParamsOk Ec (Held R₁) := (hLP Ec hR_Ec).2
  have hcases : ∀ a c, Held (unionBasis R₁) a → recordOf E₀ a = some c →
      recordOf StoreInhabit.basisStore a = some c ∨ recordOf R₁ a = some c := by
    intro a c ha hc₀
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ha
    have heq : c₁ = c := hagree a c₁ c hc₁ hc₀
    subst heq
    exact recordOf_unionBasis_cases hc₁
  refine ⟨?_, ?_⟩
  · intro b cb ms i ind j ct hb hcb₀ hms hi hj
    rcases hcases b cb hb hcb₀ with hbas | hr
    · exact (((unitLevelsAndParamsOk_of_basis (t := t) (E₀ := E₀) hbas).mutInd ms i ind hms hi).2.1 j ct hj).2.2
    · exact hparR.ctorParams b cb ms i ind j ct (Option.isSome_iff_exists.mpr ⟨cb, hr⟩)
        (hE₀_Ec b cb hcb₀) hms hi hj
  · intro b cb ms i₁ i₂ ind₁ ind₂ hb hcb₀ hms hi₁ hi₂
    rcases hcases b cb hb hcb₀ with hbas | hr
    · exact ((unitLevelsAndParamsOk_of_basis (t := t) (E₀ := E₀) hbas).mutInd ms i₁ ind₁ hms hi₁).2.2 i₂ ind₂ hi₂
    · exact hparR.blockParams b cb ms i₁ i₂ ind₁ ind₂ (Option.isSome_iff_exists.mpr ⟨cb, hr⟩)
        (hE₀_Ec b cb hcb₀) hms hi₁ hi₂

private theorem basisRows_muts_single_no_refs_check :
    StoreInhabit.basisRows.all (fun e => match e.2.info with
      | .muts ms => ms.size == 1 && e.2.refs.isEmpty
      | _ => true) = true := by
  decide +kernel

/-- Every `.muts` block in `StoreInhabit.basisRows` has size `1` and empty `refs`. -/
theorem basisRows_muts_single_no_refs {a : _root_.Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst}
    (h : recordOf StoreInhabit.basisStore a = some c) (hms : c.info = .muts ms) :
    ms.size = 1 ∧ c.refs.isEmpty = true := by
  have hmem := StoreInhabit.store_record_inv h
  have hall := List.all_eq_true.mp basisRows_muts_single_no_refs_check (a, c) hmem
  simp only [hms, Bool.and_eq_true, beq_iff_eq] at hall
  exact hall

private theorem basisRows_inLogic_check :
    StoreInhabit.basisRows.all (fun e => match e.2.info with
      | .defn d => (Ix.Kernel.Reader.safetyDecline d).isNone
      | .axio a => !a.isUnsafe
      | .recr r => !r.isUnsafe
      | .muts ms => ms.toList.all fun m => match m with
        | .defn d => (Ix.Kernel.Reader.safetyDecline d).isNone
        | .indc i => !i.isUnsafe && i.ctors.toList.all (fun c => !c.isUnsafe)
        | .recr r => !r.isUnsafe
      | _ => true) = true := by
  decide +kernel

/-- Every record in `StoreInhabit.basisStore` lies in `InLogic`. -/
theorem basisStore_inLogic {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf StoreInhabit.basisStore a = some c) : InLogic c := by
  have hmem := StoreInhabit.store_record_inv h
  have hall := List.all_eq_true.mp basisRows_inLogic_check (a, c) hmem
  cases hinfo : c.info with
  | defn d =>
    simp only [hinfo, Option.isNone_iff_eq_none] at hall
    simpa [InLogic, hinfo] using hall
  | axio ax =>
    simp only [hinfo, Bool.not_eq_true'] at hall
    simpa [InLogic, hinfo] using hall
  | recr rc =>
    simp only [hinfo, Bool.not_eq_true'] at hall
    simpa [InLogic, hinfo] using hall
  | muts ms =>
    simp only [hinfo, List.all_eq_true] at hall
    simp only [InLogic, hinfo]
    intro m hm
    have hm' := hall m hm
    cases m with
    | defn d =>
      simp only [Option.isNone_iff_eq_none] at hm'
      exact hm'
    | indc ind =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hm'
      exact ⟨hm'.1, fun ct hct => hm'.2 ct hct⟩
    | recr rc =>
      simp only [Bool.not_eq_true'] at hm'
      exact hm'
  | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ =>
    simp [InLogic, hinfo]

private theorem basisRows_iprj_canon_check :
    StoreInhabit.basisRows.all (fun e => match e.2.info with
      | .iPrj ip =>
        e.1 == Core.iprjAddr ip.block ip.idx.toNat &&
        e.2.sharing.isEmpty && e.2.refs.isEmpty && e.2.univs.isEmpty && e.2.binders.isEmpty
      | _ => true) = true := by
  decide +kernel

/-- Every `.iPrj` record in `StoreInhabit.basisStore` is stored at its canonical `iprjAddr` with
empty tables. -/
theorem basisStore_iprj_canon {a : _root_.Address} {c : Ixon.Constant} {ip : Ixon.InductiveProj}
    (h : recordOf StoreInhabit.basisStore a = some c) (hinfo : c.info = .iPrj ip) :
    a = Core.iprjAddr ip.block ip.idx.toNat ∧
      c = ⟨.iPrj ip, #[], #[], #[], #[]⟩ := by
  have hmem := StoreInhabit.store_record_inv h
  have hall := List.all_eq_true.mp basisRows_iprj_canon_check (a, c) hmem
  simp only [hinfo, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hall
  refine ⟨hall.1.1.1.1, ?_⟩
  cases c with
  | mk info sh rf uv bd =>
    simp only at hinfo hall
    subst hinfo
    rcases hall with ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl

private def constsAtLevelsCheck (T : KKey) (us : List Level) : KExpr → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => true
  | .const c vs => if c == T then vs == us else true
  | .app f a => constsAtLevelsCheck T us f && constsAtLevelsCheck T us a
  | .lam t b _ | .forallE t b _ => constsAtLevelsCheck T us t && constsAtLevelsCheck T us b
  | .letE t v b _ => constsAtLevelsCheck T us t && constsAtLevelsCheck T us v && constsAtLevelsCheck T us b
  | .proj _ _ e => constsAtLevelsCheck T us e

private theorem constsAtLevels_of_check {T : KKey} {us : List Level} :
    ∀ {e : KExpr}, constsAtLevelsCheck T us e = true → ConstsAtLevels [T] us e := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro _; trivial
  | const c vs =>
    intro h hc
    have hce : c = T := List.mem_singleton.mp hc
    subst hce
    simp [constsAtLevelsCheck] at h
    exact h
  | app f a ihf iha =>
    intro h
    simp only [constsAtLevelsCheck, Bool.and_eq_true] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro h
    simp only [constsAtLevelsCheck, Bool.and_eq_true] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [constsAtLevelsCheck, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe =>
    intro h
    exact ihe h

private theorem basisEnv_ind_ctors_check :
    TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .indInfo cv caps =>
        cv.name == Ix.Kernel.quotName ||
        (caps.all == [cv.name] &&
         caps.ctors.all (fun cn => match TableInhabit.basisEnv.find? cn with
           | some (.ctorInfo cvC nP nF) =>
             nP == caps.nparams &&
             match cvC.type.stripPis nP with
             | some (_, body) => constsAtLevelsCheck cv.name (cvC.levelParams.map .param) body
             | none => false
           | _ => false))
      | _ => true) = true := by
  decide +kernel

/-- Every non-`Quot` inductive type in `TableInhabit.basisEnv` is a singleton group
(`caps.all = [T]`) whose stored constructors satisfy `ConstsAtLevels [T] (cvC.levelParams.map .param)`
after stripping `nP` parameter binders. -/
theorem basisEnv_ind_constsAtLevels {T : KKey} {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (hneQ : T ≠ Ix.Kernel.quotName)
    (hf : TableInhabit.basisEnv.find? T = some (.indInfo cv caps)) :
    caps.all = [T] ∧
    ∀ cn ∈ caps.ctors, ∃ cvC nF,
      TableInhabit.basisEnv.find? cn = some (.ctorInfo cvC caps.nparams nF) ∧
      ∀ pbs body, cvC.type.stripPis caps.nparams = some (pbs, body) →
        ConstsAtLevels [T] (cvC.levelParams.map .param) body := by
  have hT : cv.name = T := Ix.Kernel.Semantics.Env.find?_name hf
  subst hT
  have hmem : ConstantInfo.indInfo cv caps ∈ TableInhabit.basisEnv.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hf
  have hok := List.all_eq_true.mp basisEnv_ind_ctors_check _ hmem
  have hneQb : (cv.name == Ix.Kernel.quotName) = false := beq_false_of_ne hneQ
  simp only [hneQb, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  refine ⟨hok.1, fun cn hcn => ?_⟩
  have hc := hok.2 cn hcn
  cases hfc : TableInhabit.basisEnv.find? cn with
  | none => rw [hfc] at hc; cases hc
  | some ciC =>
    rw [hfc] at hc
    cases ciC with
    | ctorInfo cvC nP nF =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hst⟩ := hc
      refine ⟨cvC, nF, rfl, fun pbs body hs => ?_⟩
      rw [hs] at hst
      exact constsAtLevels_of_check hst
    | _ => simp at hc

private theorem basisRoleOrder_prelude_inStore_mr :
    TableInhabit.basisRoleOrder.all (fun r =>
      preludeRoles.contains r &&
      match RoleVal.committedDefaultRoleTable.addressOf? r with
      | some a => StoreInhabit.hasKey a
      | none => false) = true := by
  decide +kernel

private theorem reservedBasisNames_role_mr {k : KKey}
    (h : Ix.Kernel.reservedBasisNames.contains k = true) :
    ∃ r : Ix.Kernel.Role, k = .role r ∧ r ∈ TableInhabit.basisRoleOrder := by
  have hmem : k ∈ (Ix.Kernel.reservedBasisNames : List KKey) := List.mem_of_elem_eq_true h
  have hdec : (Ix.Kernel.reservedBasisNames : List KKey).all (fun x => match x with
      | .role r => TableInhabit.basisRoleOrder.contains r
      | _ => false) = true := by decide +kernel
  have hok := List.all_eq_true.mp hdec k hmem
  cases k with
  | role r => exact ⟨r, rfl, List.mem_of_elem_eq_true hok⟩
  | id _ | aux _ _ => simp at hok

theorem basisRole_in_basisStore_mr {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    (hpin : PreludePinned t) {r : Ix.Kernel.Role} (hr : r ∈ TableInhabit.basisRoleOrder) :
    ∃ a c, t.addressOf? r = some a ∧ Core.keyOf t a = .role r ∧
      recordOf StoreInhabit.basisStore a = some c := by
  obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hrb := List.all_eq_true.mp basisRoleOrder_prelude_inStore_mr r hr
  simp only [Bool.and_eq_true] at hrb
  have hpre_r : r ∈ preludeRoles := List.mem_of_elem_eq_true hrb.1
  have had_eq : t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
    rw [hpre r hpre_r, ht₀]
  cases ha : RoleVal.committedDefaultRoleTable.addressOf? r with
  | none => rw [ha] at hrb; cases hrb.2
  | some a =>
    rw [ha] at hrb had_eq
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (StoreInhabit.isSome_of_hasKey hrb.2)
    exact ⟨a, c, had_eq, Core.keyOf_of_addressOf htwf had_eq, hc⟩

/-- Every key in `TableInhabit.basisEnv` is a basis role in `TableInhabit.basisRoleOrder`. -/
private theorem pinnedBasis_role_mr {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r : Ix.Kernel.Role, ci.name = .role r ∧ r ∈ TableInhabit.basisRoleOrder := by
  let allKinds : List Ix.Kernel.BasisKind := [.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]
  have hdec : allKinds.all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun c => match c.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by decide +kernel
  obtain ⟨kind, hmem⟩ := h
  have hk_all : kind ∈ allKinds := by cases kind <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hmem
  cases hn : ci.name with
  | role r => rw [hn] at hok; exact ⟨r, rfl, List.mem_of_elem_eq_true hok⟩
  | id _ | aux _ _ => rw [hn] at hok; cases hok

/-- Every stored base-key `.iPrj` constant in `env` lives at its canonical `iprjAddr` and has
`IndKeyAt t (recordOf E₀)` (including `InLogic cb`). -/
theorem iprj_canon_and_indKeyAt_of_prov_mr {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true) (hpin : PreludePinned t)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci)
    {k : KKey} {a : _root_.Address} {ca cb : Ixon.Constant} {ip : Ixon.InductiveProj}
    {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    (hf : (env.find? k).isSome = true) (ha : keyAddr t k = some a)
    (hca : recordOf E₀ a = some ca) (hip : ca.info = .iPrj ip)
    (hcb : recordOf E₀ ip.block = some cb) (hms : cb.info = .muts ms)
    (hind : ms[ip.idx.toNat]? = some (.indc ind)) :
    a = Core.iprjAddr ip.block ip.idx.toNat ∧
      Core.keyOf t a = k ∧
      IndKeyAt t (recordOf E₀) k ip.block ip.idx.toNat ind := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hf
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  have hnotAux : (!isModelAux ci) = true := by
    cases hk : k with
    | role _ | id _ =>
      simp only [isModelAux, hname, hk]; rfl
    | aux _ _ => simp [hk, keyAddr] at ha
  have hmem_cl : ci ∈ (claimedEnv env).consts := by
    rw [claimedEnv, List.mem_filter]
    exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, hnotAux⟩
  have hka : Core.keyOf t a = k := by
    cases hk : k with
    | role r =>
      simp only [hk, keyAddr] at ha
      exact Core.keyOf_of_addressOf htwf ha
    | id x =>
      simp only [hk, keyAddr, Option.some.injEq] at ha
      subst ha
      rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
      · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName, Ix.Kernel.auxKey] at hname
        rw [hk] at hname; cases hname
      · obtain ⟨r, hr, -⟩ := pinnedBasis_role_mr hpb
        rw [hname, hk] at hr; cases hr
      · have hkn : ci₀.name = Core.keyOf t a' := readsIn_name hr₀
        have heq : ci₀.name = ci.name := hst.name_eq.symm
        rw [heq, hname, hk] at hkn
        have ha_eq : x = a' := by
          unfold Core.keyOf at hkn
          cases hr? : t.bound.find? (·.2 == a') with
          | none => rw [hr?] at hkn; cases hkn; rfl
          | some p => rw [hr?] at hkn; cases hkn
        subst ha_eq; exact hkn.symm
    | aux _ _ => simp [hk, keyAddr] at ha
  rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
  · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName, Ix.Kernel.auxKey] at hname
    rw [← hname] at ha; simp [keyAddr] at ha
  · obtain ⟨r, hr_name, hr_ord⟩ := pinnedBasis_role_mr hpb
    rw [hname] at hr_name; subst hr_name
    obtain ⟨a_b, c_b, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
    have ha_eq : a = a_b := Core.keyOf_inj htwf (hka.trans hkb.symm)
    subst ha_eq
    have hca_eq : ca = c_b := (hR_agree a c_b ca (hR_bas a c_b hcb_st) hca).symm
    subst hca_eq
    obtain ⟨ha_can, hca_proj⟩ := basisStore_iprj_canon hcb_st hip
    have hown : Held StoreInhabit.basisStore ip.block := by
      have h := (StoreInhabit.store_usedClosed.1 a ca hcb_st).1
      simpa [Ix.Cert.ownerOf, hip] using h
    obtain ⟨cb_b, hcb_b⟩ := Option.isSome_iff_exists.mp hown
    have hcb_eq : cb = cb_b := (hR_agree ip.block cb_b cb (hR_bas ip.block cb_b hcb_b) hcb).symm
    subst hcb_eq
    have hlog := basisStore_inLogic hcb_b
    refine ⟨ha_can, hka, a, ca, ip, cb, ms, hka.symm, hca, hip, rfl, rfl,
      hcb, hms, hind, ?_, ?_, hlog⟩
    · rw [hca_proj]; unfold memberProjection
      have hi64 : ip.idx.toNat.toUInt64 = ip.idx := UInt64.ofNat_toNat
      simp [hi64]
    · rw [ha_can]; exact (LoadedReads.memberAddr_indc ip.block ip.idx.toNat ind).symm
  · have hkn : ci₀.name = Core.keyOf t a' := readsIn_name hr₀
    have heq : ci₀.name = k := hst.name_eq.symm.trans hname
    have ha_eq : a = a' := Core.keyOf_inj htwf (hka.trans (heq.symm.trans hkn))
    subst ha_eq
    obtain ⟨ca', hcaR, hbody⟩ := hr₀
    have hca_eq : ca = ca' := (hR_agree a ca' ca hcaR hca).symm
    subst hca_eq
    rw [hip] at hbody
    obtain ⟨cb', ms', ind', hmat, -⟩ := hbody
    obtain ⟨hcbR, hms', hind', hca_mem, ha_mem, hlog'⟩ := hmat
    have hcb_eq : cb = cb' := (hR_agree ip.block cb' cb hcbR hcb).symm
    subst hcb_eq
    have hms_eq : ms = ms' := (Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)).symm
    subst hms_eq
    have hind_eq : ind = ind' := (Ixon.MutConst.indc.inj (Option.some.inj (hind'.symm.trans hind))).symm
    subst hind_eq
    have ha_can : a = Core.iprjAddr ip.block ip.idx.toNat := by
      rw [ha_mem]; exact LoadedReads.memberAddr_indc ip.block ip.idx.toNat ind
    exact ⟨ha_can, hka, a, ca, ip, cb, ms, hka.symm, hca, hip, rfl, rfl,
      hcb, hms, hind, hca_mem, ha_mem, hlog'⟩

/-! ## Section 2: `ExprEqPW`, `ConstsAtLevels`, and `derivedFlatAt` helpers -/

private theorem forall₂_getElem_mr {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R (xs[i]'h1) (ys[i]'h2)
  | [], [], .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons hr _, 0, _, _ => hr
  | _ :: _, _ :: _, .cons _ hrest, i + 1, h1, h2 =>
    forall₂_getElem_mr hrest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem forall₂_of_getElem_mr {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R (xs[i]'h1) (ys[i]'h2)) →
      List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: xs, _ :: ys, hlen, h =>
    .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall₂_of_getElem_mr (by simpa using hlen) fun i h1 h2 =>
        h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

theorem exprEqPW_constsResolve {env : Env .anon} :
    ∀ {e₁ e₂ : KExpr}, e₁.hasFvar = false → ExprEqPW e₁ e₂ →
      e₁.constsResolve env = e₂.constsResolve env
  | .bvar _, .bvar _, _, _ => rfl
  | .fvar _ _, .fvar _ _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .sort _, .sort _, _, _ => rfl
  | .lit _, .lit _, _, rfl => rfl
  | .const n₁ _, .const n₂ _, _, h => by simp [Expr.constsResolve, h.1]
  | .app f₁ a₁, .app f₂ a₂, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp [Expr.constsResolve, exprEqPW_constsResolve hfv.1 h.1, exprEqPW_constsResolve hfv.2 h.2]
  | .lam t₁ b₁ _, .lam t₂ b₂ _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp [Expr.constsResolve, exprEqPW_constsResolve hfv.1 h.1, exprEqPW_constsResolve hfv.2 h.2.1]
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp [Expr.constsResolve, exprEqPW_constsResolve hfv.1 h.1, exprEqPW_constsResolve hfv.2 h.2.1]
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp [Expr.constsResolve, exprEqPW_constsResolve hfv.1.1 h.1,
      exprEqPW_constsResolve hfv.1.2 h.2.1, exprEqPW_constsResolve hfv.2 h.2.2]
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, hfv, h => by
    simp only [Expr.hasFvar] at hfv
    simp [Expr.constsResolve, h.1, exprEqPW_constsResolve hfv h.2.2]
  | .bvar _, .fvar _ _, _, h | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h
  | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _, _, h | .bvar _, .forallE _ _ _, _, h
  | .bvar _, .letE _ _ _ _, _, h | .bvar _, .lit _, _, h | .bvar _, .proj _ _ _, _, h
  | .fvar _ _, .bvar _, _, h | .fvar _ _, .sort _, _, h | .fvar _ _, .const _ _, _, h
  | .fvar _ _, .app _ _, _, h | .fvar _ _, .lam _ _ _, _, h | .fvar _ _, .forallE _ _ _, _, h
  | .fvar _ _, .letE _ _ _ _, _, h | .fvar _ _, .lit _, _, h | .fvar _ _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _ _, _, h | .sort _, .const _ _, _, h
  | .sort _, .app _ _, _, h | .sort _, .lam _ _ _, _, h | .sort _, .forallE _ _ _, _, h
  | .sort _, .letE _ _ _ _, _, h | .sort _, .lit _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _ _, _, h | .const _ _, .sort _, _, h
  | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _, _, h | .const _ _, .forallE _ _ _, _, h
  | .const _ _, .letE _ _ _ _, _, h | .const _ _, .lit _, _, h | .const _ _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _ _, _, h | .app _ _, .sort _, _, h
  | .app _ _, .const _ _, _, h | .app _ _, .lam _ _ _, _, h | .app _ _, .forallE _ _ _, _, h
  | .app _ _, .letE _ _ _ _, _, h | .app _ _, .lit _, _, h | .app _ _, .proj _ _ _, _, h
  | .lam _ _ _, .bvar _, _, h | .lam _ _ _, .fvar _ _, _, h | .lam _ _ _, .sort _, _, h
  | .lam _ _ _, .const _ _, _, h | .lam _ _ _, .app _ _, _, h | .lam _ _ _, .forallE _ _ _, _, h
  | .lam _ _ _, .letE _ _ _ _, _, h | .lam _ _ _, .lit _, _, h | .lam _ _ _, .proj _ _ _, _, h
  | .forallE _ _ _, .bvar _, _, h | .forallE _ _ _, .fvar _ _, _, h | .forallE _ _ _, .sort _, _, h
  | .forallE _ _ _, .const _ _, _, h | .forallE _ _ _, .app _ _, _, h | .forallE _ _ _, .lam _ _ _, _, h
  | .forallE _ _ _, .letE _ _ _ _, _, h | .forallE _ _ _, .lit _, _, h | .forallE _ _ _, .proj _ _ _, _, h
  | .letE _ _ _ _, .bvar _, _, h | .letE _ _ _ _, .fvar _ _, _, h | .letE _ _ _ _, .sort _, _, h
  | .letE _ _ _ _, .const _ _, _, h | .letE _ _ _ _, .app _ _, _, h | .letE _ _ _ _, .lam _ _ _, _, h
  | .letE _ _ _ _, .forallE _ _ _, _, h | .letE _ _ _ _, .lit _, _, h | .letE _ _ _ _, .proj _ _ _, _, h
  | .lit _, .bvar _, _, h | .lit _, .fvar _ _, _, h | .lit _, .sort _, _, h
  | .lit _, .const _ _, _, h | .lit _, .app _ _, _, h | .lit _, .lam _ _ _, _, h
  | .lit _, .forallE _ _ _, _, h | .lit _, .letE _ _ _ _, _, h | .lit _, .proj _ _ _, _, h
  | .proj _ _ _, .bvar _, _, h | .proj _ _ _, .fvar _ _, _, h | .proj _ _ _, .sort _, _, h
  | .proj _ _ _, .const _ _, _, h | .proj _ _ _, .app _ _, _, h | .proj _ _ _, .lam _ _ _, _, h
  | .proj _ _ _, .forallE _ _ _, _, h | .proj _ _ _, .letE _ _ _ _, _, h | .proj _ _ _, .lit _, _, h =>
    nomatch h

/-- `ConstsAtLevels` on a constructor body implies that stripping `nF` binders yields a return
expression whose head constant `T ∈ names` carries the exact uniform level list `us`. -/
theorem constsAtLevels_stripPis_getAppFn_eq {names : List KKey} {us : List Level} :
    ∀ {n : Nat} {e ret : KExpr} {bs : List (KExpr × BinderMeta)},
      ConstsAtLevels names us e →
      e.stripPis n = some (bs, ret) →
      ∀ {T us'}, T ∈ names → ret.getAppFn = .const T us' → us' = us
  | 0, e, ret, _, hcal, hst, T, us', hT, hfn => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨-, rfl⟩ := hst
    have hgo : ∀ x : KExpr, ConstsAtLevels names us x →
        x.getAppFn = .const T us' → us' = us := by
      intro x
      induction x with
      | const c vs =>
        intro hc hf
        simp only [Expr.getAppFn, Expr.const.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact hc hT
      | app f a ihf _ =>
        intro hc hf
        exact ihf hc.1 hf
      | _ => intro _ hf; simp [Expr.getAppFn] at hf
    exact hgo e hcal hfn
  | n + 1, .forallE d b _, ret, bs, hcal, hst, T, us', hT, hfn => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', ret'⟩, hst', hpair⟩ := hst
    injection hpair with _ hret; subst hret
    exact constsAtLevels_stripPis_getAppFn_eq hcal.2 hst' hT hfn
  | _ + 1, .bvar _, _, _, _, hst, _, _, _, _ | _ + 1, .fvar _ _, _, _, _, hst, _, _, _, _
  | _ + 1, .sort _, _, _, _, hst, _, _, _, _ | _ + 1, .const _ _, _, _, _, hst, _, _, _, _
  | _ + 1, .lit _, _, _, _, hst, _, _, _, _ | _ + 1, .app _ _, _, _, _, hst, _, _, _, _
  | _ + 1, .lam _ _ _, _, _, _, hst, _, _, _, _ | _ + 1, .letE _ _ _ _, _, _, _, hst, _, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, hst, _, _, _, _ => by
    simp [Expr.stripPis] at hst

theorem exprEqPW_nativeDomFlat {T : KKey} :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → NativeDomFlat T e₁ → NativeDomFlat T e₂
  | .forallE d₁ b₁ _, .forallE d₂ b₂ _, h, hnd => by
    refine ⟨?_, exprEqPW_nativeDomFlat h.2.1 hnd.2⟩
    rw [← exprEqPW_exprMemberFree [T] h.1]; exact hnd.1
  | .bvar _, .bvar _, h, hnd | .fvar _ _, .fvar _ _, h, hnd | .sort _, .sort _, h, hnd
  | .const _ _, .const _ _, h, hnd | .app _ _, .app _ _, h, hnd | .lam _ _ _, .lam _ _ _, h, hnd
  | .letE _ _ _ _, .letE _ _ _ _, h, hnd | .lit _, .lit _, h, hnd
  | .proj _ _ _, .proj _ _ _, h, hnd => by
    rcases hnd with hmf | ⟨us, hfn, hargs⟩
    · exact Or.inl (by rw [← exprEqPW_exprMemberFree [T] h]; exact hmf)
    · have hfnE := exprEqPW_getAppFn h
      rw [hfn] at hfnE
      cases hfn2 : Expr.getAppFn _ with
      | const n₂ us₂ =>
        rw [hfn2] at hfnE
        obtain ⟨rfl, -, -⟩ := hfnE
        have haE := exprEqPW_getAppArgs h
        refine Or.inr ⟨us₂, hfn2, fun a ha => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have hi1 : i < (Expr.getAppArgs _).length := haE.length_eq ▸ hi
        have hrel := forall₂_getElem_mr haE i hi1 hi
        rw [← exprEqPW_exprMemberFree [T] hrel]
        exact hargs _ (List.getElem_mem hi1)
      | _ => rw [hfn2] at hfnE; exact hfnE.elim
  | .bvar _, .fvar _ _, h, _ | .bvar _, .sort _, h, _ | .bvar _, .const _ _, h, _
  | .bvar _, .app _ _, h, _ | .bvar _, .lam _ _ _, h, _ | .bvar _, .forallE _ _ _, h, _
  | .bvar _, .letE _ _ _ _, h, _ | .bvar _, .lit _, h, _ | .bvar _, .proj _ _ _, h, _
  | .fvar _ _, .bvar _, h, _ | .fvar _ _, .sort _, h, _ | .fvar _ _, .const _ _, h, _
  | .fvar _ _, .app _ _, h, _ | .fvar _ _, .lam _ _ _, h, _ | .fvar _ _, .forallE _ _ _, h, _
  | .fvar _ _, .letE _ _ _ _, h, _ | .fvar _ _, .lit _, h, _ | .fvar _ _, .proj _ _ _, h, _
  | .sort _, .bvar _, h, _ | .sort _, .fvar _ _, h, _ | .sort _, .const _ _, h, _
  | .sort _, .app _ _, h, _ | .sort _, .lam _ _ _, h, _ | .sort _, .forallE _ _ _, h, _
  | .sort _, .letE _ _ _ _, h, _ | .sort _, .lit _, h, _ | .sort _, .proj _ _ _, h, _
  | .const _ _, .bvar _, h, _ | .const _ _, .fvar _ _, h, _ | .const _ _, .sort _, h, _
  | .const _ _, .app _ _, h, _ | .const _ _, .lam _ _ _, h, _ | .const _ _, .forallE _ _ _, h, _
  | .const _ _, .letE _ _ _ _, h, _ | .const _ _, .lit _, h, _ | .const _ _, .proj _ _ _, h, _
  | .app _ _, .bvar _, h, _ | .app _ _, .fvar _ _, h, _ | .app _ _, .sort _, h, _
  | .app _ _, .const _ _, h, _ | .app _ _, .lam _ _ _, h, _ | .app _ _, .forallE _ _ _, h, _
  | .app _ _, .letE _ _ _ _, h, _ | .app _ _, .lit _, h, _ | .app _ _, .proj _ _ _, h, _
  | .lam _ _ _, .bvar _, h, _ | .lam _ _ _, .fvar _ _, h, _ | .lam _ _ _, .sort _, h, _
  | .lam _ _ _, .const _ _, h, _ | .lam _ _ _, .app _ _, h, _ | .lam _ _ _, .forallE _ _ _, h, _
  | .lam _ _ _, .letE _ _ _ _, h, _ | .lam _ _ _, .lit _, h, _ | .lam _ _ _, .proj _ _ _, h, _
  | .forallE _ _ _, .bvar _, h, _ | .forallE _ _ _, .fvar _ _, h, _ | .forallE _ _ _, .sort _, h, _
  | .forallE _ _ _, .const _ _, h, _ | .forallE _ _ _, .app _ _, h, _ | .forallE _ _ _, .lam _ _ _, h, _
  | .forallE _ _ _, .letE _ _ _ _, h, _ | .forallE _ _ _, .lit _, h, _ | .forallE _ _ _, .proj _ _ _, h, _
  | .letE _ _ _ _, .bvar _, h, _ | .letE _ _ _ _, .fvar _ _, h, _ | .letE _ _ _ _, .sort _, h, _
  | .letE _ _ _ _, .const _ _, h, _ | .letE _ _ _ _, .app _ _, h, _ | .letE _ _ _ _, .lam _ _ _, h, _
  | .letE _ _ _ _, .forallE _ _ _, h, _ | .letE _ _ _ _, .lit _, h, _ | .letE _ _ _ _, .proj _ _ _, h, _
  | .lit _, .bvar _, h, _ | .lit _, .fvar _ _, h, _ | .lit _, .sort _, h, _
  | .lit _, .const _ _, h, _ | .lit _, .app _ _, h, _ | .lit _, .lam _ _ _, h, _
  | .lit _, .forallE _ _ _, h, _ | .lit _, .letE _ _ _ _, h, _ | .lit _, .proj _ _ _, h, _
  | .proj _ _ _, .bvar _, h, _ | .proj _ _ _, .fvar _ _, h, _ | .proj _ _ _, .sort _, h, _
  | .proj _ _ _, .const _ _, h, _ | .proj _ _ _, .app _ _, h, _ | .proj _ _ _, .lam _ _ _, h, _
  | .proj _ _ _, .forallE _ _ _, h, _ | .proj _ _ _, .letE _ _ _ _, h, _ | .proj _ _ _, .lit _, h, _ =>
    nomatch h

theorem exprEqPW_nativeCtorFlat {T : KKey} :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → NativeCtorFlat T e₁ → NativeCtorFlat T e₂
  | .forallE d₁ b₁ _, .forallE d₂ b₂ _, h, hnc =>
    ⟨exprEqPW_nativeDomFlat h.1 hnc.1, exprEqPW_nativeCtorFlat h.2.1 hnc.2⟩
  | .bvar _, .bvar _, h, hnc | .fvar _ _, .fvar _ _, h, hnc | .sort _, .sort _, h, hnc
  | .const _ _, .const _ _, h, hnc | .app _ _, .app _ _, h, hnc | .lam _ _ _, .lam _ _ _, h, hnc
  | .letE _ _ _ _, .letE _ _ _ _, h, hnc | .lit _, .lit _, h, hnc
  | .proj _ _ _, .proj _ _ _, h, hnc => by
    obtain ⟨us, hfn, hargs⟩ := hnc
    have hfnE := exprEqPW_getAppFn h
    rw [hfn] at hfnE
    cases hfn2 : Expr.getAppFn _ with
    | const n₂ us₂ =>
      rw [hfn2] at hfnE
      obtain ⟨rfl, -, -⟩ := hfnE
      have haE := exprEqPW_getAppArgs h
      refine ⟨us₂, hfn2, fun a ha => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hi1 : i < (Expr.getAppArgs _).length := haE.length_eq ▸ hi
      have hrel := forall₂_getElem_mr haE i hi1 hi
      rw [← exprEqPW_exprMemberFree [T] hrel]
      exact hargs _ (List.getElem_mem hi1)
    | _ => rw [hfn2] at hfnE; exact hfnE.elim
  | .bvar _, .fvar _ _, h, _ | .bvar _, .sort _, h, _ | .bvar _, .const _ _, h, _
  | .bvar _, .app _ _, h, _ | .bvar _, .lam _ _ _, h, _ | .bvar _, .forallE _ _ _, h, _
  | .bvar _, .letE _ _ _ _, h, _ | .bvar _, .lit _, h, _ | .bvar _, .proj _ _ _, h, _
  | .fvar _ _, .bvar _, h, _ | .fvar _ _, .sort _, h, _ | .fvar _ _, .const _ _, h, _
  | .fvar _ _, .app _ _, h, _ | .fvar _ _, .lam _ _ _, h, _ | .fvar _ _, .forallE _ _ _, h, _
  | .fvar _ _, .letE _ _ _ _, h, _ | .fvar _ _, .lit _, h, _ | .fvar _ _, .proj _ _ _, h, _
  | .sort _, .bvar _, h, _ | .sort _, .fvar _ _, h, _ | .sort _, .const _ _, h, _
  | .sort _, .app _ _, h, _ | .sort _, .lam _ _ _, h, _ | .sort _, .forallE _ _ _, h, _
  | .sort _, .letE _ _ _ _, h, _ | .sort _, .lit _, h, _ | .sort _, .proj _ _ _, h, _
  | .const _ _, .bvar _, h, _ | .const _ _, .fvar _ _, h, _ | .const _ _, .sort _, h, _
  | .const _ _, .app _ _, h, _ | .const _ _, .lam _ _ _, h, _ | .const _ _, .forallE _ _ _, h, _
  | .const _ _, .letE _ _ _ _, h, _ | .const _ _, .lit _, h, _ | .const _ _, .proj _ _ _, h, _
  | .app _ _, .bvar _, h, _ | .app _ _, .fvar _ _, h, _ | .app _ _, .sort _, h, _
  | .app _ _, .const _ _, h, _ | .app _ _, .lam _ _ _, h, _ | .app _ _, .forallE _ _ _, h, _
  | .app _ _, .letE _ _ _ _, h, _ | .app _ _, .lit _, h, _ | .app _ _, .proj _ _ _, h, _
  | .lam _ _ _, .bvar _, h, _ | .lam _ _ _, .fvar _ _, h, _ | .lam _ _ _, .sort _, h, _
  | .lam _ _ _, .const _ _, h, _ | .lam _ _ _, .app _ _, h, _ | .lam _ _ _, .forallE _ _ _, h, _
  | .lam _ _ _, .letE _ _ _ _, h, _ | .lam _ _ _, .lit _, h, _ | .lam _ _ _, .proj _ _ _, h, _
  | .forallE _ _ _, .bvar _, h, _ | .forallE _ _ _, .fvar _ _, h, _ | .forallE _ _ _, .sort _, h, _
  | .forallE _ _ _, .const _ _, h, _ | .forallE _ _ _, .app _ _, h, _ | .forallE _ _ _, .lam _ _ _, h, _
  | .forallE _ _ _, .letE _ _ _ _, h, _ | .forallE _ _ _, .lit _, h, _ | .forallE _ _ _, .proj _ _ _, h, _
  | .letE _ _ _ _, .bvar _, h, _ | .letE _ _ _ _, .fvar _ _, h, _ | .letE _ _ _ _, .sort _, h, _
  | .letE _ _ _ _, .const _ _, h, _ | .letE _ _ _ _, .app _ _, h, _ | .letE _ _ _ _, .lam _ _ _, h, _
  | .letE _ _ _ _, .forallE _ _ _, h, _ | .letE _ _ _ _, .lit _, h, _ | .letE _ _ _ _, .proj _ _ _, h, _
  | .lit _, .bvar _, h, _ | .lit _, .fvar _ _, h, _ | .lit _, .sort _, h, _
  | .lit _, .const _ _, h, _ | .lit _, .app _ _, h, _ | .lit _, .lam _ _ _, h, _
  | .lit _, .forallE _ _ _, h, _ | .lit _, .letE _ _ _ _, h, _ | .lit _, .proj _ _ _, h, _
  | .proj _ _ _, .bvar _, h, _ | .proj _ _ _, .fvar _ _, h, _ | .proj _ _ _, .sort _, h, _
  | .proj _ _ _, .const _ _, h, _ | .proj _ _ _, .app _ _, h, _ | .proj _ _ _, .lam _ _ _, h, _
  | .proj _ _ _, .forallE _ _ _, h, _ | .proj _ _ _, .letE _ _ _ _, h, _ | .proj _ _ _, .lit _, h, _ =>
    nomatch h

private theorem exprMemberFree_exprInstLevels (names : List KKey) (us : List Level) :
    ∀ e : KExpr, exprMemberFree names (exprInstLevels us e) = exprMemberFree names e := by
  intro e
  cases us with
  | nil => simp [exprInstLevels]
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
    | app f a ihf iha => simp [exprInstLevelsWalk, exprMemberFree, ihf, iha]
    | lam t b _ iht ihb => simp [exprInstLevelsWalk, exprMemberFree, iht, ihb]
    | forallE t b _ iht ihb => simp [exprInstLevelsWalk, exprMemberFree, iht, ihb]
    | letE t v b _ iht ihv ihb => simp [exprInstLevelsWalk, exprMemberFree, iht, ihv, ihb]
    | proj s i e ihe => simp [exprInstLevelsWalk, exprMemberFree, ihe]

private theorem getAppFn_exprInstLevels (us : List Level) :
    ∀ e : KExpr, (exprInstLevels us e).getAppFn = exprInstLevels us e.getAppFn := by
  intro e
  cases us with
  | nil => simp [exprInstLevels]
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | app f a ihf _ => simpa [exprInstLevelsWalk, Expr.getAppFn] using ihf
    | _ => rfl

private theorem getAppArgs_exprInstLevels (us : List Level) :
    ∀ e : KExpr, (exprInstLevels us e).getAppArgs = e.getAppArgs.map (exprInstLevels us) := by
  intro e
  cases us with
  | nil =>
    have hid : exprInstLevels [] = id := funext fun x => by simp [exprInstLevels]
    rw [hid]; simp
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | app f a ihf _ =>
      simp [exprInstLevelsWalk, exprInstLevels, Expr.getAppArgs, ihf]
    | _ => rfl

private theorem exprInstLevels_nativeDomFlat_nonForall {T : KKey} (us : List Level) (e : KExpr)
    (hnf : ∀ d b m, e ≠ .forallE d b m)
    (hnd : exprMemberFree [T] e = true ∨
      ∃ vs, e.getAppFn = .const T vs ∧ ∀ a ∈ e.getAppArgs, exprMemberFree [T] a = true) :
    NativeDomFlat T (exprInstLevels us e) := by
  have hnf' : ∀ d b m, exprInstLevels us e ≠ .forallE d b m := by
    cases us with
    | nil => simpa [exprInstLevels] using hnf
    | cons u us' =>
      cases e with
      | forallE d b m => exact (hnf d b m rfl).elim
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        intro d b m he; simp [exprInstLevels, exprInstLevelsWalk] at he
  have hres : exprMemberFree [T] (exprInstLevels us e) = true ∨
      ∃ vs', (exprInstLevels us e).getAppFn = .const T vs' ∧
        ∀ a ∈ (exprInstLevels us e).getAppArgs, exprMemberFree [T] a = true := by
    rcases hnd with hmf | ⟨vs, hfn, hargs⟩
    · exact Or.inl (by rw [exprMemberFree_exprInstLevels]; exact hmf)
    · refine Or.inr ⟨if us.isEmpty then vs else IxVM.Refinement.KernelLevels.substLevelList vs us, ?_, ?_⟩
      · rw [getAppFn_exprInstLevels, hfn]
        cases us <;> rfl
      · intro a ha
        rw [getAppArgs_exprInstLevels] at ha
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
        rw [exprMemberFree_exprInstLevels]
        exact hargs a₀ ha₀
  cases he : exprInstLevels us e with
  | forallE d b m => exact (hnf' d b m he).elim
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simpa [NativeDomFlat, he] using hres

theorem exprInstLevels_nativeDomFlat {T : KKey} (us : List Level) :
    ∀ {e : KExpr}, NativeDomFlat T e → NativeDomFlat T (exprInstLevels us e) := by
  intro e
  cases us with
  | nil => intro h; simpa [exprInstLevels] using h
  | cons u us' =>
    induction e with
    | forallE d b m _ ihb =>
      intro hnd
      change exprMemberFree [T] (exprInstLevels (u :: us') d) = true ∧
        NativeDomFlat T (exprInstLevels (u :: us') b)
      exact ⟨by rw [exprMemberFree_exprInstLevels]; exact hnd.1, ihb hnd.2⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro hnd
      exact exprInstLevels_nativeDomFlat_nonForall (u :: us') _ (fun _ _ _ h => nomatch h) hnd

private theorem exprInstLevels_nativeCtorFlat_nonForall {T : KKey} (us : List Level) (e : KExpr)
    (hnf : ∀ d b m, e ≠ .forallE d b m)
    (hnc : ∃ vs, e.getAppFn = .const T vs ∧ ∀ a ∈ e.getAppArgs, exprMemberFree [T] a = true) :
    NativeCtorFlat T (exprInstLevels us e) := by
  obtain ⟨vs, hfn, hargs⟩ := hnc
  have hfn' : (exprInstLevels us e).getAppFn =
      .const T (if us.isEmpty then vs else IxVM.Refinement.KernelLevels.substLevelList vs us) := by
    rw [getAppFn_exprInstLevels, hfn]; cases us <;> rfl
  have hargs' : ∀ a ∈ (exprInstLevels us e).getAppArgs, exprMemberFree [T] a = true := by
    intro a ha
    rw [getAppArgs_exprInstLevels] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    rw [exprMemberFree_exprInstLevels]
    exact hargs a₀ ha₀
  cases he : exprInstLevels us e with
  | forallE _ _ _ => rw [he] at hfn'; simp [Expr.getAppFn] at hfn'
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact ⟨_, he ▸ hfn', he ▸ hargs'⟩

theorem exprInstLevels_nativeCtorFlat {T : KKey} (us : List Level) :
    ∀ {e : KExpr}, NativeCtorFlat T e → NativeCtorFlat T (exprInstLevels us e) := by
  intro e
  cases us with
  | nil => intro h; simpa [exprInstLevels] using h
  | cons u us' =>
    induction e with
    | forallE d b m _ ihb =>
      intro hnc
      change NativeDomFlat T (exprInstLevels (u :: us') d) ∧
        NativeCtorFlat T (exprInstLevels (u :: us') b)
      exact ⟨exprInstLevels_nativeDomFlat (u :: us') hnc.1, ihb hnc.2⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro hnc
      exact exprInstLevels_nativeCtorFlat_nonForall (u :: us') _ (fun _ _ _ h => nomatch h) hnc

private theorem keyIn_exprInstLevels {k : KKey} {us : List Level} :
    ∀ {e : KExpr}, KeyIn k (exprInstLevels us e) → KeyIn k e := by
  intro e
  cases us with
  | nil => intro h; simpa [exprInstLevels] using h
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | bvar _ | sort _ | lit _ => intro h; cases h
    | fvar _ _ ih => intro h; cases h with | fvarTy h' => exact .fvarTy (ih h')
    | const _ _ => intro h; cases h; exact .const _
    | app f a ihf iha =>
      intro h; cases h with
      | appFn h' => exact .appFn (ihf h')
      | appArg h' => exact .appArg (iha h')
    | lam t b _ iht ihb =>
      intro h; cases h with
      | lamTy h' => exact .lamTy (iht h')
      | lamBody h' => exact .lamBody (ihb h')
    | forallE t b _ iht ihb =>
      intro h; cases h with
      | allTy h' => exact .allTy (iht h')
      | allBody h' => exact .allBody (ihb h')
    | letE t v b _ iht ihv ihb =>
      intro h; cases h with
      | letTy h' => exact .letTy (iht h')
      | letVal h' => exact .letVal (ihv h')
      | letBody h' => exact .letBody (ihb h')
    | proj s i e ihe =>
      intro h; cases h with
      | proj => exact .proj _ _
      | projBody h' => exact .projBody (ihe h')

private theorem peelForalls_exprInstLevels (us : List Level) :
    ∀ (n : Nat) (e : KExpr),
      peelForalls n (exprInstLevels us e) = (peelForalls n e).map (exprInstLevels us) := by
  intro n
  cases us with
  | nil =>
    intro e
    have hid : exprInstLevels [] = id := funext fun x => by simp [exprInstLevels]
    rw [hid]; simp
  | cons u us' =>
    induction n with
    | zero => intro e; simp [peelForalls]
    | succ n ih =>
      intro e
      cases e with
      | forallE t b m =>
        simpa [peelForalls, exprInstLevels, exprInstLevelsWalk] using ih b
      | _ => simp [peelForalls, exprInstLevels, exprInstLevelsWalk]

private theorem keyIn_of_peelForalls {k : KKey} :
    ∀ {n : Nat} {e r : KExpr}, peelForalls n e = some r → KeyIn k r → KeyIn k e
  | 0, e, r, hp, hk => by
    simp only [peelForalls, Option.some.injEq] at hp; exact hp ▸ hk
  | n + 1, .forallE _ b _, r, hp, hk => .allBody (keyIn_of_peelForalls hp hk)
  | _ + 1, .bvar _, _, hp, _ | _ + 1, .fvar _ _, _, hp, _ | _ + 1, .sort _, _, hp, _
  | _ + 1, .const _ _, _, hp, _ | _ + 1, .lit _, _, hp, _ | _ + 1, .app _ _, _, hp, _
  | _ + 1, .lam _ _ _, _, hp, _ | _ + 1, .letE _ _ _ _, _, hp, _
  | _ + 1, .proj _ _ _, _, hp, _ => by simp [peelForalls] at hp

private theorem keyIn_getAppArgs {k : KKey} :
    ∀ {e a : KExpr}, a ∈ e.getAppArgs → KeyIn k a → KeyIn k e := by
  intro e
  induction e with
  | app f x ihf _ =>
    intro a ha hk
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact .appFn (ihf hf hk)
    · exact .appArg hk
  | _ => intro a ha _; simp [Expr.getAppArgs] at ha

private theorem mentions_ne_true_of_memberFree_keys {V : FlatView} {B : _root_.Address} {T : KKey} :
    ∀ {e : KExpr},
      (∀ k a i, KeyIn k e → V.addr k = some a → V.ci a = some (some i) → i.blk = B → k = T) →
      exprMemberFree [T] e = true → mentions V B e ≠ some true := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro _ _; simp [mentions]
  | const k us =>
    intro hB hmf htr
    simp only [exprMemberFree, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hmf
    simp only [mentions, peer] at htr
    cases ha : V.addr k with
    | none => rw [ha] at htr; cases htr
    | some a =>
      rw [ha] at htr; dsimp only at htr
      cases hci : V.ci a with
      | none => rw [hci] at htr; cases htr
      | some opt =>
        rw [hci] at htr
        cases opt with
        | none => cases htr
        | some i =>
          simp only [Option.some.injEq, beq_iff_eq] at htr
          exact hmf (hB k a i (.const us) ha hci htr)
  | app f a ihf iha =>
    intro hB hmf htr
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [mentions, orB] at htr
    cases hf : mentions V B f with
    | none => rw [hf] at htr; cases htr
    | some bf =>
      rw [hf] at htr
      cases bf with
      | true => exact ihf (fun k x i hk => hB k x i (.appFn hk)) hmf.1 hf
      | false => exact iha (fun k x i hk => hB k x i (.appArg hk)) hmf.2 htr
  | lam t b _ iht ihb =>
    intro hB hmf htr
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [mentions, orB] at htr
    cases ht : mentions V B t with
    | none => rw [ht] at htr; cases htr
    | some bt =>
      rw [ht] at htr
      cases bt with
      | true => exact iht (fun k x i hk => hB k x i (.lamTy hk)) hmf.1 ht
      | false => exact ihb (fun k x i hk => hB k x i (.lamBody hk)) hmf.2 htr
  | forallE t b _ iht ihb =>
    intro hB hmf htr
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [mentions, orB] at htr
    cases ht : mentions V B t with
    | none => rw [ht] at htr; cases htr
    | some bt =>
      rw [ht] at htr
      cases bt with
      | true => exact iht (fun k x i hk => hB k x i (.allTy hk)) hmf.1 ht
      | false => exact ihb (fun k x i hk => hB k x i (.allBody hk)) hmf.2 htr
  | letE t v b _ iht ihv ihb =>
    intro hB hmf htr
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [mentions, orB] at htr
    cases ht : mentions V B t with
    | none => rw [ht] at htr; cases htr
    | some bt =>
      rw [ht] at htr
      cases bt with
      | true => exact iht (fun k x i hk => hB k x i (.letTy hk)) hmf.1.1 ht
      | false =>
        cases hv : mentions V B v with
        | none => rw [hv] at htr; cases htr
        | some bv =>
          rw [hv] at htr
          cases bv with
          | true => exact ihv (fun k x i hk => hB k x i (.letVal hk)) hmf.1.2 hv
          | false => exact ihb (fun k x i hk => hB k x i (.letBody hk)) hmf.2 htr
  | proj _ _ e ihe =>
    intro hB hmf htr
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    exact ihe (fun k x i hk => hB k x i (.projBody hk)) hmf.2 htr

private theorem occScanF_id_of_memberFree_keys {V : FlatView} {B : _root_.Address} {T : KKey}
    {n d : Nat} {e : KExpr} {acc acc' : List FlatEntry}
    (hB : ∀ k a i, KeyIn k e → V.addr k = some a → V.ci a = some (some i) → i.blk = B → k = T)
    (hmf : exprMemberFree [T] e = true)
    (h : occScanF V B n e d acc = some acc') : acc' = acc := by
  cases n with
  | zero => cases h
  | succ n' =>
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => rw [hm] at h; cases h
    | some b =>
      rw [hm] at h
      cases b with
      | false => exact (Option.some.inj h).symm
      | true => exact (mentions_ne_true_of_memberFree_keys hB hmf hm).elim

private theorem scanList_occScanF_id_of_memberFree_keys {V : FlatView} {B : _root_.Address} {T : KKey}
    {n d : Nat} :
    ∀ {args : List KExpr} {acc acc' : List FlatEntry},
      (∀ a ∈ args, ∀ k x i, KeyIn k a → V.addr k = some x → V.ci x = some (some i) → i.blk = B → k = T) →
      (∀ a ∈ args, exprMemberFree [T] a = true) →
      scanList (fun x a => occScanF V B n x d a) args acc = some acc' → acc' = acc
  | [], acc, acc', _, _, h => (Option.some.inj h).symm
  | a :: rest, acc, acc', hB, hargs, h => by
    simp only [scanList] at h
    cases h1 : occScanF V B n a d acc with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      have hm := occScanF_id_of_memberFree_keys (hB a (List.mem_cons_self ..))
        (hargs a (List.mem_cons_self ..)) h1
      subst hm
      exact scanList_occScanF_id_of_memberFree_keys
        (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h

private theorem occScanF_id_of_nativeDomFlat_keys {V : FlatView} {B : _root_.Address} {T : KKey}
    (hT_blk : ∀ a i, V.addr T = some a → V.ci a = some (some i) → i.blk = B) :
    ∀ {n d : Nat} {e : KExpr} {acc acc' : List FlatEntry},
      (∀ k a i, KeyIn k e → V.addr k = some a → V.ci a = some (some i) → i.blk = B → k = T) →
      NativeDomFlat T e →
      occScanF V B n e d acc = some acc' → acc' = acc := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro d e acc acc' hB hnd h
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => rw [hm] at h; cases h
    | some b =>
      rw [hm] at h
      cases b with
      | false => exact (Option.some.inj h).symm
      | true =>
        dsimp only at h
        cases e with
        | forallE dom body _ =>
          dsimp only at h
          cases h1 : occScanF V B n dom d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            have h1eq := occScanF_id_of_memberFree_keys
              (fun k x i hk => hB k x i (.allTy hk)) hnd.1 h1
            subst h1eq
            exact ih (fun k x i hk => hB k x i (.allBody hk)) hnd.2 h
        | app f a =>
          rcases hnd with hmf | ⟨us, hfn, hargs⟩
          · exact (mentions_ne_true_of_memberFree_keys hB hmf hm).elim
          · simp only [appCase, hfn, constOf] at h
            cases ha : V.addr T with
            | none => rw [ha] at h; cases h
            | some ca =>
              rw [ha] at h; dsimp only at h
              cases hci : V.ci ca with
              | none => rw [hci] at h; cases h
              | some opt =>
                rw [hci] at h
                cases opt with
                | none =>
                  exact scanList_occScanF_id_of_memberFree_keys
                    (fun x hx k y i hk => hB k y i (keyIn_getAppArgs hx hk)) hargs h
                | some i =>
                  have hblk : i.blk = B := hT_blk ca i ha hci
                  simp only [nestedAt, hblk, beq_self_eq_true, Bool.true_or] at h
                  exact scanList_occScanF_id_of_memberFree_keys
                    (fun x hx k y i hk => hB k y i (keyIn_getAppArgs hx hk)) hargs h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => exact (Option.some.inj h).symm
        | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
          rcases hnd with hmf | ⟨_, hfn, _⟩
          · exact (mentions_ne_true_of_memberFree_keys hB hmf hm).elim
          · simp [Expr.getAppFn] at hfn

private theorem occScanF_id_of_nativeCtorFlat_keys {V : FlatView} {B : _root_.Address} {T : KKey}
    (hT_blk : ∀ a i, V.addr T = some a → V.ci a = some (some i) → i.blk = B) :
    ∀ {n d : Nat} {e : KExpr} {acc acc' : List FlatEntry},
      (∀ k a i, KeyIn k e → V.addr k = some a → V.ci a = some (some i) → i.blk = B → k = T) →
      NativeCtorFlat T e →
      occScanF V B n e d acc = some acc' → acc' = acc := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro d e acc acc' hB hnc h
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => rw [hm] at h; cases h
    | some b =>
      rw [hm] at h
      cases b with
      | false => exact (Option.some.inj h).symm
      | true =>
        dsimp only at h
        cases e with
        | forallE dom body _ =>
          dsimp only at h
          cases h1 : occScanF V B n dom d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            have h1eq := occScanF_id_of_nativeDomFlat_keys hT_blk
              (fun k x i hk => hB k x i (.allTy hk)) hnc.1 h1
            subst h1eq
            exact ih (fun k x i hk => hB k x i (.allBody hk)) hnc.2 h
        | app f a =>
          obtain ⟨us, hfn, hargs⟩ := hnc
          simp only [appCase, hfn, constOf] at h
          cases ha : V.addr T with
          | none => rw [ha] at h; cases h
          | some ca =>
            rw [ha] at h; dsimp only at h
            cases hci : V.ci ca with
            | none => rw [hci] at h; cases h
            | some opt =>
              rw [hci] at h
              cases opt with
              | none =>
                exact scanList_occScanF_id_of_memberFree_keys
                  (fun x hx k y i hk => hB k y i (keyIn_getAppArgs hx hk)) hargs h
              | some i =>
                have hblk : i.blk = B := hT_blk ca i ha hci
                simp only [nestedAt, hblk, beq_self_eq_true, Bool.true_or] at h
                exact scanList_occScanF_id_of_memberFree_keys
                  (fun x hx k y i hk => hB k y i (keyIn_getAppArgs hx hk)) hargs h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => exact (Option.some.inj h).symm
        | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
          obtain ⟨_, hfn, _⟩ := hnc
          simp [Expr.getAppFn] at hfn

/-- A 1-member inductive block whose every constructor body satisfies `NativeCtorFlat` (and only
mentions `B` through its sole key `T`) has `flat.length = 1` under `derivedFlatAt`. -/
theorem derivedFlatAt_length_eq_one_of_nativeCtorFlat {t : Ix.Kernel.RoleTable}
    {E₀ : Ixon.Env} {B : _root_.Address} {cb : Ixon.Constant} {ind₀ : Ixon.Inductive}
    {off n : Nat} {flat : List FlatEntry}
    (hwf : t.wf = true)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts #[.indc ind₀])
    (hmem0 : recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)))
    (hctors : ∀ j < ind₀.ctors.size, ∀ cty body,
      (FlatView.ofStore t E₀).ctorType B 0 j = some cty →
      peelForalls ind₀.params.toNat cty = some body →
      NativeCtorFlat (Core.keyOf t (Core.iprjAddr B 0)) body ∧
      ∀ k a i, KeyIn k body → (FlatView.ofStore t E₀).addr k = some a →
        (FlatView.ofStore t E₀).ci a = some (some i) → i.blk = B →
        k = Core.keyOf t (Core.iprjAddr B 0))
    (hder : derivedFlatAt (FlatView.ofStore t E₀) B off n = some flat) :
    flat.length = 1 := by
  let V := FlatView.ofStore t E₀
  let T := Core.keyOf t (Core.iprjAddr B 0)
  have hT_blk : ∀ a i, V.addr T = some a → V.ci a = some (some i) → i.blk = B := by
    intro a i ha hci
    have ha_eq : a = Core.iprjAddr B 0 :=
      Option.some.inj (ha.symm.trans (keyAddr_keyOf hwf (Core.iprjAddr B 0)))
    subst ha_eq
    obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', -, hinf⟩ := indInfoAt_inv hci
    have hca_eq := Option.some.inj (hca.symm.trans hmem0); subst hca_eq
    simp only [memberProjection] at hpr; injection hpr with hpr_eq; subst hpr_eq
    rw [hinf]
  have hmb : V.members B = some [Core.iprjAddr B 0] := by
    change membersAt E₀ B = some [Core.iprjAddr B 0]
    simp only [membersAt, hcb, hms, indcAddrs]
    exact congrArg (fun x => some [x]) (LoadedReads.memberAddr_indc B 0 ind₀)
  unfold derivedFlatAt at hder
  change (match V.members B with
    | none => none
    | some ms => match originals V off ms with
      | none => none
      | some os => nestedWalk V B n 0 os) = some flat at hder
  rw [hmb] at hder; dsimp only at hder
  cases hos : originals V off [Core.iprjAddr B 0] with
  | none => rw [hos] at hder; cases hder
  | some os =>
    rw [hos] at hder; dsimp only at hder
    simp only [originals] at hos
    cases hci0 : V.ci (Core.iprjAddr B 0) with
    | none => rw [hci0] at hos; cases hos
    | some opt0 =>
      rw [hci0] at hos
      cases opt0 with
      | none => cases hos
      | some info0 =>
        simp only [Option.some.injEq] at hos
        subst hos
        have hinfo0_eq : info0 = ⟨ind₀.lvls.toNat, ind₀.params.toNat,
            ind₀.ctors.size, B, 0⟩ := by
          obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', hget, hinf⟩ := indInfoAt_inv hci0
          have hca_eq := Option.some.inj (hca.symm.trans hmem0); subst hca_eq
          simp only [memberProjection] at hpr; injection hpr with hpr_eq; subst hpr_eq
          have hcb_eq := Option.some.inj (hcb'.symm.trans hcb); subst hcb_eq
          rw [hms] at hms'; injection hms' with hms_eq; subst hms_eq
          have h0 : (0 : Nat).toUInt64.toNat = 0 := by decide
          rw [h0] at hget
          have hind_eq := Ixon.MutConst.indc.inj (Option.some.inj hget); subst hind_eq
          rw [hinf, h0]
        cases n with
        | zero => simp [nestedWalk] at hder
        | succ n1 =>
          simp only [nestedWalk, List.getElem?_cons_zero, hci0] at hder
          cases hcs : ctorsScan V B info0 false [] ((List.range info0.nl).map fun j => .param (off + j))
              [⟨Core.iprjAddr B 0, false, [], (List.range info0.nl).map fun j => .param (off + j)⟩] with
          | none => rw [hcs] at hder; cases hder
          | some acc1 =>
            rw [hcs] at hder
            have hloop_id : ∀ (cs : List Nat) (acc acc' : List FlatEntry),
                (∀ c ∈ cs, c < ind₀.ctors.size) →
                ctorsLoop V B info0 false [] ((List.range info0.nl).map fun j => .param (off + j))
                  cs acc = some acc' → acc' = acc := by
              intro cs
              induction cs with
              | nil => intro acc acc' _ h; exact (Option.some.inj h).symm
              | cons c rest ih =>
                intro acc acc' hlt h
                simp only [ctorsLoop] at h
                cases h1 : ctorScan V B info0 false [] _ acc c with
                | none => rw [h1] at h; cases h
                | some a1 =>
                  rw [h1] at h
                  have ha1 : a1 = acc := by
                    unfold ctorScan at h1
                    rw [hinfo0_eq] at h1
                    cases hct : V.ctorType B 0 c with
                    | none => rw [hct] at h1; cases h1
                    | some cty =>
                      rw [hct] at h1
                      simp only [ctorBody, peelForalls_exprInstLevels] at h1
                      cases hp : peelForalls ind₀.params.toNat cty with
                      | none => rw [hp] at h1; cases h1
                      | some body =>
                        rw [hp, Option.map_some] at h1
                        obtain ⟨hnc, hBkeys⟩ := hctors c (hlt c (List.mem_cons_self ..)) cty body hct hp
                        exact occScanF_id_of_nativeCtorFlat_keys hT_blk
                          (fun k a i hk => hBkeys k a i (keyIn_exprInstLevels hk))
                          (exprInstLevels_nativeCtorFlat _ hnc) h1
                  subst a1
                  exact ih acc acc' (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) h
            have hacc1 : acc1 = [⟨Core.iprjAddr B 0, false, [],
                (List.range info0.nl).map fun j => .param (off + j)⟩] :=
              hloop_id (List.range info0.nctors) _ acc1
                (fun c hc => by rw [hinfo0_eq] at hc; exact List.mem_range.mp hc) hcs
            rw [hacc1] at hder
            cases n1 with
            | zero => simp [nestedWalk] at hder
            | succ n2 =>
              simp only [nestedWalk, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at hder
              subst hder
              rfl

/-- A 1-member inductive block with `cb.refs.isEmpty = true` (every basis block in
`StoreInhabit.basisStore`) has `flat.length = 1` under `derivedFlatAt`, because its constructors
never mention any outside inductive block. -/
theorem derivedFlatAt_length_eq_one_of_no_refs_single {t : Ix.Kernel.RoleTable}
    {E₀ : Ixon.Env} {B : _root_.Address} {cb : Ixon.Constant} {ind₀ : Ixon.Inductive}
    {off n : Nat} {flat : List FlatEntry}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts #[.indc ind₀])
    (hrefs : cb.refs.isEmpty = true)
    (hmem0 : recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)))
    (hder : derivedFlatAt (FlatView.ofStore t E₀) B off n = some flat) :
    flat.length = 1 := by
  let V := FlatView.ofStore t E₀
  let T := Core.keyOf t (Core.iprjAddr B 0)
  have hT_blk : ∀ a i, V.addr T = some a → V.ci a = some (some i) → i.blk = B := by
    intro a i ha hci
    have ha_eq : a = Core.iprjAddr B 0 :=
      Option.some.inj (ha.symm.trans (keyAddr_keyOf hwf (Core.iprjAddr B 0)))
    subst ha_eq
    obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', -, hinf⟩ := indInfoAt_inv hci
    have hca_eq := Option.some.inj (hca.symm.trans hmem0); subst hca_eq
    simp only [memberProjection] at hpr; injection hpr with hpr_eq; subst hpr_eq
    rw [hinf]
  have hocc_only : ∀ (f d : Nat) (e : KExpr) (acc acc' : List FlatEntry),
      (∀ k, KeyIn k e → k = T) →
      occScanF V B f e d acc = some acc' → acc' = acc := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _ h; cases h
    | succ f ih =>
      have hsc : ∀ (d : Nat) (args : List KExpr) (acc acc' : List FlatEntry),
          (∀ a ∈ args, ∀ k, KeyIn k a → k = T) →
          scanList (fun x a => occScanF V B f x d a) args acc = some acc' → acc' = acc := by
        intro d args
        induction args with
        | nil => intro acc acc' _ h; exact (Option.some.inj h).symm
        | cons x rest ihx =>
          intro acc acc' hk h
          simp only [scanList] at h
          cases h1 : occScanF V B f x d acc with
          | none => rw [h1] at h; cases h
          | some mid =>
            rw [h1] at h
            have hm := ih d x acc mid (hk x (List.mem_cons_self ..)) h1
            subst mid
            exact ihx acc acc' (fun y hy => hk y (List.mem_cons_of_mem _ hy)) h
      intro d e acc acc' hkeys h
      simp only [occScanF] at h
      cases hm : mentions V B e with
      | none => rw [hm] at h; cases h
      | some b =>
        rw [hm] at h
        cases b with
        | false => exact (Option.some.inj h).symm
        | true =>
          dsimp only at h
          cases e with
          | app ff arg =>
            simp only [appCase] at h
            cases hco : constOf (Expr.getAppFn (ff.app arg)) with
            | none =>
              rw [hco] at h; dsimp only at h
              have hfn_keys : ∀ k, KeyIn k (Expr.getAppFn (ff.app arg)) → k = T := by
                have hgo : ∀ x : KExpr, (∀ k, KeyIn k x → k = T) →
                    ∀ k, KeyIn k x.getAppFn → k = T := by
                  intro x; induction x with
                  | app f' _ ihf' _ => intro hk; exact ihf' (fun k h => hk k (.appFn h))
                  | _ => intro hk; exact hk
                exact hgo (ff.app arg) hkeys
              cases h1 : occScanF V B f (Expr.getAppFn (ff.app arg)) d acc with
              | none => rw [h1] at h; cases h
              | some a1 =>
                rw [h1] at h; dsimp only at h
                have ha1 := ih d _ acc a1 hfn_keys h1
                subst a1
                exact hsc d _ acc acc' (fun x hx k hk => hkeys k (keyIn_getAppArgs hx hk)) h
            | some p =>
              rw [hco] at h; dsimp only at h
              have hp1 : p.1 = T := by
                have hgo : ∀ x : KExpr, (∀ k, KeyIn k x → k = T) →
                    constOf x.getAppFn = some p → p.1 = T := by
                  intro x; induction x with
                  | const c us =>
                    intro hk hc; simp only [Expr.getAppFn, constOf, Option.some.injEq] at hc
                    rw [← hc]; exact hk c (.const us)
                  | app f' _ ihf' _ => intro hk hc; exact ihf' (fun k h => hk k (.appFn h)) hc
                  | _ => intro _ hc; simp [Expr.getAppFn, constOf] at hc
                exact hgo (ff.app arg) hkeys hco
              rw [hp1] at h
              cases ha : V.addr T with
              | none => rw [ha] at h; cases h
              | some ca =>
                rw [ha] at h; dsimp only at h
                cases hci : V.ci ca with
                | none => rw [hci] at h; cases h
                | some opt =>
                  rw [hci] at h
                  cases opt with
                  | none =>
                    exact hsc d _ acc acc' (fun x hx k hk => hkeys k (keyIn_getAppArgs hx hk)) h
                  | some i =>
                    have hblk : i.blk = B := hT_blk ca i ha hci
                    simp only [nestedAt, hblk, beq_self_eq_true, Bool.true_or] at h
                    exact hsc d _ acc acc' (fun x hx k hk => hkeys k (keyIn_getAppArgs hx hk)) h
          | lam t' b' _ =>
            dsimp only at h
            cases h1 : occScanF V B f t' d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h; dsimp only at h
              have ha1 := ih d t' acc a1 (fun k hk => hkeys k (.lamTy hk)) h1
              subst a1
              exact ih (d + 1) b' acc acc' (fun k hk => hkeys k (.lamBody hk)) h
          | forallE t' b' _ =>
            dsimp only at h
            cases h1 : occScanF V B f t' d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h; dsimp only at h
              have ha1 := ih d t' acc a1 (fun k hk => hkeys k (.allTy hk)) h1
              subst a1
              exact ih (d + 1) b' acc acc' (fun k hk => hkeys k (.allBody hk)) h
          | letE t' v' b' _ =>
            dsimp only at h
            cases h1 : occScanF V B f t' d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h; dsimp only at h
              have ha1 := ih d t' acc a1 (fun k hk => hkeys k (.letTy hk)) h1
              subst a1
              cases h2 : occScanF V B f v' d acc with
              | none => rw [h2] at h; cases h
              | some a2 =>
                rw [h2] at h; dsimp only at h
                have ha2 := ih d v' acc a2 (fun k hk => hkeys k (.letVal hk)) h2
                subst a2
                exact ih (d + 1) b' acc acc' (fun k hk => hkeys k (.letBody hk)) h
          | proj _ _ x =>
            exact ih d x acc acc' (fun k hk => hkeys k (.projBody hk)) h
          | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => exact (Option.some.inj h).symm
  have hmb : V.members B = some [Core.iprjAddr B 0] := by
    change membersAt E₀ B = some [Core.iprjAddr B 0]
    simp only [membersAt, hcb, hms, indcAddrs]
    exact congrArg (fun x => some [x]) (LoadedReads.memberAddr_indc B 0 ind₀)
  unfold derivedFlatAt at hder
  change (match V.members B with
    | none => none
    | some ms => match originals V off ms with
      | none => none
      | some os => nestedWalk V B n 0 os) = some flat at hder
  rw [hmb] at hder; dsimp only at hder
  cases hos : originals V off [Core.iprjAddr B 0] with
  | none => rw [hos] at hder; cases hder
  | some os =>
    rw [hos] at hder; dsimp only at hder
    simp only [originals] at hos
    cases hci0 : V.ci (Core.iprjAddr B 0) with
    | none => rw [hci0] at hos; cases hos
    | some opt0 =>
      rw [hci0] at hos
      cases opt0 with
      | none => cases hos
      | some info0 =>
        simp only [Option.some.injEq] at hos
        subst hos
        have hinfo0_eq : info0 = ⟨ind₀.lvls.toNat, ind₀.params.toNat,
            ind₀.ctors.size, B, 0⟩ := by
          obtain ⟨ca, pr, cb', ms', ind', hca, hpr, hcb', hms', hget, hinf⟩ := indInfoAt_inv hci0
          have hca_eq := Option.some.inj (hca.symm.trans hmem0); subst hca_eq
          simp only [memberProjection] at hpr; injection hpr with hpr_eq; subst hpr_eq
          have hcb_eq := Option.some.inj (hcb'.symm.trans hcb); subst hcb_eq
          rw [hms] at hms'; injection hms' with hms_eq; subst hms_eq
          have h0 : (0 : Nat).toUInt64.toNat = 0 := by decide
          rw [h0] at hget
          have hind_eq := Ixon.MutConst.indc.inj (Option.some.inj hget); subst hind_eq
          rw [hinf, h0]
        cases n with
        | zero => simp [nestedWalk] at hder
        | succ n1 =>
          simp only [nestedWalk, List.getElem?_cons_zero, hci0] at hder
          cases hcs : ctorsScan V B info0 false [] ((List.range info0.nl).map fun j => .param (off + j))
              [⟨Core.iprjAddr B 0, false, [], (List.range info0.nl).map fun j => .param (off + j)⟩] with
          | none => rw [hcs] at hder; cases hder
          | some acc1 =>
            rw [hcs] at hder
            have hloop_id : ∀ (cs : List Nat) (acc acc' : List FlatEntry),
                ctorsLoop V B info0 false [] ((List.range info0.nl).map fun j => .param (off + j))
                  cs acc = some acc' → acc' = acc := by
              intro cs
              induction cs with
              | nil => intro acc acc' h; exact (Option.some.inj h).symm
              | cons c rest ih =>
                intro acc acc' h
                simp only [ctorsLoop] at h
                cases h1 : ctorScan V B info0 false [] _ acc c with
                | none => rw [h1] at h; cases h
                | some a1 =>
                  rw [h1] at h
                  have ha1 : a1 = acc := by
                    unfold ctorScan at h1
                    rw [hinfo0_eq] at h1
                    cases hct : V.ctorType B 0 c with
                    | none => rw [hct] at h1; cases h1
                    | some cty =>
                      rw [hct] at h1
                      simp only [ctorBody] at h1
                      cases hp : peelForalls ind₀.params.toNat (exprInstLevels _ cty) with
                      | none => rw [hp] at h1; cases h1
                      | some body =>
                        rw [hp] at h1
                        have hcty_keys : ∀ k, KeyIn k cty → k = T := by
                          change ctorTypeAt t E₀ B 0 c = some cty at hct
                          unfold ctorTypeAt at hct
                          rw [hcb] at hct; dsimp only at hct
                          rw [hms] at hct; dsimp only at hct
                          rw [show (#[.indc ind₀] : Array Ixon.MutConst)[0]? = some (.indc ind₀) from rfl] at hct
                          dsimp only at hct
                          cases hcj : ind₀.ctors[c]? with
                          | none => rw [hcj] at hct; cases hct
                          | some ct =>
                            rw [hcj] at hct
                            have hld : loadedAt t (fun x => E₀.blobs.get? x) cb
                                (blockSelf t B #[.indc ind₀]) ct.lvls.toNat
                                (mutsRoot #[.indc ind₀] 0 + 1 + (c : F)) ct.typ = some cty := hct
                            unfold loadedAt at hld
                            cases hrd : (exprReader t (fun x => E₀.blobs.get? x) cb id
                                (blockSelf t B #[.indc ind₀])).read ct.typ with
                            | error _ => rw [hrd] at hld; cases hld
                            | ok E_rd =>
                              rw [hrd] at hld
                              have hann := canonAnn_annotates hld
                              have hrkeys := Binding.read_keys (src := cb) (P := fun k => k = T) ht
                                (fun i _ _ ha => by
                                  have hlt := (Array.getElem?_eq_some_iff.mp ha).1
                                  rw [Array.isEmpty_iff.mp hrefs] at hlt
                                  simp at hlt)
                                (fun i k hs => by
                                  unfold blockSelf at hs
                                  cases hi : (#[.indc ind₀] : Array Ixon.MutConst)[i]? with
                                  | none => rw [hi] at hs; cases hs
                                  | some mi =>
                                    rw [hi] at hs
                                    have hi0 : i = 0 := by
                                      have hlt := (Array.getElem?_eq_some_iff.mp hi).1
                                      simp at hlt; omega
                                    subst hi0
                                    rw [show (#[.indc ind₀] : Array Ixon.MutConst)[0]? = some (.indc ind₀) from rfl] at hi
                                    injection hi with hi
                                    subst hi
                                    injection hs with hs'
                                    injection hs' with hk'
                                    rw [← hk', LoadedReads.memberAddr_indc]; rfl)
                                (fun i hi => by
                                  simp only [IxVM.Consistency.usedRefIdxs, hms]
                                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨.indc ind₀, by simp,
                                    by
                                      simp only [IxVM.Consistency.mutRefIdxs]
                                      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ct,
                                        by simpa using Array.mem_of_getElem? hcj, hi⟩)⟩)) hrd
                              intro k hk
                              exact hrkeys k (Binding.keyIn_of_annotates hann hk)
                        exact hocc_only _ 0 body acc a1
                          (fun k hk => hcty_keys k (keyIn_exprInstLevels (keyIn_of_peelForalls hp hk))) h1
                  subst a1
                  exact ih acc acc' h
            have hacc1 : acc1 = [⟨Core.iprjAddr B 0, false, [],
                (List.range info0.nl).map fun j => .param (off + j)⟩] :=
              hloop_id (List.range info0.nctors) _ acc1 hcs
            rw [hacc1] at hder
            cases n1 with
            | zero => simp [nestedWalk] at hder
            | succ n2 =>
              simp only [nestedWalk, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at hder
              subst hder
              rfl

/-- Every auxiliary entry `eF ∈ derivedF` produced by `derivedFlatAt` brings every member of its
container block `ms` (with `V.members blk = some ms` and `eF.addr ∈ ms`) at the exact same
`params` and `levels`. -/
theorem derivedFlatAt_aux_group_closed {V : FlatView} {B : _root_.Address} {off n : Nat}
    {derivedF : List FlatEntry}
    (h : derivedFlatAt V B off n = some derivedF) :
    ∀ eF ∈ derivedF, eF.aux = true →
      ∃ blk ms, V.members blk = some ms ∧ eF.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, eF.params, eF.levels⟩ : FlatEntry) ∈ derivedF := by
  let Inv (acc : List FlatEntry) : Prop :=
    ∀ e ∈ acc, e.aux = true →
      ∃ blk ms, V.members blk = some ms ∧ e.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, e.params, e.levels⟩ : FlatEntry) ∈ acc
  have hadd_sub : ∀ (ms : List _root_.Address) (sp : List KExpr) (us : List Level)
      (acc : List FlatEntry), ∀ e ∈ acc, e ∈ addBlockMembers ms sp us acc := by
    intro ms sp us
    induction ms with
    | nil => intro acc e he; exact he
    | cons m rest ih =>
      intro acc e he
      simp only [addBlockMembers]
      split
      · exact ih acc e he
      · exact ih _ e (List.mem_append_left _ he)
  have hadd_mem : ∀ (ms : List _root_.Address) (sp : List KExpr) (us : List Level)
      (acc : List FlatEntry), ∀ m ∈ ms, (⟨m, true, sp, us⟩ : FlatEntry) ∈ addBlockMembers ms sp us acc := by
    intro ms sp us
    induction ms with
    | nil => intro _ _ hm; cases hm
    | cons m rest ih =>
      intro acc m' hm'
      simp only [addBlockMembers]
      rcases List.mem_cons.mp hm' with rfl | hrest
      · split
        · rename_i hin
          simp only [auxEntryIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hin
          obtain ⟨e, he, ⟨⟨⟨haux, ha⟩, hp⟩, hl⟩⟩ := hin
          have heq : e = ⟨m', true, sp, us⟩ := by cases e; simp_all
          exact hadd_sub rest sp us acc _ (heq ▸ he)
        · exact hadd_sub rest sp us _ _ (List.mem_append_right _ (List.mem_singleton_self _))
      · split
        · exact ih acc m' hrest
        · exact ih _ m' hrest
  have hadd_inv : ∀ (blk : _root_.Address) (ms : List _root_.Address) (sp : List KExpr)
      (us : List Level) (acc : List FlatEntry),
      V.members blk = some ms → Inv acc → Inv (addBlockMembers ms sp us acc) := by
    intro blk ms sp us acc hmb hinv
    have hnew : ∀ (ms' : List _root_.Address) (acc₀ : List FlatEntry),
        (∀ x ∈ ms', x ∈ ms) →
        (∀ e ∈ acc₀, e ∈ acc ∨ (e.aux = true ∧ e.addr ∈ ms ∧ e.params = sp ∧ e.levels = us)) →
        ∀ e ∈ addBlockMembers ms' sp us acc₀,
          e ∈ acc ∨ (e.aux = true ∧ e.addr ∈ ms ∧ e.params = sp ∧ e.levels = us) := by
      intro ms'
      induction ms' with
      | nil => intro acc₀ _ h0 e he; exact h0 e he
      | cons m rest ih =>
        intro acc₀ hsub h0 e he
        simp only [addBlockMembers] at he
        split at he
        · exact ih acc₀ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h0 e he
        · refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (fun e' he' => ?_) e he
          rcases List.mem_append.mp he' with h1 | h2
          · exact h0 e' h1
          · rw [List.mem_singleton.mp h2]
            exact Or.inr ⟨rfl, hsub m (List.mem_cons_self ..), rfl, rfl⟩
    intro e he haux
    rcases hnew ms acc (fun _ hx => hx) (fun _ hx => Or.inl hx) e he with hold | ⟨_, haddr, hp, hl⟩
    · obtain ⟨blk', ms', hmb', hm', hall'⟩ := hinv e hold haux
      exact ⟨blk', ms', hmb', hm', fun m hm => hadd_sub ms sp us acc _ (hall' m hm)⟩
    · subst hp hl
      exact ⟨blk, ms, hmb, haddr, fun m hm => hadd_mem ms e.params e.levels acc m hm⟩
  have hocc : ∀ (f : Nat) (e : KExpr) (d : Nat) (acc acc' : List FlatEntry),
      Inv acc → occScanF V B f e d acc = some acc' → Inv acc' := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _ h; cases h
    | succ f ih =>
      have hsc : ∀ (d : Nat) (xs : List KExpr) (acc acc' : List FlatEntry),
          Inv acc → scanList (fun x a => occScanF V B f x d a) xs acc = some acc' → Inv acc' := by
        intro d xs
        induction xs with
        | nil => intro acc acc' hi h; rw [← Option.some.inj h]; exact hi
        | cons x rest ihx =>
          intro acc acc' hi h
          simp only [scanList] at h
          cases h1 : occScanF V B f x d acc with
          | none => rw [h1] at h; cases h
          | some a1 => rw [h1] at h; exact ihx a1 acc' (ih x d acc a1 hi h1) h
      intro e d acc acc' hi h
      simp only [occScanF] at h
      cases hm : mentions V B e with
      | none => rw [hm] at h; cases h
      | some b =>
        rw [hm] at h
        cases b with
        | false => rw [← Option.some.inj h]; exact hi
        | true =>
          dsimp only at h
          cases e with
          | app ff arg =>
            simp only [appCase] at h
            cases hco : constOf (Expr.getAppFn (ff.app arg)) with
            | none =>
              rw [hco] at h; dsimp only at h
              cases h1 : occScanF V B f (Expr.getAppFn (ff.app arg)) d acc with
              | none => rw [h1] at h; cases h
              | some a1 => rw [h1] at h; dsimp only at h; exact hsc d _ a1 acc' (ih _ d acc a1 hi h1) h
            | some p =>
              rw [hco] at h; dsimp only at h
              cases ha : V.addr p.1 with
              | none => rw [ha] at h; cases h
              | some ca =>
                rw [ha] at h; dsimp only at h
                cases hci : V.ci ca with
                | none => rw [hci] at h; cases h
                | some opt =>
                  rw [hci] at h
                  cases opt with
                  | none => exact hsc d _ acc acc' hi h
                  | some info =>
                    dsimp only at h
                    cases hn : nestedAt V B info (Expr.getAppArgs (ff.app arg)) with
                    | none => rw [hn] at h; cases h
                    | some bn =>
                      rw [hn] at h
                      cases bn with
                      | false => exact hsc d _ acc acc' hi h
                      | true =>
                        cases hmb : V.members info.blk with
                        | none => rw [hmb] at h; cases h
                        | some ms =>
                          rw [hmb] at h; dsimp only at h
                          cases hlo : occParamsLower ((Expr.getAppArgs (ff.app arg)).take info.np) d with
                          | none => rw [hlo] at h; cases h
                          | some sp =>
                            rw [hlo] at h; dsimp only at h
                            rw [← Option.some.inj h]
                            exact hadd_inv info.blk ms sp p.2 acc hmb hi
          | lam t b _ | forallE t b _ =>
            dsimp only at h
            cases h1 : occScanF V B f t d acc with
            | none => rw [h1] at h; cases h
            | some a1 => rw [h1] at h; dsimp only at h; exact ih b (d + 1) a1 acc' (ih t d acc a1 hi h1) h
          | letE t v b _ =>
            dsimp only at h
            cases h1 : occScanF V B f t d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h; dsimp only at h
              cases h2 : occScanF V B f v d a1 with
              | none => rw [h2] at h; cases h
              | some a2 => rw [h2] at h; dsimp only at h; exact ih b (d + 1) a2 acc' (ih v d a1 a2 (ih t d acc a1 hi h1) h2) h
          | proj _ _ x => exact ih x d acc acc' hi h
          | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rw [← Option.some.inj h]; exact hi
  have hloop : ∀ (info : IndInfo) (aux : Bool) (sp : List KExpr) (us : List Level)
      (cs : List Nat) (acc acc' : List FlatEntry),
      Inv acc → ctorsLoop V B info aux sp us cs acc = some acc' → Inv acc' := by
    intro info aux sp us cs
    induction cs with
    | nil => intro acc acc' hi h; rw [← Option.some.inj h]; exact hi
    | cons c rest ihc =>
      intro acc acc' hi h
      simp only [ctorsLoop] at h
      cases h1 : ctorScan V B info aux sp us acc c with
      | none => rw [h1] at h; cases h
      | some a1 =>
        rw [h1] at h
        have hi1 : Inv a1 := by
          unfold ctorScan at h1
          cases hct : V.ctorType info.blk info.idx c with
          | none => rw [hct] at h1; cases h1
          | some cty =>
            rw [hct] at h1; dsimp only at h1
            cases hcb : ctorBody aux info.np sp (exprInstLevels us cty) with
            | none => rw [hcb] at h1; cases h1
            | some body => rw [hcb] at h1; dsimp only at h1; exact hocc _ body 0 acc a1 hi h1
        exact ihc a1 acc' hi1 h
  have hwalk : ∀ (n i : Nat) (acc acc' : List FlatEntry),
      Inv acc → nestedWalk V B n i acc = some acc' → Inv acc' := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; cases h
    | succ n ih =>
      intro i acc acc' hi h
      simp only [nestedWalk] at h
      cases hg : acc[i]? with
      | none => rw [hg] at h; rw [← Option.some.inj h]; exact hi
      | some e =>
        rw [hg] at h; dsimp only at h
        cases hci : V.ci e.addr with
        | none => rw [hci] at h; cases h
        | some opt =>
          rw [hci] at h
          cases opt with
          | none => cases h
          | some info =>
            dsimp only at h
            cases hcs : ctorsScan V B info e.aux e.params e.levels acc with
            | none => rw [hcs] at h; cases h
            | some a1 =>
              rw [hcs] at h; dsimp only at h
              exact ih (i + 1) a1 acc' (hloop info e.aux e.params e.levels _ acc a1 hi hcs) h
  have horig : ∀ (ms : List _root_.Address) (os : List FlatEntry),
      originals V off ms = some os → Inv os := by
    intro ms
    induction ms with
    | nil =>
      intro os h e he
      simp only [originals, Option.some.injEq] at h; subst h; cases he
    | cons m rest ihm =>
      intro os h
      simp only [originals] at h
      cases hci : V.ci m with
      | none => rw [hci] at h; cases h
      | some opt =>
        rw [hci] at h
        cases opt with
        | none => cases h
        | some info =>
          cases hr : originals V off rest with
          | none => rw [hr] at h; cases h
          | some os' =>
            rw [hr] at h; injection h with hos; subst hos
            intro e he haux
            rcases List.mem_cons.mp he with rfl | he'
            · cases haux
            · obtain ⟨blk', ms', hmb', hm', hall'⟩ := ihm os' hr e he' haux
              exact ⟨blk', ms', hmb', hm', fun x hx => List.mem_cons_of_mem _ (hall' x hx)⟩
  unfold derivedFlatAt at h
  cases hmb : V.members B with
  | none => rw [hmb] at h; cases h
  | some ms =>
    rw [hmb] at h; dsimp only at h
    cases hos : originals V off ms with
    | none => rw [hos] at h; cases h
    | some os =>
      rw [hos] at h; dsimp only at h
      exact hwalk n 0 os derivedF (horig ms os hos) h

/-! ## Section 3: Unfold and `constsResolve` closure -/

private theorem constsResolve_of_annotates_pair_mr {env : Env .anon} :
    ∀ {e₁ e₂ e₀ : KExpr}, Annotates e₁ e₀ → Annotates e₂ e₀ →
      e₂.constsResolve env = true → e₁.constsResolve env = true
  | _, _, _, .bvar, .bvar, h => h
  | _, _, _, .fvar h1, .fvar h2, h => by
    simp only [Expr.constsResolve] at h ⊢
    exact constsResolve_of_annotates_pair_mr h1 h2 h
  | _, _, _, .sort, .sort, h => h
  | _, _, _, .const, .const, h => h
  | _, _, _, .lit, .lit, h => h
  | _, _, _, .app hf1 ha1, .app hf2 ha2, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_annotates_pair_mr hf1 hf2 h.1,
      constsResolve_of_annotates_pair_mr ha1 ha2 h.2⟩
  | _, _, _, .lam ht1 hb1, .lam ht2 hb2, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_annotates_pair_mr ht1 ht2 h.1,
      constsResolve_of_annotates_pair_mr hb1 hb2 h.2⟩
  | _, _, _, .forallE ht1 hb1, .forallE ht2 hb2, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_annotates_pair_mr ht1 ht2 h.1,
      constsResolve_of_annotates_pair_mr hb1 hb2 h.2⟩
  | _, _, _, .proj he1, .proj he2, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, constsResolve_of_annotates_pair_mr he1 he2 h.2⟩
  | _, _, _, .letE h1, .letE h2, h => constsResolve_of_annotates_pair_mr h1 h2 h

private theorem constsResolve_exprInstLevels_mr {env : Env .anon} (us : List Level) :
    ∀ e : KExpr, (exprInstLevels us e).constsResolve env = e.constsResolve env := by
  intro e
  cases us with
  | nil => simp [exprInstLevels]
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | fvar _ _ ih => simp [exprInstLevelsWalk, Expr.constsResolve, ih]
    | app _ _ ihf iha => simp [exprInstLevelsWalk, Expr.constsResolve, ihf, iha]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihb]
    | letE _ _ _ _ iht ihv ihb =>
      simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihv, ihb]
    | proj _ _ _ ihe => simp [exprInstLevelsWalk, Expr.constsResolve, ihe]

/-- Every definition unfolded by `(ReconView.ofStore t E₀).unfold k us` at a key `k` stored in
`env` has all its constants resolved in `env`. -/
theorem unfold_constsResolve_of_prov_mr {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true) (hpin : PreludePinned t)
    (hwf : Ix.Kernel.EnvWF env)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ k us v, (env.find? k).isSome = true →
      (ReconView.ofStore t E₀).unfold k us = some (some v) → v.constsResolve env = true := by
  intro k us v hfk hunf
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfk
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  unfold ReconView.ofStore unfoldAt at hunf
  dsimp only at hunf
  cases ha : keyAddr t k with
  | none => rw [ha] at hunf; cases hunf
  | some a =>
    rw [ha] at hunf; dsimp only at hunf
    cases hdef : defnAt t E₀ a with
    | none => rw [hdef] at hunf; cases hunf
    | some opt_d =>
      rw [hdef] at hunf
      cases opt_d with
      | none => cases hunf
      | some pd =>
        rcases pd with ⟨n_d, w_d⟩
        dsimp only at hunf
        split at hunf
        · injection hunf with h1; injection h1 with hv_eq
          have hnot_aux : isModelAux ci = false := by
            unfold isModelAux
            rw [hname]
            cases hk : k with
            | role _ | id _ => rfl
            | aux _ _ => simp [hk, keyAddr] at ha
          have hmem_cl : ci ∈ (claimedEnv env).consts := by
            rw [claimedEnv, List.mem_filter]
            exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, by simp [hnot_aux]⟩
          have hka : Core.keyOf t a = k := by
            cases hk : k with
            | role r => simp only [hk, keyAddr] at ha; exact Core.keyOf_of_addressOf htwf ha
            | id x =>
              simp only [hk, keyAddr, Option.some.injEq] at ha; subst ha
              rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
              · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
                rw [hk] at hname; cases hname
              · obtain ⟨r, hr, -⟩ := pinnedBasis_role_mr hpb; rw [hname, hk] at hr; cases hr
              · have hkn := readsIn_name hr₀
                rw [hst.name_eq.symm, hname, hk] at hkn
                change Consistency.keyOf t x = .id x
                unfold Consistency.keyOf at hkn ⊢
                cases hr? : t.bound.find? (·.2 == a') with
                | none => rw [hr?] at hkn; cases hkn; rw [hr?]
                | some p => rw [hr?] at hkn; cases hkn
            | aux _ _ => simp [hk, keyAddr] at ha
          have hfinish : ∀ {w w₀ val : KExpr} {blob : _root_.Address → Option ByteArray}
              {src : Ixon.Constant} {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
              {nl : Nat} {root : F} {e_ix : Ixon.Expr},
              loadedAt t blob src self nl root e_ix = some w →
              (exprReader t blob src id self).read e_ix = .ok w₀ →
              Annotates val w₀ →
              val.constsResolve env = true →
              v = exprInstLevels us w →
              v.constsResolve env = true := by
            intro w w₀ val blob src self nl root e_ix hld hr hann_val hcr_val hv_eq'
            have hann_w : Annotates w w₀ := by
              unfold loadedAt at hld; rw [hr] at hld; exact canonAnn_annotates hld
            rw [hv_eq', constsResolve_exprInstLevels_mr]
            exact constsResolve_of_annotates_pair_mr hann_w hann_val hcr_val
          rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
          · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
            rw [← hname] at ha; cases ha
          · obtain ⟨r, hr_name, hr_ord⟩ := pinnedBasis_role_mr hpb
            rw [hname] at hr_name; subst hr_name
            obtain ⟨a_b, c_b, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
            have ha_eq : a = a_b := Core.keyOf_inj htwf (hka.trans hkb.symm)
            subst ha_eq
            have hno_def : StoreInhabit.basisRows.all (fun e => match e.2.info with
                | .defn _ | .dPrj _ => false
                | _ => true) = true := by decide +kernel
            have hok := List.all_eq_true.mp hno_def (a, c_b) (StoreInhabit.store_record_inv hcb_st)
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca = c_b := (hR_agree a c_b ca (hR_bas a c_b hcb_st) hca).symm
              subst ca
              rw [hca] at hdef; dsimp only at hdef
              cases hinfo : c_b.info with
              | defn _ | dPrj _ => rw [hinfo] at hok; cases hok
              | _ => rw [hinfo] at hdef; cases hdef
          · have hkn : ci₀.name = Core.keyOf t a' := readsIn_name hr₀
            have ha_eq : a = a' := Core.keyOf_inj htwf (hka.trans (hname.symm.trans (hst.name_eq.trans hkn)))
            subst ha_eq
            obtain ⟨ca', hcaR, hbody⟩ := hr₀
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca' = ca := hR_agree a ca' ca hcaR hca
              subst ca'
              rw [hca] at hdef; dsimp only at hdef
              cases hinfo : ca.info with
              | defn d =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                obtain ⟨-, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                cases hdk : d.kind with
                | defn =>
                  rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                  obtain ⟨hint₀, rfl⟩ := hshape
                  cases hld : loadedAt t (fun x => E₀.blobs.get? x) ca (soloSelf t a) d.lvls.toNat 1 d.value with
                  | none => rw [hld] at hdef; cases hdef
                  | some w =>
                    rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                    obtain ⟨-, rfl⟩ := hdef
                    cases ci with
                    | defnInfo cv val hint =>
                      have hcw := hwf _ (Ix.Kernel.Semantics.Env.find?_mem hci)
                      have hld_r := hld; unfold loadedAt at hld_r
                      cases hrE : (exprReader t (fun x => E₀.blobs.get? x) ca id (soloSelf t a)).read d.value with
                      | error _ => rw [hrE] at hld_r; cases hld_r
                      | ok w₀ =>
                        have hrR := ReaderReads.exprReader_mono hR_blob hrE
                        have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR)
                        subst hw₀
                        exact hfinish hld hrE hst.2.1 (hcw.2.2.2.2.1 cv val hint rfl).2.2.1 hv_eq.symm
                    | _ => cases hst.2
                | thm | opaq => rw [hdk] at hdef; cases hdef
              | dPrj p =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                cases hcb : recordOf E₀ p.block with
                | none => rw [hcb] at hdef; cases hdef
                | some cb =>
                  rw [hcb] at hdef; dsimp only at hdef
                  obtain ⟨cb', ms', d', ⟨hcbR, hms', hd', -, -, -⟩, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                  have hcb_eq : cb' = cb := hR_agree p.block cb' cb hcbR hcb
                  subst cb'
                  rw [hms'] at hdef; dsimp only at hdef
                  cases hd_get : ms'[p.idx.toNat]? with
                  | none => rw [hd_get] at hd'; cases hd'
                  | some m =>
                    rw [hd_get] at hdef hd'
                    cases hd'
                    dsimp only at hdef
                    cases hdk : d'.kind with
                    | defn =>
                      rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                      obtain ⟨hint₀, rfl⟩ := hshape
                      cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb (blockSelf t p.block ms')
                          d'.lvls.toNat (mutsRoot ms' p.idx.toNat + 1) d'.value with
                      | none => rw [hld] at hdef; cases hdef
                      | some w =>
                        rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                        obtain ⟨-, rfl⟩ := hdef
                        cases ci with
                        | defnInfo cv val hint =>
                          have hcw := hwf _ (Ix.Kernel.Semantics.Env.find?_mem hci)
                          have hld_r := hld; unfold loadedAt at hld_r
                          cases hrE : (exprReader t (fun x => E₀.blobs.get? x) cb id
                              (blockSelf t p.block ms')).read d'.value with
                          | error _ => rw [hrE] at hld_r; cases hld_r
                          | ok w₀ =>
                            have hrR := ReaderReads.exprReader_mono hR_blob hrE
                            have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR)
                            subst hw₀
                            exact hfinish hld hrE hst.2.1 (hcw.2.2.2.2.1 cv val hint rfl).2.2.1 hv_eq.symm
                        | _ => cases hst.2
                    | thm | opaq => rw [hdk] at hdef; cases hdef
              | axio _ | quot _ | muts _ | recr _ | cPrj _ | rPrj _ | iPrj _ =>
                rw [hinfo] at hdef; cases hdef
        · cases hunf

private theorem constsResolve_mkAppN_mr {env : Env .anon} :
    ∀ {f : KExpr} {args : List KExpr},
      f.constsResolve env = true → (∀ a ∈ args, a.constsResolve env = true) →
      (Expr.mkAppN f args).constsResolve env = true
  | f, [], hf, _ => hf
  | f, a :: rest, hf, hargs => by
    simp only [Expr.mkAppN]
    exact constsResolve_mkAppN_mr (by simp [Expr.constsResolve, hf, hargs a (List.mem_cons_self ..)])
      (fun x hx => hargs x (List.mem_cons_of_mem a hx))

private theorem constsResolve_getAppArgs_mr {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact constsResolve_getAppArgs_mr h.1 x hx'
    · exact h.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ =>
    fun _ hx => by simp [Expr.getAppArgs] at hx

private theorem constsResolve_liftLooseBVars_mr {env : Env .anon} (n : Nat) :
    ∀ {e : KExpr} (c : Nat), (e.liftLooseBVars n c).constsResolve env = e.constsResolve env
  | .bvar _, _ => by unfold Expr.liftLooseBVars; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.constsResolve, constsResolve_liftLooseBVars_mr n c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.constsResolve,
      constsResolve_liftLooseBVars_mr n c, constsResolve_liftLooseBVars_mr n (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.constsResolve,
      constsResolve_liftLooseBVars_mr n c, constsResolve_liftLooseBVars_mr n (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.liftLooseBVars, Expr.constsResolve, constsResolve_liftLooseBVars_mr n c]

private theorem constsResolve_instantiate1Lift_mr {env : Env .anon} {v : KExpr}
    (hv : v.constsResolve env = true) :
    ∀ {e : KExpr} (d : Nat), e.constsResolve env = true →
      (e.instantiate1Lift v d).constsResolve env = true
  | .bvar i, d, _ => by
    unfold Expr.instantiate1Lift
    split
    · rw [constsResolve_liftLooseBVars_mr]; exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, d, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve,
      constsResolve_instantiate1Lift_mr hv d h.1, constsResolve_instantiate1Lift_mr hv d h.2]
  | .lam t b _, d, h | .forallE t b _, d, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve,
      constsResolve_instantiate1Lift_mr hv d h.1, constsResolve_instantiate1Lift_mr hv (d + 1) h.2]
  | .letE t val b _, d, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve,
      constsResolve_instantiate1Lift_mr hv d h.1.1,
      constsResolve_instantiate1Lift_mr hv d h.1.2,
      constsResolve_instantiate1Lift_mr hv (d + 1) h.2]
  | .proj _ _ e, d, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve, h.1, constsResolve_instantiate1Lift_mr hv d h.2]

private theorem constsResolve_lowerBVars_mr {env : Env .anon} (n : Nat) :
    ∀ {e : KExpr} (c : Nat), (e.lowerBVars n c).constsResolve env = e.constsResolve env
  | .bvar _, _ => by unfold Expr.lowerBVars; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mr n c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars_mr n c, constsResolve_lowerBVars_mr n (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars_mr n c, constsResolve_lowerBVars_mr n (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mr n c]

theorem hnfSpine_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true) :
    ∀ {n : Nat} {e : KExpr} {sp : List KExpr} {r : KExpr},
      e.constsResolve env = true → (∀ a ∈ sp, a.constsResolve env = true) →
      hnfSpine V n e sp = some r → r.constsResolve env = true
  | 0, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e, sp, r, hKe, hsp, h => by
    cases e with
    | bvar _ | fvar _ _ | sort _ | lit _ | forallE _ _ _ =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h
      exact constsResolve_mkAppN_mr hKe hsp
    | app f a =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
      simp only [hnfSpine] at h
      exact hnfSpine_constsResolve hUnf hKe.1
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hKe.2
          · exact hsp x hx') h
    | const k us =>
      simp only [hnfSpine] at h
      cases hu : V.unfold k us with
      | none => rw [hu] at h; cases h
      | some opt =>
        rw [hu] at h
        cases opt with
        | none =>
          simp only [Option.some.injEq] at h; subst h
          exact constsResolve_mkAppN_mr hKe hsp
        | some v =>
          exact hnfSpine_constsResolve hUnf (hUnf k us v hKe hu) hsp h
    | lam _ body _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
      cases sp with
      | nil =>
        simp only [hnfSpine, Option.some.injEq] at h; subst h
        simp [Expr.constsResolve, hKe.1, hKe.2]
      | cons a rest =>
        simp only [hnfSpine] at h
        exact hnfSpine_constsResolve hUnf
          (constsResolve_instantiate1Lift_mr (hsp a (List.mem_cons_self ..)) 0 hKe.2)
          (fun x hx => hsp x (List.mem_cons_of_mem a hx)) h
    | letE _ _ _ _ =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h
      exact constsResolve_mkAppN_mr hKe hsp
    | proj s i e =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
      simp only [hnfSpine] at h
      cases hinner : hnfSpine V n e [] with
      | none => rw [hinner] at h; cases h
      | some e' =>
        rw [hinner] at h; dsimp only at h
        have hKe' := hnfSpine_constsResolve hUnf hKe.2 (fun _ hx => by cases hx) hinner
        cases hp : projStep V s i e' with
        | none => rw [hp] at h; cases h
        | some opt =>
          rw [hp] at h
          cases opt with
          | none =>
            simp only [Option.some.injEq] at h; subst h
            exact constsResolve_mkAppN_mr (by simp [Expr.constsResolve, hKe.1, hKe']) hsp
          | some val =>
            have hKval : val.constsResolve env = true := by
              unfold projStep at hp
              cases hfn : e'.getAppFn with
              | const k cus =>
                rw [hfn] at hp; dsimp only at hp
                cases ha : V.addr k with
                | none => rw [ha] at hp; cases hp
                | some ca =>
                  rw [ha] at hp; dsimp only at hp
                  cases hco : V.ctorOf ca with
                  | none => rw [hco] at hp; cases hp
                  | some optc =>
                    rw [hco] at hp
                    cases optc with
                    | none => cases hp
                    | some cd =>
                      cases hsa : V.addr s with
                      | none => rw [hsa] at hp; cases hp
                      | some sa =>
                        rw [hsa] at hp; dsimp only at hp
                        cases hsi : V.ind sa with
                        | none => rw [hsi] at hp; cases hp
                        | some opts =>
                          rw [hsi] at hp
                          cases opts with
                          | none => cases hp
                          | some sd =>
                            dsimp only at hp
                            split at hp
                            · cases hmd : V.modeled sd.blk with
                              | none => rw [hmd] at hp; cases hp
                              | some bm =>
                                rw [hmd] at hp
                                cases bm with
                                | true => cases hp
                                | false =>
                                  dsimp only at hp
                                  split at hp
                                  · injection hp with hget
                                    exact constsResolve_getAppArgs_mr hKe' val (List.mem_of_getElem? hget)
                                  · cases hp
                            · cases hp
              | _ => rw [hfn] at hp; cases hp
            exact hnfSpine_constsResolve hUnf hKval hsp h

private theorem binderOf_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true) {f : Nat} {e d b : KExpr} {m : BinderMeta}
    (hKe : e.constsResolve env = true)
    (hb : binderOf V f e = some (some (d, b, m))) :
    d.constsResolve env = true ∧ b.constsResolve env = true := by
  unfold binderOf at hb
  cases hi : isForall e with
  | some t =>
    rw [hi] at hb; simp only [Option.some.injEq] at hb; subst hb
    cases e with
    | forallE _ _ _ =>
      simp only [isForall, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, -⟩ := hi
      exact Bool.and_eq_true _ _ |>.mp hKe
    | _ => simp [isForall] at hi
  | none =>
    rw [hi] at hb
    cases hh : hnf V f e with
    | none => rw [hh] at hb; cases hb
    | some w =>
      rw [hh] at hb; simp only [Option.map_some, Option.some.injEq] at hb
      have hKw := hnfSpine_constsResolve hUnf hKe (fun _ hx => by cases hx) hh
      cases w with
      | forallE _ _ _ =>
        simp only [isForall, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        exact Bool.and_eq_true _ _ |>.mp hKw
      | _ => simp [isForall] at hb

theorem whnfTele_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true) (f : Nat) :
    ∀ {n : Nat} {e r : KExpr},
      e.constsResolve env = true → whnfTele V f n e = some r → r.constsResolve env = true
  | 0, _, _, _, h => by simp [whnfTele] at h
  | n + 1, e, r, hKe, h => by
    simp only [whnfTele] at h
    cases hh : hnf V f e with
    | none => rw [hh] at h; cases h
    | some w =>
      rw [hh] at h; dsimp only at h
      have hKw := hnfSpine_constsResolve hUnf hKe (fun _ hx => by cases hx) hh
      cases hi : isForall w with
      | none => rw [hi] at h; injection h with h; subst h; exact hKw
      | some p =>
        rw [hi] at h; dsimp only at h
        cases w with
        | forallE d b m =>
          simp only [isForall, Option.some.injEq] at hi; subst hi
          simp only [Expr.constsResolve, Bool.and_eq_true] at hKw
          cases hb : whnfTele V f n b with
          | none => rw [hb] at h; cases h
          | some b' =>
            rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            simp [Expr.constsResolve, hKw.1, whnfTele_constsResolve hUnf f hKw.2 hb]
        | _ => simp [isForall] at hi

theorem collectDoms_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true) (f : Nat) :
    ∀ {n : Nat} {e rest : KExpr} {doms : List KExpr},
      e.constsResolve env = true → collectDoms V f n e = some (doms, rest) →
      (∀ d ∈ doms, d.constsResolve env = true) ∧ rest.constsResolve env = true
  | 0, e, rest, doms, hKe, h => by
    simp only [collectDoms, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hm => nomatch hm), hKe⟩
  | n + 1, e, rest, doms, hKe, h => by
    simp only [collectDoms] at h
    cases hb : binderOf V f e with
    | none => rw [hb] at h; cases h
    | some opt =>
      rw [hb] at h
      cases opt with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(fun _ hm => nomatch hm), hKe⟩
      | some triple =>
        rcases triple with ⟨d, b, m⟩
        dsimp only at h
        obtain ⟨hd_cr, hb_cr⟩ := binderOf_constsResolve hUnf hKe hb
        cases hc : collectDoms V f n b with
        | none => rw [hc] at h; cases h
        | some q =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd, hr⟩ := collectDoms_constsResolve hUnf f hb_cr hc
          exact ⟨fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hd_cr
            · exact hd x hx', hr⟩

private theorem peelMotiveParams_constsResolve {env : Env .anon} {np : Nat} {aux : Bool}
    {sp : List KExpr} (hsp : ∀ s ∈ sp, s.constsResolve env = true) :
    ∀ {k d : Nat} {e r : KExpr},
      e.constsResolve env = true → peelMotiveParams np aux sp k d e = some r →
      r.constsResolve env = true
  | 0, _, e, r, hKe, h => by
    simp only [peelMotiveParams, Option.some.injEq] at h; subst h; exact hKe
  | k + 1, d, .forallE _ b _, r, hKe, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
    simp only [peelMotiveParams, isForall] at h
    have hsub : (substParamFor d np aux sp).constsResolve env = true := by
      unfold substParamFor
      cases aux with
      | false => rfl
      | true =>
        cases hget : sp[d]? with
        | none => rfl
        | some s => exact hsp s (List.mem_of_getElem? hget)
    exact peelMotiveParams_constsResolve hsp
      (constsResolve_instantiate1Lift_mr hsub 0 hKe.2) h
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .app _ _, _, _, h
  | _ + 1, _, .lam _ _ _, _, _, h | _ + 1, _, .letE _ _ _ _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, h => by simp [peelMotiveParams, isForall] at h

private theorem wrapForalls_constsResolve {env : Env .anon} {elim : Level} :
    ∀ {body : KExpr} {doms : List KExpr},
      body.constsResolve env = true → (∀ d ∈ doms, d.constsResolve env = true) →
      (wrapForalls body doms elim).constsResolve env = true
  | body, [], hb, _ => hb
  | body, d :: rest, hb, hd => by
    simp only [wrapForalls, List.foldr_cons, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hd d (List.mem_cons_self ..),
      wrapForalls_constsResolve hb (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩

private theorem wrapLams_constsResolve {env : Env .anon} {elim : Level} :
    ∀ {body : KExpr} {doms : List KExpr},
      body.constsResolve env = true → (∀ d ∈ doms, d.constsResolve env = true) →
      (wrapLams body doms elim).constsResolve env = true
  | body, [], hb, _ => hb
  | body, d :: rest, hb, hd => by
    simp only [wrapLams, List.foldr_cons, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hd d (List.mem_cons_self ..),
      wrapLams_constsResolve hb (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩

private theorem appSpine_constsResolve {env : Env .anon} :
    ∀ {hd : KExpr} {args : List KExpr},
      hd.constsResolve env = true → (∀ a ∈ args, a.constsResolve env = true) →
      (appSpine hd args).constsResolve env = true
  | hd, [], h, _ => h
  | hd, a :: rest, h, ha => by
    simp only [appSpine, List.foldl_cons]
    exact appSpine_constsResolve (by simp [Expr.constsResolve, h, ha a (List.mem_cons_self ..)])
      (fun x hx => ha x (List.mem_cons_of_mem a hx))

private theorem appBVarsDec_constsResolve {env : Env .anon}
    {e : KExpr} (k start : Nat)
    (h : e.constsResolve env = true) : (appBVarsDec e k start).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl

private theorem appBVarsDown_constsResolve {env : Env .anon}
    {e : KExpr} (k : Nat)
    (h : e.constsResolve env = true) : (appBVarsDown e k).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl

private theorem conclIndices_constsResolve {env : Env .anon}
    {e : KExpr} (k : Nat)
    (h : e.constsResolve env = true) : (conclIndices e k).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl

private theorem peelAll_constsResolve {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true →
      (∀ d ∈ (peelAll e).1, d.constsResolve env = true) ∧ (peelAll e).2.constsResolve env = true
  | .forallE d b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    obtain ⟨hd, hr⟩ := peelAll_constsResolve h.2
    refine ⟨fun x hx => ?_, hr⟩
    simp only [peelAll, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact h.1
    · exact hd x hx'
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lit _, h
  | .app _ _, h | .lam _ _ _, h | .letE _ _ _ _, h | .proj _ _ _, h =>
    ⟨fun _ hm => by simp [peelAll] at hm, by simp [peelAll, h]⟩

private theorem fieldBVars_constsResolve {env : Env .anon}
    {e : KExpr} (k start : Nat)
    (h : e.constsResolve env = true) : (fieldBVars e k start).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl

private theorem specParamsLifted_constsResolve {env : Env .anon}
    {hd : KExpr} {sp : List KExpr} (l : Nat)
    (h : hd.constsResolve env = true) (hsp : ∀ s ∈ sp, s.constsResolve env = true) :
    (specParamsLifted hd sp l).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    rw [constsResolve_liftLooseBVars_mr]
    exact hsp s hs

private theorem majorParams_constsResolve {env : Env .anon} {hd : KExpr} (nrp nIdx : Nat)
    (h : hd.constsResolve env = true) : (majorParams hd nrp nIdx).constsResolve env = true :=
  appSpine_constsResolve h fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl

private theorem ctorAppParams_constsResolve {env : Env .anon} {hd : KExpr} {nrp depthNow : Nat}
    {aux : Bool} {sp : List KExpr}
    (h : hd.constsResolve env = true) (hsp : ∀ s ∈ sp, s.constsResolve env = true) :
    (ctorAppParams hd nrp depthNow aux sp).constsResolve env = true := by
  unfold ctorAppParams
  cases aux
  · exact appBVarsDec_constsResolve _ _ h
  · exact specParamsLifted_constsResolve _ h hsp

private theorem mem_zipIdx_left_mr {α : Type} :
    ∀ {l : List α} {x : α} {i n : Nat}, (x, i) ∈ l.zipIdx n → x ∈ l
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | a :: rest, x, i, n, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (mem_zipIdx_left_mr h')

private theorem liftIndices_constsResolve {env : Env .anon}
    {ds : List KExpr} (amt : Nat)
    (hd : ∀ d ∈ ds, d.constsResolve env = true) :
    ∀ x ∈ liftIndices ds amt, x.constsResolve env = true := by
  intro x hx
  unfold liftIndices at hx
  obtain ⟨⟨d, idx⟩, hmem, rfl⟩ := List.mem_map.mp hx
  rw [constsResolve_liftLooseBVars_mr]
  exact hd d (mem_zipIdx_left_mr hmem)

private theorem peelCtorParams_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true)
    {f depth specLift : Nat} {aux : Bool} {sp : List KExpr}
    (hsp : ∀ s ∈ sp, s.constsResolve env = true) :
    ∀ {n j : Nat} {e r : KExpr},
      e.constsResolve env = true →
      peelCtorParams V f depth specLift aux sp n j e = some r →
      r.constsResolve env = true
  | 0, _, e, r, hKe, h => by
    simp only [peelCtorParams, Option.some.injEq] at h; subst h; exact hKe
  | n + 1, j, e, r, hKe, h => by
    simp only [peelCtorParams] at h
    cases hb : binderOf V f e with
    | none => rw [hb] at h; cases h
    | some opt =>
      rw [hb] at h
      cases opt with
      | none => cases h
      | some triple =>
        rcases triple with ⟨d, b, m⟩
        have hb_cr : b.constsResolve env = true := (binderOf_constsResolve hUnf hKe hb).2
        have hsub : (ctorSubstParamFor j depth specLift aux sp).constsResolve env = true := by
          unfold ctorSubstParamFor
          cases aux with
          | false => rfl
          | true =>
            cases hget : sp[j]? with
            | none => rfl
            | some s =>
              rw [constsResolve_liftLooseBVars_mr]
              exact hsp s (List.mem_of_getElem? hget)
        exact peelCtorParams_constsResolve hUnf hsp
          (constsResolve_instantiate1Lift_mr hsub 0 hb_cr) h

theorem fieldsClassify_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true)
    {f : Nat} {flat : List FlatEntry} :
    ∀ {d idx : Nat} {e ret : KExpr} {doms norm : List KExpr} {ri rm : List Nat},
      e.constsResolve env = true →
      fieldsClassify V f flat d idx e = some (doms, ri, rm, ret, norm) →
      (∀ x ∈ doms, x.constsResolve env = true) ∧
      ret.constsResolve env = true ∧
      (∀ x ∈ norm, x.constsResolve env = true) := by
  intro d idx e
  induction e generalizing d idx with
  | forallE dom body _ _ ihb =>
    intro ret doms norm ri rm hKe h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
    simp only [fieldsClassify] at h
    cases hw : whnfTele V f f dom with
    | none => rw [hw] at h; cases h
    | some w =>
      rw [hw] at h; dsimp only at h
      have hKw := whnfTele_constsResolve hUnf f hKe.1 hw
      cases hr : fieldsClassify V f flat d (idx + 1) body with
      | none => rw [hr] at h; cases h
      | some res =>
        rw [hr] at h; dsimp only at h
        rcases res with ⟨doms', ri', rm', ret', norm'⟩
        obtain ⟨hd', hret', hn'⟩ := ihb hKe.2 hr
        cases hir : isRecField V flat (d + idx) w with
        | none =>
          rw [hir] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -, rfl, rfl⟩ := h
          exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hKe.1; exact hd' x hx',
            hret',
            fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hKw; exact hn' x hx'⟩
        | some t =>
          rw [hir] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -, rfl, rfl⟩ := h
          exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hKe.1; exact hd' x hx',
            hret',
            fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hKw; exact hn' x hx'⟩
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro ret doms norm ri rm hKe h
    simp only [fieldsClassify, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, rfl, rfl⟩ := h
    exact ⟨(fun _ hm => nomatch hm), hKe, (fun _ hm => nomatch hm)⟩

/-- Every reconstructed recursor type `Rty = recTypeAt V f flat off nP k` has all constants
resolved in `env`. -/
theorem recTypeAt_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true)
    {f off nP k : Nat} {flat : List FlatEntry} {Rty : KExpr}
    (hflat_cr : ∀ e ∈ flat,
      (env.find? (V.key e.addr)).isSome = true ∧
      (∀ s ∈ e.params, s.constsResolve env = true) ∧
      (∀ indD, V.ind e.addr = some (some indD) →
        indD.ty.constsResolve env = true ∧
        ∀ j cty np, V.ctor indD.blk indD.idx j = some (cty, np) →
          (env.find? (V.key (V.ctorAddr indD.blk indD.idx j))).isSome = true ∧
          cty.constsResolve env = true))
    (hRty : recTypeAt V f flat off nP k = some Rty) :
    Rty.constsResolve env = true := by
  have hallMot : ∀ (es : List FlatEntry) (j : Nat) (mots : List KExpr),
      (∀ e ∈ es, e ∈ flat) →
      allMotives V f (elimLevel off) nP es j = some mots →
      ∀ m ∈ mots, m.constsResolve env = true := by
    intro es
    induction es with
    | nil =>
      intro _ mots _ h m hm
      simp only [allMotives, Option.some.injEq] at h; subst h; cases hm
    | cons e rest ih =>
      intro j mots hsub h
      simp only [allMotives] at h
      cases hi : V.ind e.addr with
      | none => rw [hi] at h; cases h
      | some opt =>
        rw [hi] at h
        cases opt with
        | none => cases h
        | some indD =>
          dsimp only at h
          obtain ⟨hk_cr, hsp_cr, hind_cr⟩ := hflat_cr e (hsub e (List.mem_cons_self ..))
          obtain ⟨hty_cr, _⟩ := hind_cr indD hi
          cases hm : motiveType V f e.addr indD.ty indD.np indD.ni e.levels (elimLevel off) nP e.aux e.params with
          | none => rw [hm] at h; cases h
          | some mt =>
            rw [hm] at h; dsimp only at h
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨restM, hrest, rfl⟩ := h
            have hmt_cr : mt.constsResolve env = true := by
              unfold motiveType at hm
              cases hp : peelMotiveParams nP e.aux e.params indD.np 0 (exprInstLevels e.levels indD.ty) with
              | none => rw [hp] at hm; cases hm
              | some after =>
                rw [hp] at hm; dsimp only at hm
                have hafter := peelMotiveParams_constsResolve hsp_cr
                  (by rw [constsResolve_exprInstLevels_mr]; exact hty_cr) hp
                cases hc : collectDoms V f indD.ni after with
                | none => rw [hc] at hm; cases hm
                | some p =>
                  rw [hc] at hm; simp only [Option.some.injEq] at hm; subst hm
                  obtain ⟨hid_cr, -⟩ := collectDoms_constsResolve hUnf f hafter hc
                  refine wrapForalls_constsResolve ?_ hid_cr
                  simp only [Expr.constsResolve, Bool.and_eq_true, and_true]
                  refine appBVarsDown_constsResolve _ ?_
                  cases e.aux with
                  | false => exact majorParams_constsResolve _ _ hk_cr
                  | true => exact specParamsLifted_constsResolve _ hk_cr hsp_cr
            intro m hm'
            rcases List.mem_cons.mp hm' with rfl | hrest'
            · rw [constsResolve_liftLooseBVars_mr]; exact hmt_cr
            · exact ih (j + 1) restM (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest m hrest'
  have hihDoms : ∀ (rm : List Nat) (norm : List KExpr) (fop : List Nat)
      (motiveBase nFields minorSaved : Nat) (k0 : Nat) (ri : List Nat) (ihs : List KExpr),
      (∀ x ∈ norm, x.constsResolve env = true) →
      ihDoms rm norm fop motiveBase nFields minorSaved (elimLevel off) k0 ri = some ihs →
      ∀ x ∈ ihs, x.constsResolve env = true := by
    intro rm norm fop motiveBase nFields minorSaved k0 ri
    induction ri generalizing k0 with
    | nil =>
      intro ihs _ h x hx; simp only [ihDoms, Option.some.injEq] at h; subst h; cases hx
    | cons fi rest ih =>
      intro ihs hnorm h
      simp only [ihDoms] at h
      cases hnd : norm[fi]? with
      | none => rw [hnd] at h; cases h
      | some nd =>
        rw [hnd] at h; dsimp only at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨restIhs, hrest, rfl⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hnd_cr : nd.constsResolve env = true := hnorm nd (List.mem_of_getElem? hnd)
          have hdomL : (nd.liftLooseBVars (nFields - fi + k0) 0).constsResolve env = true := by
            rw [constsResolve_liftLooseBVars_mr]; exact hnd_cr
          obtain ⟨hfds, hinner⟩ := peelAll_constsResolve hdomL
          refine wrapForalls_constsResolve ?_ hfds
          simp only [Expr.constsResolve, Bool.and_eq_true]
          refine ⟨appSpine_constsResolve rfl fun a ha => ?_, appBVarsDown_constsResolve _ rfl⟩
          exact constsResolve_getAppArgs_mr hinner a (List.mem_of_mem_drop ha)
        · exact ih (k0 + 1) restIhs hnorm hrest x hx'
  have hminDoms : ∀ (fop : List Nat) (nMot motiveBase selfMemIdx : Nat) (e : FlatEntry) (indD : IndData)
      (cs : List Nat) (prev : Nat) (ms_out : List KExpr),
      e ∈ flat → V.ind e.addr = some (some indD) →
      minorDoms V f flat fop e.aux e.params e.levels nP nMot motiveBase selfMemIdx indD.blk indD.idx
        (elimLevel off) prev cs = some ms_out →
      ∀ m ∈ ms_out, m.constsResolve env = true := by
    intro fop nMot motiveBase selfMemIdx e indD cs
    induction cs with
    | nil =>
      intro _ ms_out _ _ h m hm; simp only [minorDoms, Option.some.injEq] at h; subst h; cases hm
    | cons c rest ih =>
      intro prev ms_out he hi h
      simp only [minorDoms] at h
      obtain ⟨_, hsp_cr, hind_cr⟩ := hflat_cr e he
      obtain ⟨_, hct_cr⟩ := hind_cr indD hi
      cases hct : V.ctor indD.blk indD.idx c with
      | none => rw [hct] at h; cases h
      | some cp =>
        rw [hct] at h; dsimp only at h
        obtain ⟨hck_cr, hcty_cr⟩ := hct_cr c cp.1 cp.2 hct
        cases hma : minorAt V f flat fop (V.key (V.ctorAddr indD.blk indD.idx c)) cp.1 cp.2
            e.aux e.params e.levels nP nMot prev motiveBase selfMemIdx (elimLevel off) with
        | none => rw [hma] at h; cases h
        | some m0 =>
          rw [hma] at h; dsimp only at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨restM, hrest, rfl⟩ := h
          have hm0_cr : m0.constsResolve env = true := by
            unfold minorAt at hma
            dsimp only at hma
            cases hp : peelCtorParams V f nP 0 e.aux e.params cp.2 0 (exprInstLevels e.levels cp.1) with
            | none => rw [hp] at hma; cases hma
            | some after =>
              rw [hp] at hma; dsimp only at hma
              have hafter := peelCtorParams_constsResolve hUnf hsp_cr
                (by rw [constsResolve_exprInstLevels_mr]; exact hcty_cr) hp
              cases hfc : fieldsClassify V f flat 0 0 after with
              | none => rw [hfc] at hma; cases hma
              | some res =>
                rw [hfc] at hma; dsimp only at hma
                rcases res with ⟨pfDoms, ri, rm, pfRet, pfNorm⟩
                obtain ⟨hpfd_cr, hpfr_cr, hpfn_cr⟩ := fieldsClassify_constsResolve hUnf hafter hfc
                cases hih : ihDoms rm (liftIndices pfNorm (nMot + prev)) fop motiveBase pfDoms.length
                    (nP + nMot + prev) (elimLevel off) 0 ri with
                | none => rw [hih] at hma; cases hma
                | some ihs =>
                  rw [hih] at hma; simp only [Option.some.injEq] at hma; subst hma
                  refine wrapForalls_constsResolve
                    (wrapForalls_constsResolve ?_
                      (hihDoms rm _ fop motiveBase pfDoms.length (nP + nMot + prev) 0 ri ihs
                        (liftIndices_constsResolve _ hpfn_cr) hih))
                    (liftIndices_constsResolve _ hpfd_cr)
                  simp only [Expr.constsResolve, Bool.and_eq_true]
                  refine ⟨appSpine_constsResolve rfl fun a ha => ?_,
                    fieldBVars_constsResolve _ _ (ctorAppParams_constsResolve hck_cr hsp_cr)⟩
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
                  rw [constsResolve_liftLooseBVars_mr]
                  exact constsResolve_getAppArgs_mr
                    (by rw [constsResolve_liftLooseBVars_mr]; exact hpfr_cr) x
                    (List.mem_of_mem_drop hx)
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hm0_cr
          · exact ih (prev + 1) restM he hi hrest m hm'
  have hallMin : ∀ (fop : List Nat) (nMot motiveBase : Nat) (es : List FlatEntry) (prev pos : Nat)
      (ms_out : List KExpr),
      (∀ e ∈ es, e ∈ flat) →
      allMinors V f flat fop nP nMot motiveBase (elimLevel off) es prev pos = some ms_out →
      ∀ m ∈ ms_out, m.constsResolve env = true := by
    intro fop nMot motiveBase es
    induction es with
    | nil =>
      intro _ _ ms_out _ h m hm; simp only [allMinors, Option.some.injEq] at h; subst h; cases hm
    | cons e rest ih =>
      intro prev pos ms_out hsub h
      simp only [allMinors] at h
      cases hi : V.ind e.addr with
      | none => rw [hi] at h; cases h
      | some opt =>
        rw [hi] at h
        cases opt with
        | none => cases h
        | some indD =>
          dsimp only at h
          cases hmd : minorDoms V f flat fop e.aux e.params e.levels nP nMot motiveBase pos
              indD.blk indD.idx (elimLevel off) prev (List.range indD.nctors) with
          | none => rw [hmd] at h; cases h
          | some ms =>
            rw [hmd] at h; dsimp only at h
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨restM, hrest, rfl⟩ := h
            intro m hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hminDoms fop nMot motiveBase pos e indD (List.range indD.nctors) prev ms
                (hsub e (List.mem_cons_self ..)) hi hmd m h1
            · exact ih (prev + ms.length) (pos + 1) restM
                (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest m h2
  unfold recTypeAt at hRty
  cases he0 : flat[0]? with
  | none => rw [he0] at hRty; cases hRty
  | some e0 =>
    cases hek : flat[k]? with
    | none => rw [he0, hek] at hRty; cases hRty
    | some ek =>
      rw [he0, hek] at hRty; dsimp only at hRty
      cases hprim : V.ind e0.addr with
      | none => rw [hprim] at hRty; cases hRty
      | some opt0 =>
        cases opt0 with
        | none => rw [hprim] at hRty; cases hRty
        | some prim =>
          cases hself : V.ind ek.addr with
          | none => rw [hprim, hself] at hRty; cases hRty
          | some optk =>
            cases optk with
            | none => rw [hprim, hself] at hRty; cases hRty
            | some selfD =>
              rw [hprim, hself] at hRty; dsimp only at hRty
              obtain ⟨_, _, hprim_cr⟩ := hflat_cr e0 (List.mem_of_getElem? he0)
              obtain ⟨hprim_ty, _⟩ := hprim_cr prim hprim
              obtain ⟨hk_cr, hsp_cr, hself_cr⟩ := hflat_cr ek (List.mem_of_getElem? hek)
              obtain ⟨hself_ty, _⟩ := hself_cr selfD hself
              cases hcolP : collectDoms V f nP
                  (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
              | none => rw [hcolP] at hRty; cases hRty
              | some pP =>
                rw [hcolP] at hRty; dsimp only at hRty
                obtain ⟨hpP_cr, -⟩ := collectDoms_constsResolve hUnf f
                  (by rw [constsResolve_exprInstLevels_mr]; exact hprim_ty) hcolP
                cases hmot : allMotives V f (elimLevel off) nP flat 0 with
                | none => rw [hmot] at hRty; cases hRty
                | some motDoms =>
                  cases hfop : flatOwnParams V flat with
                  | none => rw [hmot, hfop] at hRty; cases hRty
                  | some fop =>
                    rw [hmot, hfop] at hRty; dsimp only at hRty
                    cases hmin : allMinors V f flat fop nP flat.length nP (elimLevel off) flat 0 0 with
                    | none => rw [hmin] at hRty; cases hRty
                    | some minDoms =>
                      rw [hmin] at hRty; dsimp only at hRty
                      cases hpS : peelMotiveParams nP ek.aux ek.params selfD.np 0
                          (exprInstLevels ek.levels selfD.ty) with
                      | none => rw [hpS] at hRty; cases hRty
                      | some selfAfter =>
                        rw [hpS] at hRty; dsimp only at hRty
                        have hselfAfter := peelMotiveParams_constsResolve hsp_cr
                          (by rw [constsResolve_exprInstLevels_mr]; exact hself_ty) hpS
                        cases hcolI : collectDoms V f selfD.ni selfAfter with
                        | none => rw [hcolI] at hRty; cases hRty
                        | some pI =>
                          rw [hcolI] at hRty; simp only [Option.some.injEq] at hRty; subst hRty
                          obtain ⟨hpI_cr, -⟩ := collectDoms_constsResolve hUnf f hselfAfter hcolI
                          refine wrapForalls_constsResolve
                            (wrapForalls_constsResolve
                              (wrapForalls_constsResolve
                                (wrapForalls_constsResolve ?_
                                  (liftIndices_constsResolve _ hpI_cr))
                                (hallMin fop flat.length nP flat 0 0 minDoms (fun _ hx => hx) hmin))
                              (hallMot flat 0 motDoms (fun _ hx => hx) hmot))
                            hpP_cr
                          simp only [Expr.constsResolve, Bool.and_eq_true, Bool.and_true]
                          refine ⟨appBVarsDown_constsResolve _ ?_, conclIndices_constsResolve _ rfl⟩
                          cases ek.aux with
                          | false => exact appBVarsDec_constsResolve _ _ hk_cr
                          | true => exact specParamsLifted_constsResolve _ hk_cr hsp_cr

theorem ruleBody_constsResolve {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true)
    {f minorIdx nP nMot nMin nOwn : Nat} {flat : List FlatEntry} {fop : List Nat}
    {peers : List _root_.Address} {cty cb_r : KExpr} {us recLvls : List Level}
    {aux : Bool} {sp : List KExpr} {elim : Level}
    (hpeers_cr : ∀ p ∈ peers, (env.find? (V.key p)).isSome = true)
    (hsp_cr : ∀ s ∈ sp, s.constsResolve env = true)
    (hcty_cr : cty.constsResolve env = true)
    (hbody : ruleBody V f flat fop peers cty minorIdx nP nMot nMin nOwn us recLvls aux sp elim =
      some cb_r) :
    cb_r.constsResolve env = true := by
  have happly : ∀ (rm : List Nat) (norm : List KExpr) (nFields : Nat)
      (hd : KExpr) (k : Nat) (ri : List Nat) (res : KExpr),
      (∀ x ∈ norm, x.constsResolve env = true) →
      hd.constsResolve env = true →
      applyIhs V rm norm peers fop nP nMot nMin nFields recLvls elim hd k ri = some res →
      res.constsResolve env = true := by
    intro rm norm nFields hd k ri
    induction ri generalizing hd k with
    | nil => intro res _ hhd h; simp only [applyIhs, Option.some.injEq] at h; subst h; exact hhd
    | cons fi rest ih =>
      intro res hnorm hhd h
      simp only [applyIhs] at h
      cases hp : peers[(rm[k]?).getD 0]? with
      | none => rw [hp] at h; cases h
      | some target =>
        cases hnd : norm[fi]? with
        | none => rw [hp, hnd] at h; cases h
        | some dom =>
          rw [hp, hnd] at h; dsimp only at h
          have hdom_cr : ((dom.liftLooseBVars (nFields - fi) 0).liftLooseBVars (nMot + nMin) nFields).constsResolve env = true := by
            rw [constsResolve_liftLooseBVars_mr, constsResolve_liftLooseBVars_mr]
            exact hnorm dom (List.mem_of_getElem? hnd)
          obtain ⟨hfds, hinner⟩ := peelAll_constsResolve hdom_cr
          refine ih _ (k + 1) res hnorm ?_ h
          simp only [Expr.constsResolve, Bool.and_eq_true]
          refine ⟨hhd, wrapLams_constsResolve ?_ hfds⟩
          simp only [Expr.constsResolve, Bool.and_eq_true]
          refine ⟨appSpine_constsResolve
            (appBVarsDec_constsResolve _ _ (appBVarsDec_constsResolve _ _ (appBVarsDec_constsResolve _ _
              (hpeers_cr target (List.mem_of_getElem? hp)))))
            (fun a ha => constsResolve_getAppArgs_mr hinner a (List.mem_of_mem_drop ha)),
            appBVarsDown_constsResolve _ rfl⟩
  unfold ruleBody at hbody
  dsimp only at hbody
  cases hp : peelForalls nOwn (exprInstLevels us cty) with
  | none => rw [hp] at hbody; cases hbody
  | some raw =>
    rw [hp] at hbody; dsimp only at hbody
    cases hpc : peelCtorParams V f nOwn 0 aux sp nOwn 0 (exprInstLevels us cty) with
    | none => rw [hpc] at hbody; cases hbody
    | some after =>
      rw [hpc] at hbody; dsimp only at hbody
      have hafter := peelCtorParams_constsResolve hUnf hsp_cr
        (by rw [constsResolve_exprInstLevels_mr]; exact hcty_cr) hpc
      cases hfc : fieldsClassify V f flat 0 0 after with
      | none => rw [hfc] at hbody; cases hbody
      | some res =>
        rw [hfc] at hbody; dsimp only at hbody
        rcases res with ⟨pfDoms, ri, rm, pfRet, pfNorm⟩
        obtain ⟨-, -, hpfn_cr⟩ := fieldsClassify_constsResolve hUnf hafter hfc
        split at hbody
        · exact happly rm pfNorm (peelAll raw).1.length _ 0 ri cb_r hpfn_cr
            (fieldBVars_constsResolve _ _ rfl) hbody
        · cases hbody

theorem ruleGenPos_constsResolve {env : Env .anon} {Rty cb_r gen : KExpr}
    {nP nMot nMin minor nf : Nat} {elim : Level}
    (hRty : Rty.constsResolve env = true)
    (hcb : cb_r.constsResolve env = true)
    (hgen : ruleGenPos Rty nP nMot nMin minor nf elim cb_r = some gen) :
    gen.constsResolve env = true := by
  have hpeel : ∀ (k : Nat) {e r : KExpr}, e.constsResolve env = true → peelForalls k e = some r →
      r.constsResolve env = true := by
    intro k
    induction k with
    | zero => intro e r he h; simp only [peelForalls, Option.some.injEq] at h; exact h ▸ he
    | succ k ih =>
      intro e r he h
      cases e with
      | forallE _ b _ => exact ih (Bool.and_eq_true _ _ |>.mp he).2 h
      | _ => simp [peelForalls] at h
  have hwrap : ∀ (k : Nat) {ty body res : KExpr},
      ty.constsResolve env = true → body.constsResolve env = true →
      wrapLamsAlong elim k ty body = some res → res.constsResolve env = true := by
    intro k
    induction k with
    | zero => intro _ body res _ hb h; simp only [wrapLamsAlong, Option.some.injEq] at h; exact h ▸ hb
    | succ k ih =>
      intro ty body res hty hb h
      cases ty with
      | forallE d b _ =>
        simp only [Expr.constsResolve, Bool.and_eq_true] at hty
        simp only [wrapLamsAlong, Option.map_eq_some_iff] at h
        obtain ⟨inner, hi, rfl⟩ := h
        simp only [Expr.constsResolve, Bool.and_eq_true]
        exact ⟨hty.1, ih hty.2 hb hi⟩
      | _ => simp [wrapLamsAlong] at h
  unfold ruleGenPos at hgen
  simp only [Bind.bind, Option.bind_eq_some_iff] at hgen
  obtain ⟨rest, hp, hgen2⟩ := hgen
  have hrest := hpeel _ hRty hp
  cases rest with
  | forallE mdom _ _ =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hrest
    simp only [Option.bind_eq_some_iff] at hgen2
    obtain ⟨inner, hi, hgen3⟩ := hgen2
    have hinner := hwrap nf (by rw [constsResolve_liftLooseBVars_mr]; exact hrest.1) hcb hi
    exact hwrap (nP + nMot + nMin) hRty hinner hgen3
  | _ => cases hgen2

/-! ## Section 4: Elimination-offset, canonical reader, and header-let extractions -/

private theorem rcRep_without_axioms {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {xrc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hrc : RCRep t lim h xrc)
    (ev : ObsFn W "KernelRoles::role_ctx_without_axioms" [xrc] h r h' cs) :
    RCRep t lim h' r := by
  obtain ⟨tbl, ax, node, hld, hcases, htbl⟩ := hrc
  have hload_snoc : ∀ nd : SourceValue F,
      nd.type = .enum rcEnum →
      loadValue (h ++ [nd]) (.ptr (.enum rcEnum) h.length) = .ok nd := fun nd hty => by
    rw [← hty]; exact Ingress.loadValue_snoc h nd
  rcases hcases with ⟨n, rfl, hn, rfl⟩ | ⟨rfl, rfl⟩
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Mk_Nil _ _ _ hr hh _ =>
      subst hr hh; exact ⟨tbl, ax, _, hld, Or.inl ⟨n, rfl, hn, rfl⟩, htbl⟩
    | .Mk_Node x_tbl x_lim _ _ _ _ _ ld hr hh _ =>
      have heq := Except.ok.inj (hld.symm.trans ld)
      injection heq with _ _ hargs
      injection hargs with h1 hargs; injection hargs with h2 _
      subst h1 h2 hr hh
      refine ⟨tbl, .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" [], _,
        hload_snoc _ (by simp [rcEnum]), Or.inl ⟨n, rfl, hn, rfl⟩,
        TableRep.mono (Heap.Extends.snoc h _) htbl⟩
    | .Assumed_Nil _ ld .. | .Assumed_Node _ _ _ _ _ _ ld ..
    | .MkEval _ _ _ _ ld .. | .AssumedEval _ _ _ ld .. =>
      have heq := Except.ok.inj (hld.symm.trans ld)
      injection heq with _ htag _; exact absurd htag (by decide)
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Assumed_Nil _ _ hr hh _ =>
      subst hr hh; exact ⟨tbl, ax, _, hld, Or.inr ⟨rfl, rfl⟩, htbl⟩
    | .Assumed_Node x_tbl _ _ _ _ _ ld hr hh _ =>
      have heq := Except.ok.inj (hld.symm.trans ld)
      injection heq with _ _ hargs; injection hargs with h1 _
      subst h1 hr hh
      refine ⟨tbl, .construct Obs.Names.«RBTreeMap::RBTreeMap<Field>» "Nil" [], _,
        hload_snoc _ (by simp [rcEnum]), Or.inr ⟨rfl, rfl⟩,
        TableRep.mono (Heap.Extends.snoc h _) htbl⟩
    | .Mk_Nil _ _ ld .. | .Mk_Node _ _ _ _ _ _ _ ld ..
    | .MkEval _ _ _ _ ld .. | .AssumedEval _ _ _ ld .. =>
      have heq := Except.ok.inj (hld.symm.trans ld)
      injection heq with _ htag _; exact absurd htag (by decide)

/-- When `check_modeled_block_info` returns `off = 1` on a certified modeled block `B`, the
block's result sort `cert.resSort` is never zero (`∀ φ, Level.eval φ cert.resSort ≠ 0`). -/
theorem off_one_implies_resSort_ne_zero {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ Ec : Ixon.Env} {env : Env .anon} {B : _root_.Address} {lim : Option Nat}
    {cb : Ixon.Constant} {msB : Array Ixon.MutConst} {np bnl off : Nat}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts msB)
    (hef : CoreEnvFacts ⟨Ec, env, t, lim⟩)
    (hlf : ScopedLoadFacts (Ctx.stored ⟨Ec, env, t, lim⟩))
    (hgood : CoreGood (Ctx.stored ⟨Ec, env, t, lim⟩) calls)
    (hind_pos : ∀ {k : KKey} {cv : ConstantVal .anon} {caps : IndCaps .anon},
      env.find? k = some (.indInfo cv caps) → cv.levelParams = List.range cv.levelParams.length)
    (cert : ModeledBlockCertData t Ec env B msB)
    (hcbi : ∃ (h_cbi h_cbi' : Heap F) (xrc_cbi xb_cbi x_ta_cbi : SourceValue F)
        (bB_cbi : Bytes.Address) (cs_cbi : List (Call F)),
      (∀ cl ∈ cs_cbi, cl ∈ calls) ∧
      RCRep t lim h_cbi xrc_cbi ∧
      Bytes.RepAddressRef addrTy h_cbi bB_cbi xb_cbi ∧
      ixAddr bB_cbi = B ∧
      ObsFn W "KernelModeled::check_modeled_block_info" [xrc_cbi, xb_cbi] h_cbi
        (.tuple [x_ta_cbi, .field (np : F), .field (bnl : F), .field (off : F)]) h_cbi' cs_cbi)
    (hoff1 : off = 1) :
    ∀ φ : LevelParam → Nat, Level.eval φ cert.resSort ≠ 0 := by
  obtain ⟨h_cbi, h_cbi', xrc_cbi, xb_cbi, x_ta_cbi, bB_cbi, cs_cbi,
    hsub_cbi, hrc_cbi, hbB_cbi, hB_eq, ev_cbi⟩ := hcbi
  subst hoff1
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
    injection hlist with _ hlist
    injection hlist with huo _
    have hsub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs_cbi) → ∀ cl ∈ cs', cl ∈ calls :=
      fun hs cl hcl => hsub_cbi cl (hs cl hcl)
    have hsub_ld : ∀ cl ∈ cs_ld, cl ∈ calls := hsub fun cl hcl => by rw [hc]; simp [hcl]
    have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := hsub fun cl hcl => by rw [hc]; simp [hcl]
    have hsub_gsl : ∀ cl ∈ cs_lvl0, cl ∈ calls := hsub fun cl hcl => by rw [hc]; simp [hcl]
    have hrc_adv : RCRep t lim m_rc v_adv := rcRep_without_axioms hrc_cbi ev_rc
    obtain ⟨cb', msB', hbl, hrep⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ addrTy ev_rc.heap_extends hbB_cbi) ev_ld
    obtain ⟨hcbE', hmuts'⟩ := (hbl.mono hsub_ld).stored hH
    rw [hB_eq] at hcbE'
    have hcb_eq : cb' = cb := Option.some.inj (hcbE'.symm.trans hcb); subst cb'
    have hms_eq : msB' = msB := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hms); subst msB'
    obtain ⟨ind₀, hms0, -, -, -⟩ := cert.ms_indc 0 cert.ms_pos
    have ext_ld_np : Heap.Extends m_ld m_np :=
      ev_len.heap_extends.trans (ev_ic.heap_extends.trans
        (ev_sf.heap_extends.trans ev_np.heap_extends))
    have hmem_np : Core.Specs.Callees.MembersRep m_np msB.toList x_members :=
      Route.membersRep_of_repMutConstList (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ext_ld_np hrep)
    have hbB_np : Bytes.RepAddressRef addrTy m_np bB_cbi xb_cbi :=
      Bytes.repAddressRef_heapMono₂ addrTy (ev_rc.heap_extends.trans (ev_ld.heap_extends.trans ext_ld_np)) hbB_cbi
    obtain ⟨_, as_t, has_t, hmap⟩ := Ingress.build_recur_addrs_spec hmem_np hbB_np ev_bra
    have has_t_nr := Aiur.Library.List.repList_heapMono₂ addrListEnum
      (Bytes.repAddressRef_heapMono₂ addrTy) ev_nr.heap_extends has_t
    obtain ⟨t0, trest, ht0_cons, rt0, -⟩ := Lib.rep_cons_of_load has_t_nr ld_ta
    have ht0_addr : ixAddr t0 = Core.iprjAddr B 0 := by
      have hm0 := congrArg (fun l => l[0]?) hmap
      simp only [List.getElem?_map, ht0_cons, List.getElem?_cons_zero, Option.map_some,
        List.getElem?_mapIdx, Array.getElem?_toList, hms0, Option.some.injEq] at hm0
      rw [hm0, hB_eq]
      exact (LoadedReads.memberAddr_eq_projAddr B 0 (.indc ind₀)).symm.trans
        (LoadedReads.memberAddr_indc B 0 ind₀)
    obtain ⟨cv0, caps0, bs0, s0, inst0, hf0, -, hstrip0, hs0_eq, -, -⟩ := cert.member_syn 0 cert.ms_pos
    let cS : ScopedCtx := Ctx.stored ⟨Ec, env, t, lim⟩
    have hκ0 : cS.κ (ixAddr t0) = Core.keyOf t (Core.iprjAddr B 0) := by
      rw [ht0_addr]
      exact Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) hf0
    have hres0 : cS.κ (ixAddr t0) ≠ unresolvedKey := by rw [hκ0]; exact Resolved.ne
    obtain ⟨ci0, hci0_find, hci0_rep⟩ := hlf.getCI x_t0 p_ci m_nr m_ci cs_ci t0 ev_ci trivial hres0
      (hgood.sub hsub_ci) rt0
    rw [hκ0] at hci0_find
    have hci0_eq : ci0 = .indInfo cv0 caps0 := Option.some.inj (hci0_find.symm.trans hf0)
    subst hci0_eq
    obtain ⟨v_ci0, hld_ci0, hrep_ci0⟩ := hci0_rep
    have hciRep_ind : ∀ {v : SourceValue F} {nl ty np ni nc u blk idx : SourceValue F},
        CIRep cS.κ m_ci v (.indInfo cv0 caps0) →
        v = .construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx] →
        ValRep cS.κ m_ci nl ty cv0 ∧
        ∃ nP0 nI0 nC0 : Nat, np = .field (nP0 : F) ∧ ni = .field (nI0 : F) ∧ nc = .field (nC0 : F) := by
      intro v nl ty np ni nc u blk idx hr hveq
      cases hr with
      | induct hv hcounts _ =>
        injection hveq with _ _ hargs
        injection hargs with h1 hargs; injection hargs with h2 hargs
        injection hargs with h3 hargs; injection hargs with h4 hargs
        injection hargs with h5 _
        subst h1 h2 h3 h4 h5
        obtain ⟨nP0, nI0, nC0, hnp0, hni0, hnc0, -⟩ := hcounts
        exact ⟨hv, nP0, nI0, nC0, hnp0, hni0, hnc0⟩
      | quot _ _ => injection hveq with _ htag _; exact absurd htag (by decide)
    have hv_eq := Except.ok.inj (hld_ci0.symm.trans ld_ci)
    obtain ⟨hval0, nP0, nI0, _, hnp0_f, hni0_f, _⟩ := hciRep_ind hrep_ci0 hv_eq
    have hty0_tm : TmC cS.κ m_ci (Core.posOf cv0.levelParams cv0.type) x_ty0 := hval0.2.2.2
    have hlps0 : cv0.levelParams = List.range cv0.levelParams.length := hind_pos hf0
    have hpos0 : Core.posOf cv0.levelParams cv0.type = cv0.type := by
      rw [hlps0]; exact Decl.posOf_range cv0.levelParams.length cv0.type
    rw [hpos0] at hty0_tm
    have ext_ci_op : Heap.Extends m_ci m_op := by rw [hm_op]; exact Heap.Extends.snoc _ _
    have ext_rc_op : Heap.Extends m_rc m_op :=
      ev_ld.heap_extends.trans (ext_ld_np.trans
        (ev_bra.heap_extends.trans (ev_nr.heap_extends.trans
          (ev_ci.heap_extends.trans ext_ci_op))))
    have hrc_op : RCRep cS.t cS.lim m_op v_adv := hrc_adv.mono ext_rc_op
    have hty_nil_op : TypesRep cS.κ (fun _ => .sort .zero) m_op 0
        (.ptr (.enum kexprListEnum) m_ci.length) := by
      rw [hm_op]; exact typesRep_alloc_nil cS.κ (fun _ => .sort .zero) m_ci
    have hty0_op : Tm cS.κ 0 (fun _ => .sort .zero) m_op 0 cv0.type x_ty0 :=
      (hty0_tm 0 (fun _ => .sort .zero)).mono ext_ci_op
    rw [hnp0_f, hni0_f] at op_sum
    simp only [evalBinOp, Except.ok.injEq] at op_sum
    let fsum : F := (nP0 : F) + (nI0 : F)
    let n_walk : Nat := ZMod.val fsum
    have hv_sum : v_sum = .field (n_walk : F) := by
      rw [← op_sum]; exact congrArg Value.field (ZMod.natCast_zmod_val fsum).symm
    have hwalk_lt : n_walk < 18446744069414584321 := ZMod.val_lt fsum
    have ev_gsl' : ObsFn W "KernelCheck::get_result_sort_level"
        [v_adv, x_ty0, .field (n_walk : F), .ptr (.enum kexprListEnum) m_ci.length]
        m_op v_lvl0 m_lvl0 cs_lvl0 := hv_sum ▸ ev_gsl
    have hwalk_eq : cert.nP + cert.nIdxs.getD 0 0 = n_walk :=
      Decl.get_result_sort_level_tele_len n_walk hwalk_lt hrc_op hty_nil_op
        (ghostScoped_zero _) hef hlf (hgood.sub hsub_gsl) hty0_op ev_gsl'
        (cert.nP + cert.nIdxs.getD 0 0) bs0 s0 hstrip0
    obtain ⟨ℓ, hℓ, htele⟩ := Decl.get_result_sort_level_staged_bounded_spec n_walk hwalk_lt
      hrc_op hty_nil_op (ghostScoped_zero _) hef hlf (hgood.sub hsub_gsl) hty0_op ev_gsl'
    have hs0_ℓ : LvEq s0 ℓ := htele bs0 s0 (hwalk_eq ▸ hstrip0)
    obtain ⟨hr_lnz, -⟩ := Levels.levelIsNotZero_step ev_lnz v_lvl0 rfl ℓ hℓ
    have hnz_bool : ℓ.isNeverZero = true := by
      have h1 := Value.field.inj (huo.trans hr_lnz)
      cases hnz : ℓ.isNeverZero with
      | true => rfl
      | false =>
        rw [hnz] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at h1
        exact absurd h1 one_ne_zero
    intro φ
    rw [← hs0_eq φ, hs0_ℓ φ]
    exact (Decl.isNeverZero_iff_eval_ne_zero ℓ).mp hnz_bool φ

/-! ### Canonical reader under `recParam ps` & `canonRules` -/

private theorem ingress_invPosLevel_eq_decl (ps : List LevelParam) :
    ∀ l : Level, Ingress.invPosLevel ps l = Decl.invPosLevel ps l
  | .zero => rfl
  | .succ u => congrArg Level.succ (ingress_invPosLevel_eq_decl ps u)
  | .max a b => congrArg₂ Level.max (ingress_invPosLevel_eq_decl ps a) (ingress_invPosLevel_eq_decl ps b)
  | .imax a b => congrArg₂ Level.imax (ingress_invPosLevel_eq_decl ps a) (ingress_invPosLevel_eq_decl ps b)
  | .param i => by
    unfold Ingress.invPosLevel Decl.invPosLevel
    split
    · rename_i hi
      have hg := InferAux.getElem?_eq_subst_go_range (us := ps.map .param) (by simpa using hi)
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.length_map] at hg
      exact Option.some.inj hg
    · rename_i hni
      have hge : ps.length ≤ i := Nat.le_of_not_lt hni
      have hgo : ∀ (k : Nat) (us : List Level), k + us.length ≤ i →
          Level.subst.go ((List.range us.length).map (· + k)) us i = .param i := by
        intro k us
        induction us generalizing k with
        | nil => intro _; rfl
        | cons u rest ih =>
          intro hle
          simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at hle ⊢
          have hne : 0 + k ≠ i := by omega
          simp only [Level.subst.go, hne, ↓reduceIte]
          have hshift : List.map ((fun x => x + k) ∘ Nat.succ) (List.range rest.length) =
              List.map (· + (k + 1)) (List.range rest.length) := by
            apply List.map_congr_left; intro x _; simp [Nat.add_assoc, Nat.add_comm 1 k]
          rw [hshift]
          exact ih (k + 1) (by omega)
      have h0 := hgo 0 (ps.map .param) (by simpa using hge)
      simpa [Level.subst] using h0.symm

private theorem ingress_invPosLevel_range (n : Nat) :
    ∀ l : Level, Ingress.invPosLevel (List.range n) l = l
  | .zero => rfl
  | .succ u => congrArg Level.succ (ingress_invPosLevel_range n u)
  | .max a b => congrArg₂ Level.max (ingress_invPosLevel_range n a) (ingress_invPosLevel_range n b)
  | .imax a b => congrArg₂ Level.imax (ingress_invPosLevel_range n a) (ingress_invPosLevel_range n b)
  | .param i => by
    unfold Ingress.invPosLevel
    split
    · rename_i hi; simp [List.getElem_range]
    · rfl

private theorem instantiateLevelParams_liftLooseBVars_mr (ks : List LevelParam) (us : List KLevel)
    (n : Nat) : ∀ (e : KExpr) (c : Nat),
      (e.liftLooseBVars n c).instantiateLevelParams ks us =
        (e.instantiateLevelParams ks us).liftLooseBVars n c
  | .bvar _, _ => by simp only [Expr.liftLooseBVars, Expr.instantiateLevelParams]; split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      instantiateLevelParams_liftLooseBVars_mr ks us n f c,
      instantiateLevelParams_liftLooseBVars_mr ks us n a c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      instantiateLevelParams_liftLooseBVars_mr ks us n t c,
      instantiateLevelParams_liftLooseBVars_mr ks us n b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      instantiateLevelParams_liftLooseBVars_mr ks us n t c,
      instantiateLevelParams_liftLooseBVars_mr ks us n v c,
      instantiateLevelParams_liftLooseBVars_mr ks us n b (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      instantiateLevelParams_liftLooseBVars_mr ks us n e c]

private theorem instantiateLevelParams_instantiate1Lift_mr (ks : List LevelParam) (us : List KLevel)
    (v : KExpr) : ∀ (b : KExpr) (j : Nat),
      (b.instantiate1Lift v j).instantiateLevelParams ks us =
        (b.instantiateLevelParams ks us).instantiate1Lift (v.instantiateLevelParams ks us) j
  | .bvar _, _ => by
    simp only [Expr.instantiate1Lift, Expr.instantiateLevelParams]
    split
    · exact instantiateLevelParams_liftLooseBVars_mr ks us _ v 0
    · split <;> rfl
  | .fvar _ t, j => by simp [Expr.instantiate1Lift, Expr.instantiateLevelParams]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, j => by
    simp [Expr.instantiate1Lift, Expr.instantiateLevelParams,
      instantiateLevelParams_instantiate1Lift_mr ks us v f j,
      instantiateLevelParams_instantiate1Lift_mr ks us v a j]
  | .lam t b _, j | .forallE t b _, j => by
    simp [Expr.instantiate1Lift, Expr.instantiateLevelParams,
      instantiateLevelParams_instantiate1Lift_mr ks us v t j,
      instantiateLevelParams_instantiate1Lift_mr ks us v b (j + 1)]
  | .letE t val b _, j => by
    simp [Expr.instantiate1Lift, Expr.instantiateLevelParams,
      instantiateLevelParams_instantiate1Lift_mr ks us v t j,
      instantiateLevelParams_instantiate1Lift_mr ks us v val j,
      instantiateLevelParams_instantiate1Lift_mr ks us v b (j + 1)]
  | .proj _ _ e, j => by
    simp [Expr.instantiate1Lift, Expr.instantiateLevelParams,
      instantiateLevelParams_instantiate1Lift_mr ks us v e j]

private theorem applyBinderTrace_invPosOf (ps : List LevelParam) :
    ∀ (E₀ : KExpr) (plan : List Level) (res : KExpr) (rem : List Level),
      Ingress.applyBinderTrace (fun l => Core.bmeta (Ingress.invPosLevel (List.range ps.length) l)) E₀ plan =
        some (res, rem) →
      Ingress.applyBinderTrace (fun l => Core.bmeta (Ingress.invPosLevel ps l)) (invPosOf ps E₀) plan =
        some (invPosOf ps res, rem) := by
  intro E₀
  induction E₀ with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro plan res rem h
    simp only [Ingress.applyBinderTrace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | fvar idx ty ih =>
    intro plan res rem h
    simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨t', r'⟩, h1, rfl, rfl⟩ := h
    exact ⟨⟨invPosOf ps t', r'⟩, ih plan t' r' h1, rfl, rfl⟩
  | app f a ihf iha =>
    intro plan res rem h
    simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨f', r1⟩, h1, ⟨a', r2⟩, h2, rfl, rfl⟩ := h
    exact ⟨⟨invPosOf ps f', r1⟩, ihf plan f' r1 h1, ⟨invPosOf ps a', r2⟩, iha r1 a' r2 h2, rfl, rfl⟩
  | lam d b m ihd ihb =>
    intro plan res rem h
    cases plan with
    | nil => simp [Ingress.applyBinderTrace] at h
    | cons lv rest =>
      simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨d', r1⟩, h1, ⟨b', r2⟩, h2, rfl, rfl⟩ := h
      refine ⟨⟨invPosOf ps d', r1⟩, ihd rest d' r1 h1, ⟨invPosOf ps b', r2⟩, ihb r1 b' r2 h2, ?_, rfl⟩
      simp only [invPosOf, Expr.instantiateLevelParams, Expr.lam.injEq, true_and]
      rw [ingress_invPosLevel_range, ingress_invPosLevel_eq_decl]
      exact (Decl.invPosOf_bmeta ps lv).symm
  | forallE d b m ihd ihb =>
    intro plan res rem h
    cases plan with
    | nil => simp [Ingress.applyBinderTrace] at h
    | cons lv rest =>
      simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨d', r1⟩, h1, ⟨b', r2⟩, h2, rfl, rfl⟩ := h
      refine ⟨⟨invPosOf ps d', r1⟩, ihd rest d' r1 h1, ⟨invPosOf ps b', r2⟩, ihb r1 b' r2 h2, ?_, rfl⟩
      simp only [invPosOf, Expr.instantiateLevelParams, Expr.forallE.injEq, true_and]
      rw [ingress_invPosLevel_range, ingress_invPosLevel_eq_decl]
      exact (Decl.invPosOf_bmeta ps lv).symm
  | letE t v b _ iht ihv ihb =>
    intro plan res rem h
    simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨t', r1⟩, h1, ⟨v', r2⟩, h2, ⟨b', r3⟩, h3, rfl, rfl⟩ := h
    refine ⟨⟨invPosOf ps t', r1⟩, iht plan t' r1 h1, ⟨invPosOf ps v', r2⟩, ihv r1 v' r2 h2,
      ⟨invPosOf ps b', r3⟩, ihb r2 b' r3 h3, ?_, rfl⟩
    exact (instantiateLevelParams_instantiate1Lift_mr (List.range ps.length) (ps.map .param) v' b' 0).symm
  | proj s i e ihe =>
    intro plan res rem h
    simp only [invPosOf, Expr.instantiateLevelParams, Ingress.applyBinderTrace, bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨e', r1⟩, h1, rfl, rfl⟩ := h
    exact ⟨⟨invPosOf ps e', r1⟩, ihe plan e' r1 h1, rfl, rfl⟩

/-- Lift a positional `loadedAt` reading (at `List.range ps.length`) to a reading under
`recParam ps` and `LoadedReads.canonAnn src ps`, yielding `invPosOf ps w` and `Annotates`. -/
theorem loadedAt_to_recParam_canonAnn {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {ps : List LevelParam} {root : F} {e_ix : Ixon.Expr} {w : KExpr}
    (hperm : ps.Perm (List.range ps.length))
    (hld : loadedAt t blob src self ps.length root e_ix = some w)
    (hlbb : ∀ E₀, (exprReader t blob src id self).read e_ix = .ok E₀ →
      E₀.looseBVarsBounded 0 = true ∧ E₀.allLevelParamsDefined (List.range ps.length) = true) :
    ∃ ty₀ : KExpr,
      (exprReader t blob src (Ix.Kernel.Reader.recParam ps) self).read e_ix = .ok ty₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined ps = true ∧
      LoadedReads.canonAnn src ps root e_ix ty₀ = some (invPosOf ps w) ∧
      Annotates (invPosOf ps w) ty₀ := by
  unfold loadedAt at hld
  cases hr0 : (exprReader t blob src id self).read e_ix with
  | error _ => rw [hr0] at hld; cases hld
  | ok E₀ =>
    rw [hr0] at hld
    obtain ⟨hlbb0, hdef0⟩ := hlbb E₀ hr0
    have hmk := Typing.mk'_read_recParam hperm (readCtx t blob) src self e_ix
    change (exprReader t blob src id self).read e_ix =
      Typing.readPos ps ((exprReader t blob src (Ix.Kernel.Reader.recParam ps) self).read e_ix) at hmk
    rw [hr0] at hmk
    cases hrp : (exprReader t blob src (Ix.Kernel.Reader.recParam ps) self).read e_ix with
    | error _ => rw [hrp] at hmk; simp [Typing.readPos] at hmk
    | ok ty₀ =>
      rw [hrp] at hmk
      simp only [Typing.readPos, Functor.map, Except.map, Except.ok.injEq] at hmk
      have hty₀_eq : ty₀ = invPosOf ps E₀ := by
        rw [hmk]; exact (Decl.invPosOf_posOf hperm ty₀).symm
      obtain ⟨hlbb_p, hdef_p⟩ := Typing.read_recParam_scoped hperm hrp hr0 hlbb0 hdef0
      have hcan_p : LoadedReads.canonAnn src ps root e_ix ty₀ = some (invPosOf ps w) := by
        unfold LoadedReads.canonAnn at hld ⊢
        cases hplan : Ingress.binderRootPlan (LoadedReads.canonTree src.binders.toList)
            src.sharing.toList root e_ix with
        | none => rw [hplan] at hld; simp [Except.toOption] at hld
        | some plan =>
          rw [hplan] at hld
          simp only [Except.toOption, Option.bind_some, Option.map_eq_some_iff] at hld ⊢
          obtain ⟨⟨w', rem⟩, htr, hw'⟩ := hld
          subst hw'
          refine ⟨⟨invPosOf ps w', rem⟩, ?_, rfl⟩
          rw [hty₀_eq]
          exact applyBinderTrace_invPosOf ps E₀ plan w' rem htr
      exact ⟨ty₀, rfl, hlbb_p, hdef_p, hcan_p, canonAnn_annotates hcan_p⟩

/-- Lift per-rule `loadedAt` readings to `LoadedReads.canonRules` matching both
`ModeledRecMemberLoaded` and `RecReads`. -/
theorem canonRules_of_loadedAt {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {crb : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {ps : List LevelParam} {cParams : Nat}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ (base : F) (rus : List Ixon.RecursorRule) (rhss : List KExpr) (ctors : List KKey),
      rus.length = rhss.length →
      rus.length = ctors.length →
      (∀ (j : Nat) (ru : Ixon.RecursorRule) (rhs : KExpr),
        rus[j]? = some ru → rhss[j]? = some rhs →
        loadedAt t blob crb self ps.length (base + (j : F)) ru.rhs = some rhs ∧
        ∀ E₀, (exprReader t blob crb id self).read ru.rhs = .ok E₀ →
          E₀.looseBVarsBounded 0 = true ∧ E₀.allLevelParamsDefined (List.range ps.length) = true) →
      ∃ (rules₀ rls : List (RecRule .anon)),
        List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
          rl₀.nfields = ru.fields.toNat ∧
          (exprReader t blob crb (Ix.Kernel.Reader.recParam ps) self).read ru.rhs = .ok rl₀.rhs)
          rus rules₀ ∧
        List.Forall₂ (fun (ck : KKey) (rl₀ : RecRule .anon) => rl₀.ctor = ck) ctors rules₀ ∧
        (∀ rl ∈ rules₀, rl.rhs.looseBVarsBounded 0 = true ∧ rl.rhs.allLevelParamsDefined ps = true) ∧
        LoadedReads.canonRules crb ps false cParams base rus rules₀ = some rls ∧
        List.Forall₂ (fun (rl : RecRule .anon) (p : Ixon.RecursorRule × KExpr) =>
          rl.nfields = p.1.fields.toNat ∧ rl.rhs = invPosOf ps p.2)
          rls (rus.zip rhss) := by
  intro base rus
  induction rus generalizing base with
  | nil =>
    intro rhss ctors hlen1 hlen2 _
    cases rhss with
    | cons _ _ => simp at hlen1
    | nil =>
      cases ctors with
      | cons _ _ => simp at hlen2
      | nil =>
        exact ⟨[], [], .nil, .nil, (fun _ hm => nomatch hm), rfl, .nil⟩
  | cons ru rest ih =>
    intro rhss ctors hlen1 hlen2 hws
    cases rhss with
    | nil => simp at hlen1
    | cons rhs restR =>
      cases ctors with
      | nil => simp at hlen2
      | cons ck restC =>
        obtain ⟨hld0, hsc0⟩ := hws 0 ru rhs rfl rfl
        simp only [Nat.cast_zero, add_zero] at hld0
        obtain ⟨ty₀, hrp0, hlbb0, hdef0, hcan0, _⟩ :=
          loadedAt_to_recParam_canonAnn hperm hld0 hsc0
        obtain ⟨rules₀', rls', hfa1, hfa2, hsc', hcr', hfa3⟩ :=
          ih (base + 1) restR restC (by simpa using hlen1) (by simpa using hlen2)
            (fun j ru' rhs' h1 h2 => by
              obtain ⟨hldj, hscj⟩ := hws (j + 1) ru' rhs' h1 h2
              have hadd : base + ((j + 1 : Nat) : F) = base + 1 + (j : F) := by
                push_cast; ring
              rw [hadd] at hldj
              exact ⟨hldj, hscj⟩)
        let rl₀ : RecRule .anon :=
          { ctor := ck, nfields := ru.fields.toNat, ctorParams := cParams, k := false,
            fire := .inert, rhs := ty₀, eta := false, paramsBlind := false }
        refine ⟨rl₀ :: rules₀',
          { rl₀ with rhs := invPosOf ps rhs, k := false, ctorParams := cParams } :: rls',
          .cons ⟨rfl, hrp0⟩ hfa1, .cons rfl hfa2, ?_, ?_, .cons ⟨rfl, rfl⟩ hfa3⟩
        · intro rl hrl
          rcases List.mem_cons.mp hrl with rfl | hrl'
          · exact ⟨hlbb0, hdef0⟩
          · exact hsc' rl hrl'
        · simp only [LoadedReads.canonRules, rl₀, hcan0, Option.bind_some, hcr', Option.map_some]

/-! ### `head_has_let`, `check_rec_header_lets`, `familyKey`, and `majorKey` -/

/-- No `letE` along the application spine to `getAppFn`. -/
def headHasNoLet : KExpr → Prop
  | .letE _ _ _ _ => False
  | .app f _ => headHasNoLet f
  | _ => True

theorem headKey_annotates_of_headHasNoLet :
    ∀ {E T : KExpr}, Annotates E T → headHasNoLet T → headKey E = headKey T
  | _, _, .bvar, _ | _, _, .fvar _, _ | _, _, .sort, _ | _, _, .const, _ | _, _, .lit, _
  | _, _, .lam _ _, _ | _, _, .forallE _ _, _ | _, _, .proj _, _ => rfl
  | _, _, .app hf _, hnl => by
    simp only [headKey, Expr.getAppFn]
    exact headKey_annotates_of_headHasNoLet hf hnl
  | _, _, .letE _, hnl => hnl.elim

private theorem rawTm_app_of_load {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {pe pf pa : SourceValue F}
    (rep : Decl.RawTm κ d Γ h k R E pe)
    (ld : loadValue h pe = .ok (.construct kexprEnum "App" [pf, pa])) :
    ∃ Rf Ra Ef Ea, R = .app Rf Ra ∧ E = .app Ef Ea ∧
      Decl.RawTm κ d Γ h k Rf Ef pf ∧ Decl.RawTm κ d Γ h k Ra Ea pa := by
  cases rep with
  | app cell rf ra =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell ld
    injection hxs with h1 hxs; injection hxs with h2 _; subst h1 h2
    exact ⟨_, _, _, _, rfl, rfl, rf, ra⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

private theorem headHasNoLet_of_rawShape : ∀ {a b : KExpr}, Typing.RawShape a b → headHasNoLet b → headHasNoLet a
  | _, _, .app hf _, h => by
    simp only [headHasNoLet] at h ⊢
    exact headHasNoLet_of_rawShape hf h
  | _, _, .letE _ _ _, h => h.elim
  | _, _, .bvar _, _ | _, _, .fvar _ _ _, _ | _, _, .sort _, _ | _, _, .const _ _, _
  | _, _, .lit _, _ | _, _, .lam _ _, _ | _, _, .forallE _ _, _ | _, _, .proj _, _ => trivial

/-- `KernelCheck::head_has_let = 0` on `RawTm` (at any binder depth `k`) implies `headHasNoLet R`. -/
theorem head_has_let_rawTm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} :
    ∀ {k : Nat} {h h' : Heap F} {R E : KExpr} {x : SourceValue F} {cs : List (Call F)},
      Decl.RawTm κ d Γ h k R E x →
      ObsFn Obs.W "KernelCheck::head_has_let" [x] h (.field 0) h' cs →
      headHasNoLet R := by
  have hgo : ∀ (n : Nat) {k : Nat} {h h' : Heap F} {R E : KExpr} {x : SourceValue F}
      {cs : List (Call F)},
      cs.length ≤ n →
      Decl.RawTm κ d Γ h k R E x →
      ObsFn Obs.W "KernelCheck::head_has_let" [x] h (.field 0) h' cs →
      headHasNoLet R := by
    intro n
    induction n with
    | zero =>
      intro k h h' R E x cs hlen rep ev
      match Obs.«KernelCheck::head_has_let».obs ev with
      | .Let _ _ _ _ h1 _ _ => exact absurd (Value.field.inj h1).symm one_ne_zero
      | .App _ _ cs' _ _ hc => rw [hc] at hlen; simp at hlen
      | .other v ld hneL hneA _ _ _ =>
        cases rep with
        | letE cell _ _ _ =>
          rw [Core.loadValue_enum_cell cell] at ld
          exact (hneL _ rfl (Except.ok.inj ld).symm).elim
        | app cell _ _ =>
          rw [Core.loadValue_enum_cell cell] at ld
          exact (hneA _ rfl (Except.ok.inj ld).symm).elim
        | bvarLocal _ _ _ => trivial
        | bvarFree _ _ _ _ => trivial
        | sort _ _ _ => trivial
        | const _ _ _ _ => trivial
        | litNat _ _ _ => trivial
        | litStr _ _ _ => trivial
        | lam _ _ _ _ => trivial
        | forallE _ _ _ _ => trivial
        | proj _ _ _ => trivial
    | succ n ih =>
      intro k h h' R E x cs hlen rep ev
      match Obs.«KernelCheck::head_has_let».obs ev with
      | .Let _ _ _ _ h1 _ _ => exact absurd (Value.field.inj h1).symm one_ne_zero
      | .App xf _ cs' ld ev' hc =>
        obtain ⟨rf, ra, ef, ea, hReq, _, hrf, _⟩ := rawTm_app_of_load rep ld
        rw [hReq]
        simp only [headHasNoLet]
        rw [hc] at hlen
        exact ih (by simp at hlen; omega) hrf ev'
      | .other v ld hneL hneA _ _ _ =>
        cases rep with
        | letE cell _ _ _ =>
          rw [Core.loadValue_enum_cell cell] at ld
          exact (hneL _ rfl (Except.ok.inj ld).symm).elim
        | app cell _ _ =>
          rw [Core.loadValue_enum_cell cell] at ld
          exact (hneA _ rfl (Except.ok.inj ld).symm).elim
        | bvarLocal _ _ _ => trivial
        | bvarFree _ _ _ _ => trivial
        | sort _ _ _ => trivial
        | const _ _ _ _ => trivial
        | litNat _ _ _ => trivial
        | litStr _ _ _ => trivial
        | lam _ _ _ _ => trivial
        | forallE _ _ _ _ => trivial
        | proj _ _ _ => trivial
  intro k h h' R E x cs rep ev
  exact hgo cs.length (Nat.le_refl _) rep ev

private theorem doms_have_let_rawTm_one {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} {h : Heap F} {k : Nat} {R E : KExpr} {x rest : SourceValue F}
    {h' : Heap F} {cs : List (Call F)}
    (rep : Decl.RawTm κ d Γ h k R E x)
    (ev : ObsFn Obs.W "KernelCheck::doms_have_let" [x, .field 1] h (.tuple [.field 0, rest]) h' cs) :
    h' = h ∧ ∃ (Rd Rb : KExpr) (mR : BinderMeta) (B : KExpr),
      R = .forallE Rd Rb mR ∧ letFree Rd = true ∧ Decl.RawTm κ d Γ h (k + 1) Rb B rest := by
  match Obs.«KernelCheck::doms_have_let».obs ev with
  | .n0 hv _ _ _ => exact absurd (Value.field.inj hv) one_ne_zero
  | .other_n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ =>
    injection hr with h1; injection h1 with h0 _
    exact absurd (Value.field.inj h0).symm one_ne_zero
  | .other_other xd xb w54 m71 cs81 v85 xhit xrest v121 m122 cs133 _ ld op evRec evLet hne hr hh _ =>
    have hv85 : v85 = .field 0 := by
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op; exact op.symm
    subst hv85
    match Obs.«KernelCheck::doms_have_let».obs evRec with
    | .n0 _ hr0 hh0 _ =>
      subst hh0
      injection hr0 with h1; injection h1 with _ h1; injection h1 with hrb _
      subst hrb
      injection hr with h2; injection h2 with _ h2; injection h2 with hr2 _
      subst hr2 hh
      obtain ⟨Rt, Rb, mR, T, B, ℓ, rfl, -, hRt, hRb, -⟩ := rep.forallE_of_load ld
      obtain ⟨hhL, hlf⟩ := Typing.expr_has_let_rawTm hRt evLet
      exact ⟨hhL, Rt, Rb, mR, B, rfl, hlf hne, hRb⟩
    | .other_n1 _ _ _ _ _ _ _ _ _ _ hne0 .. | .other_other _ _ _ _ _ _ _ _ _ _ _ hne0 .. =>
      exact (hne0 rfl).elim

private theorem stripPis_trans_mr : ∀ (n m : Nat) {e e1 e2 : KExpr}
    {bs1 bs2 : List (KExpr × BinderMeta)},
    e.stripPis n = some (bs1, e1) → e1.stripPis m = some (bs2, e2) →
    e.stripPis (n + m) = some (bs1 ++ bs2, e2)
  | 0, m, e, e1, e2, bs1, bs2, h1, h2 => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | n + 1, m, e, e1, e2, bs1, bs2, h1, h2 => by
    cases e with
    | forallE d b bm =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h1
      obtain ⟨⟨bs1', r1⟩, hr1, heq⟩ := h1
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      have hrec := stripPis_trans_mr n m hr1 h2
      rw [show n + 1 + m = (n + m) + 1 by omega]
      simp [Expr.stripPis, hrec]
    | _ => simp [Expr.stripPis] at h1

/-- `KernelCheck::check_rec_header_lets` on `RawTm` when `1 < nmot` gives BOTH:
1. `np` literal `∀`s followed by a literal `∀` (first motive) with let-free domain, and
2. `np + nmot + nmin + ni` literal `∀`s followed by a literal `∀` (major premise) whose domain
   has no `let` along its application head spine (`headHasNoLet`). -/
theorem rec_header_lets_major_rawTm {κ : _root_.Address → KKey} {d : Nat}
    {Γ : Nat → KExpr} {h : Heap F} {R E : KExpr} {x_ty r : SourceValue F}
    {np nmot nmin ni : Nat} {h' : Heap F} {cs : List (Call F)}
    (rep : Decl.RawTm κ d Γ h 0 R E x_ty)
    (hmot_gt1 : 1 < nmot)
    (hsum_lt : np + nmot + nmin + ni < 18446744069414584321)
    (ev : ObsFn Obs.W "KernelCheck::check_rec_header_lets"
      [x_ty, .field (np : F), .field (nmot : F), .field (nmin : F), .field (ni : F)] h r h' cs) :
    (∃ (rbs1 : List (KExpr × BinderMeta)) (Rd Rb : KExpr) (mR : BinderMeta),
      R.stripPis np = some (rbs1, .forallE Rd Rb mR) ∧ letFree Rd = true) ∧
    (∃ (rbsAll : List (KExpr × BinderMeta)) (Rmaj Rconcl : KExpr) (mMaj : BinderMeta),
      R.stripPis (np + nmot + nmin + ni) = some (rbsAll, .forallE Rmaj Rconcl mMaj) ∧
      headHasNoLet Rmaj) := by
  have hnmot_sub : ((nmot : F) - 1) = ((nmot - 1 : Nat) : F) := by
    have h1 : (1 : Nat) ≤ nmot := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hnmot_ne : ((nmot : F) - 1) ≠ 0 := by
    rw [hnmot_sub]
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hv
    omega
  match Obs.«KernelCheck::check_rec_header_lets».obs ev with
  | .n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 .. =>
    simp only [evalBinOp, Except.ok.injEq] at h0
    exact absurd (Value.field.inj h0) hnmot_ne
  | .other m_d cs_d v_p1 m_p1 cs_p1 x_ml x_am0 v_h v_p2 m_p2 cs_p2 v_cnt x_add1 x_sub1
      x_maj x_concl _ v_hl m_hl cs_hl _ _ _ evP1 evD hml _ _ opSub opAdd1 opAdd2 evP2 ldMaj
      evHead hhl _ _ _ _ _ =>
    subst hml hhl
    have hnp_val : ZMod.val (np : F) = np :=
      ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    obtain ⟨hm1, rbs1, rbody1, ebody1, hst1, hrep1⟩ :=
      Typing.peel_n_foralls_rawTm_val np hnp_val rep evP1
    subst hm1
    obtain ⟨hmd, Rd, Rb, mR, B1, rfl, hlfD, hrepB1⟩ := doms_have_let_rawTm_one hrep1 evD
    subst hmd
    have hx_sub1 : x_sub1 = .field ((nmot - 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at opSub
      rw [← opSub, hnmot_sub]
    subst hx_sub1
    have hx_add1 : x_add1 = .field (((nmot - 1) + nmin : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at opAdd1
      rw [← opAdd1, Nat.cast_add]
    subst hx_add1
    have hv_cnt : v_cnt = .field (((nmot - 1) + nmin + ni : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at opAdd2
      rw [← opAdd2]; push_cast; rfl
    subst hv_cnt
    have hcnt_val : ZMod.val (((nmot - 1) + nmin + ni : Nat) : F) = (nmot - 1) + nmin + ni :=
      ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    obtain ⟨hm2, rbs2, rbody2, ebody2, hst2, hrep2⟩ :=
      Typing.peel_n_foralls_rawTm_val ((nmot - 1) + nmin + ni) hcnt_val hrepB1 evP2
    subst hm2
    obtain ⟨Rmaj, Rconcl, mMaj, _, _, _, rfl, -, hrepMaj, -, -⟩ := hrep2.forallE_of_load ldMaj
    have hhead : headHasNoLet Rmaj := head_has_let_rawTm hrepMaj evHead
    have hst_all : R.stripPis (np + nmot + nmin + ni) =
        some (rbs1 ++ (Rd, mR) :: rbs2, .forallE Rmaj Rconcl mMaj) := by
      have h1 : (Expr.forallE Rd Rb mR).stripPis (1 + ((nmot - 1) + nmin + ni)) =
          some ((Rd, mR) :: rbs2, .forallE Rmaj Rconcl mMaj) := by
        rw [show 1 + ((nmot - 1) + nmin + ni) = ((nmot - 1) + nmin + ni) + 1 by omega]
        simp [Expr.stripPis, hst2]
      have htot := stripPis_trans_mr np (1 + ((nmot - 1) + nmin + ni)) hst1 h1
      rwa [show np + (1 + ((nmot - 1) + nmin + ni)) = np + nmot + nmin + ni by omega] at htot
    exact ⟨⟨rbs1, Rd, Rb, mR, hst1, hlfD⟩, ⟨_, Rmaj, Rconcl, mMaj, hst_all, hhead⟩⟩

private theorem check_rec_rules_wellscoped_raw_spec {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray}
    {crb : Ixon.Constant} {rb : _root_.Address} {rs : Array Ixon.MutConst}
    {blobs : List (_root_.Address × ByteArray)} {tree : Ingress.BinderTreeData}
    {nl : Nat} {xod : SourceValue F}
    (hbd : Bounded calls) (hnl : nl < 4294967296) :
    ∀ {rus : List Ixon.RecursorRule} {j : Nat} {root : F} {xrls r : SourceValue F}
      {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      (∀ cl ∈ cs, cl ∈ calls) →
      Ingress.RulesTraceRep crb.refs.toList (Ingress.blockRecurAddrs rb rs.toList)
        crb.univs.toList crb.sharing.toList blobs tree h₀ j root rus xrls →
      ObsFn Obs.W "KernelCheck::check_rec_rules_wellscoped" [xrls, xod, .field (nl : F)] h r h' cs →
      ∀ (i : Nat) (ru : Ixon.RecursorRule), rus[i]? = some ru →
        ∀ E₀_r, (exprReader t blob crb id (blockSelf t rb rs)).read ru.rhs = .ok E₀_r →
          E₀_r.looseBVarsBounded 0 = true ∧ E₀_r.allLevelParamsDefined (List.range nl) = true := by
  intro rus
  induction rus with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i _ hi; cases hi
  | cons ru rest ih =>
    intro j root xrls r h₀ h h' cs hext hsub htr ev
    match Obs.«KernelCheck::check_rec_rules_wellscoped».obs ev with
    | .Nil ld _ _ _ =>
      cases htr with
      | cons cell _ _ _ _ _ =>
        exact absurd (Core.load_cell (hext.getElem?_eq cell) ld).1 (by decide)
    | .Cons x_rest w58 x_nf x_rhs v74 m75 cs85 cs114 ld ev_ws ev_rest hc =>
      cases htr with
      | cons cell _ raw _ _ htail =>
        obtain ⟨_, hxs⟩ := Core.load_cell (hext.getElem?_eq cell) ld
        injection hxs with hmk hxs; injection hxs with hrest_eq _
        subst hrest_eq
        injection hmk with _ _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with hrhs_eq _
        subst hrhs_eq
        have hsub_rest : ∀ cl ∈ cs114, cl ∈ calls :=
          fun cl hcl => hsub cl (by rw [hc]; simp [hcl])
        intro i ru' hi E₀_r hread
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          obtain ⟨-, hlbb, hdef⟩ := Assembly.validate_expr_well_scoped_spec
            (cx := readCtx t blob) (self := blockSelf t rb rs) hbd hnl raw hext hread ev_ws
            (hsub _ (by rw [hc]; simp))
          exact ⟨hlbb, hdef⟩
        | succ i' =>
          exact ih (hext.trans ev_ws.heap_extends) hsub_rest htail ev_rest i' ru' hi E₀_r hread

private theorem stripPis_wrapForalls_mr : ∀ (doms : List KExpr) (body : KExpr) (ℓ : KLevel),
    ∃ bs, (wrapForalls body doms ℓ).stripPis doms.length = some (bs, body)
  | [], body, _ => ⟨[], rfl⟩
  | d :: rest, body, ℓ => by
    obtain ⟨bs, hbs⟩ := stripPis_wrapForalls_mr rest body ℓ
    refine ⟨(d, bmeta ℓ) :: bs, ?_⟩
    simp only [List.length_cons, wrapForalls, List.foldr_cons, Expr.stripPis]
    change Option.map (fun p => ((d, bmeta ℓ) :: p.1, p.2))
      ((wrapForalls body rest ℓ).stripPis rest.length) = _
    rw [hbs]; rfl

private theorem getAppFn_appSpine_mr : ∀ (args : List KExpr) (f : KExpr),
    (appSpine f args).getAppFn = f.getAppFn
  | [], _ => rfl
  | a :: rest, f => by
    simp only [appSpine, List.foldl_cons]
    exact getAppFn_appSpine_mr rest (.app f a)

private theorem stripPis_exprInstLevels_mr (us : List Level) :
    ∀ (n : Nat) {e : KExpr} {bs : List (KExpr × BinderMeta)} {rest : KExpr},
      e.stripPis n = some (bs, rest) →
      ∃ bs' rest', (exprInstLevels us e).stripPis n = some (bs', rest')
  | 0, e, _, _, _ => ⟨[], exprInstLevels us e, rfl⟩
  | n + 1, e, bs, rest, h => by
    cases e with
    | forallE d b m =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs1, rest1⟩, h1, _⟩ := h
      obtain ⟨bs1', rest1', h1'⟩ := stripPis_exprInstLevels_mr us n h1
      cases us with
      | nil =>
        simp only [exprInstLevels, List.isEmpty_nil, ↓reduceIte] at h1' ⊢
        exact ⟨(d, m) :: bs1', rest1', by simp [Expr.stripPis, h1']⟩
      | cons u us' =>
        simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
        exact ⟨(exprInstLevelsWalk (u :: us') d,
            { m with pw := Ix.Kernel.Level.substPW (List.range (u :: us').length) (u :: us') m.pw }) :: bs1',
          rest1', by simp [exprInstLevelsWalk, Expr.stripPis, h1']⟩
    | _ => simp [Expr.stripPis] at h

private theorem collectDoms_length_of_stripPis_mr {V : ReconView} {f : Nat} :
    ∀ {n : Nat} {e body : KExpr} {doms : List KExpr} {bs : List (KExpr × BinderMeta)} {rest : KExpr},
      e.stripPis n = some (bs, rest) →
      collectDoms V f n e = some (doms, body) → doms.length = n
  | 0, _, _, _, _, _, _, h => by
    simp only [collectDoms, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, e, body, doms, bs, rest, hst, h => by
    cases e with
    | forallE d b m =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs1, rest1⟩, hst1, _⟩ := hst
      simp only [collectDoms, binderOf, isForall] at h
      cases h2 : collectDoms V f n b with
      | none => rw [h2] at h; cases h
      | some p =>
        rw [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; simp [collectDoms_length_of_stripPis_mr hst1 h2]
    | _ => simp [Expr.stripPis] at hst

private theorem recTypeAt_motive0_shape {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {f off nP k : Nat} {flat : List FlatEntry} {e0 : FlatEntry} {Rty : KExpr}
    (h0 : flat[0]? = some e0)
    (hprim_strip : ∀ prim, (ReconView.ofStore t E₀).ind e0.addr = some (some prim) →
      ∃ bsP restP, prim.ty.stripPis nP = some (bsP, restP))
    (hR : recTypeAt (ReconView.ofStore t E₀) f flat off nP k = some Rty) :
    ∃ (bs0 : List (KExpr × BinderMeta)) (mt0 rest0 : KExpr) (bm0 : BinderMeta)
      (idxN : Nat) (bsM : List (KExpr × BinderMeta)) (fam0 : KExpr) (bmM : BinderMeta),
      Rty.stripPis nP = some (bs0, .forallE mt0 rest0 bm0) ∧
      mt0.stripPis idxN = some (bsM, .forallE fam0 (.sort (elimLevel off)) bmM) ∧
      fam0.getAppFn = .const (Core.keyOf t e0.addr) e0.levels := by
  cases flat with
  | nil => cases h0
  | cons e0' restF =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
    unfold recTypeAt at hR
    dsimp only at hR
    cases hfk : (e0' :: restF)[k]? with
    | none => rw [hfk] at hR; cases hR
    | some ek =>
      rw [hfk] at hR
      simp only [List.getElem?_cons_zero] at hR
      cases hi0 : (ReconView.ofStore t E₀).ind e0'.addr with
      | none => rw [hi0] at hR; cases hR
      | some o0 =>
        rw [hi0] at hR
        cases o0 with
        | none => cases hR
        | some prim =>
          cases hik : (ReconView.ofStore t E₀).ind ek.addr with
          | none => rw [hik] at hR; cases hR
          | some ok =>
            rw [hik] at hR
            cases ok with
            | none => cases hR
            | some self =>
              dsimp only at hR
              cases hcd : collectDoms (ReconView.ofStore t E₀) f nP
                  (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
              | none => rw [hcd] at hR; cases hR
              | some pD =>
                rw [hcd] at hR; dsimp only at hR
                cases hmots : allMotives (ReconView.ofStore t E₀) f
                    (elimLevel off) nP (e0' :: restF) 0 with
                | none => rw [hmots] at hR; cases hR
                | some motDoms =>
                  rw [hmots] at hR
                  cases hfop : flatOwnParams (ReconView.ofStore t E₀) (e0' :: restF) with
                  | none => rw [hfop] at hR; cases hR
                  | some fop =>
                    rw [hfop] at hR; dsimp only at hR
                    cases hmins : allMinors (ReconView.ofStore t E₀) f (e0' :: restF) fop
                        nP (e0' :: restF).length nP (elimLevel off) (e0' :: restF) 0 0 with
                    | none => rw [hmins] at hR; cases hR
                    | some minDoms =>
                      rw [hmins] at hR; dsimp only at hR
                      cases hpm : peelMotiveParams nP ek.aux ek.params self.np 0
                          (exprInstLevels ek.levels self.ty) with
                      | none => rw [hpm] at hR; cases hR
                      | some selfAfter =>
                        rw [hpm] at hR; dsimp only at hR
                        cases hci : collectDoms (ReconView.ofStore t E₀) f self.ni selfAfter with
                        | none => rw [hci] at hR; cases hR
                        | some idxPair =>
                          rw [hci] at hR
                          simp only [Option.some.injEq] at hR; subst hR
                          -- Unpack `allMotives` on `e0' :: restF`
                          simp only [allMotives, hi0] at hmots
                          cases hmt0 : motiveType (ReconView.ofStore t E₀) f e0'.addr
                              prim.ty prim.np prim.ni e0'.levels (elimLevel off) nP
                              e0'.aux e0'.params with
                          | none => rw [hmt0] at hmots; cases hmots
                          | some mt0 =>
                            rw [hmt0] at hmots; dsimp only at hmots
                            cases hrestM : allMotives (ReconView.ofStore t E₀) f
                                (elimLevel off) nP restF 1 with
                            | none => rw [hrestM] at hmots; cases hmots
                            | some motRest =>
                              rw [hrestM, Option.map_some, Option.some.injEq] at hmots
                              subst hmots
                              have hlift0 : mt0.liftLooseBVars 0 0 = mt0 := Expr.liftLooseBVars_zero mt0 0
                              rw [hlift0]
                              obtain ⟨bsP, restP, hstP⟩ := hprim_strip prim hi0
                              obtain ⟨bsP', restP', hstP'⟩ :=
                                stripPis_exprInstLevels_mr
                                  ((List.range prim.nl).map fun i => Level.param (off + i)) nP hstP
                              have hplen : pD.1.length = nP :=
                                collectDoms_length_of_stripPis_mr hstP' hcd
                              obtain ⟨bs0, hbs0⟩ := stripPis_wrapForalls_mr pD.1
                                (wrapForalls _ (mt0 :: motRest) (elimLevel off))
                                (elimLevel off)
                              rw [hplen] at hbs0
                              simp only [wrapForalls, List.foldr_cons] at hbs0
                              -- Unpack `motiveType`
                              unfold motiveType at hmt0
                              cases hpm0 : peelMotiveParams nP e0'.aux e0'.params prim.np 0
                                  (exprInstLevels e0'.levels prim.ty) with
                              | none => rw [hpm0] at hmt0; cases hmt0
                              | some after0 =>
                                rw [hpm0] at hmt0; dsimp only at hmt0
                                cases hcd0 : collectDoms (ReconView.ofStore t E₀) f
                                    prim.ni after0 with
                                | none => rw [hcd0] at hmt0; cases hmt0
                                | some idx0 =>
                                  rw [hcd0, Option.some.injEq] at hmt0
                                  subst hmt0
                                  obtain ⟨bsM, hbsM⟩ := stripPis_wrapForalls_mr idx0.1
                                    (.forallE (appBVarsDown
                                      (if e0'.aux then specParamsLifted (.const ((ReconView.ofStore t E₀).key e0'.addr) e0'.levels) e0'.params prim.ni
                                       else majorParams (.const ((ReconView.ofStore t E₀).key e0'.addr) e0'.levels) nP prim.ni)
                                      prim.ni)
                                      (.sort (elimLevel off)) (bmeta (.succ .zero)))
                                    (.succ .zero)
                                  refine ⟨bs0, _, _, _, idx0.1.length, bsM, _, _, hbs0, hbsM, ?_⟩
                                  rw [appBVarsDown, getAppFn_appSpine_mr]
                                  split
                                  · rw [specParamsLifted, getAppFn_appSpine_mr]; rfl
                                  · rw [majorParams, getAppFn_appSpine_mr]; rfl

/-- From a modeled recursor entry's `header_lets_obs` plus `WrapRel env.find? e.Rty e.ty`, extract:
1. the positional raw reading `tyP` of `rc.typ` (`looseBVarsBounded 0`, `allLevelParamsDefined`),
2. raw scoping of every rule RHS `ru.rhs` (for `canonRules_of_loadedAt`),
3. `familyKey rc tyP = some (Core.keyOf t (Core.iprjAddr B 0))`, and
4. `majorKey rc tyP = some (Core.keyOf t e.paddr)`. -/
theorem rec_raw_scoped_and_keys_of_header_lets {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {env : Env .anon} {B rb : _root_.Address}
    {cb crb : Ixon.Constant} {msB rs : Array Ixon.MutConst}
    {np bnl off : Nat} {lim : Option Nat}
    {flat : List FlatEntry} {fop : List Nat} {tot k : Nat} {rc : Ixon.Recursor}
    (ht : t.check = .ok ())
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ rb = some crb) (hrs_muts : crb.info = .muts rs)
    (hr_mem : recordOf E₀ (IxVM.V05.memberAddr rb k (.recr rc)) = some (memberProjection rb k (.recr rc)))
    (hrk : rs[k]? = some (.recr rc))
    (hgt1 : 1 < rs.size) (hnp_lt : np < 72057594037927936)
    (hrs_lt : rs.size < 2 ^ 39) (htot_lt : tot < 2 ^ 39)
    (e : ModeledRecEntryObs calls t E₀ R' B rb cb crb msB rs np bnl off lim flat fop tot k rc)
    (hflat0 : ∃ e0, flat[0]? = some e0 ∧ e0.addr = Core.iprjAddr B 0)
    (hprim_strip : ∀ prim, (ReconView.ofStore t E₀).ind (Core.iprjAddr B 0) = some (some prim) →
      ∃ bsP restP, prim.ty.stripPis np = some (bsP, restP))
    (hfind0 : ∃ cv0 caps0, env.find? (Core.keyOf t (Core.iprjAddr B 0)) = some (.indInfo cv0 caps0))
    (hwrap : Ix.Kernel.Semantics.WrapRel env.find? e.Rty e.ty) :
    ∃ tyP : KExpr,
      (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read rc.typ = .ok tyP ∧
      tyP.looseBVarsBounded 0 = true ∧
      tyP.allLevelParamsDefined (List.range rc.lvls.toNat) = true ∧
      (∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
        ∀ E₀_r, (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read ru.rhs = .ok E₀_r →
          E₀_r.looseBVarsBounded 0 = true ∧ E₀_r.allLevelParamsDefined (List.range rc.lvls.toNat) = true) ∧
      familyKey rc tyP = some (Core.keyOf t (Core.iprjAddr B 0)) ∧
      majorKey rc tyP = some (Core.keyOf t e.paddr) := by
  obtain ⟨h_pre, h_ci, h_ws, h_ws', h_rws, h_hl, h_hl', a_r, xr_a, ptr, xty, xod,
    r_ws, r_rws, r_hl, cs_ci, cs_ws, cs_rws, cs_hl,
    xnl, xrnp, xni, xnmot, xnmin, xrules, xkf, xruns, xrb, xk,
    hext_ws, hext_ws', hext_hl, hsub_ci, hcl_ws, hsub_rws, -,
    ha_ref, ha_addr, ev_ci, hld_ci, ev_ws, ev_rws, ev_hl⟩ := e.header_lets_obs
  have hrec_mem : Ix.Cert.recordAt E₀ (Core.ixAddr a_r) = some (memberProjection rb k (.recr rc)) := by
    rw [ha_addr]; exact (hS.recordOf_eq_recordAt _).symm.trans hr_mem
  obtain ⟨rawB, c', hh, hba, hex, -, hres⟩ :=
    Ingress.get_ci_block_trace_spec (RomBound.bounded_mono hbd hsub_ci) ha_ref ev_ci
  have hc'_eq : c' = memberProjection rb k (.recr rc) :=
    hS.record_eq hrec_mem (Core.hashed_mono hsub_ci hh) hba hex
  subst hc'_eq
  unfold Ingress.GetCIBlockTraceResult at hres
  simp only [memberProjection] at hres
  obtain ⟨hk_lt56, blkBytes, cb', ms', rc', blobs, tree, v, hh_blk, hba_blk, hex_blk,
    hmuts', hms'_k, hhp, hbuilt, hldv, htr⟩ := hres
  have hrec_rb : Ix.Cert.recordAt E₀ rb = some crb := (hS.recordOf_eq_recordAt rb).symm.trans hcrb
  have hcb'_eq : cb' = crb := hS.record_eq hrec_rb (Core.hashed_mono hsub_ci hh_blk) hba_blk hex_blk
  subst cb'
  have hms'_eq : ms' = rs := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hrs_muts)
  subst ms'
  have hk_lt : k < rs.size := (Array.getElem?_eq_some_iff.mp hrk).1
  have hk_u64 : (k.toUInt64).toNat = k := by
    have := Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)
    simpa [UInt64.toNat_ofNat] using this
  rw [hk_u64, Array.getElem?_toList, hrk] at hms'_k
  have hrc'_eq : rc' = rc := Ixon.MutConst.recr.inj (Option.some.inj hms'_k).symm
  subst rc'
  rw [hld_ci] at hldv
  obtain ⟨hlvls, hp56, hi56, hm56, hmi56, -, tyPtr, rulesPtr, blkPtr, bR, planT, -, -, hv,
    rty, -, hplanT, hrulesTr⟩ := htr
  subst hv
  injection hldv with hv'
  injection hv' with _ _ hfields
  simp only [List.cons.injEq, and_true] at hfields
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfields
  have hblob : ∀ x bs, (x, bs) ∈ blobs → E₀.blobs.get? x = some bs := fun x bs hm => by
    obtain ⟨hhx, hxa⟩ := hhp (x, bs) hm
    have hrun := hS.blobs bs (Core.hashed_mono hsub_ci hhx)
    rwa [hxa] at hrun
  -- 1. Raw reading `tyP` and well-scoping
  obtain ⟨tyP, htyP⟩ := LoadedReads.exprReader_read_ok (t := t)
    (blob := fun x => E₀.blobs.get? x) ht (param := id) (self := blockSelf t rb rs)
    rty (fun i x hx => by simp at hx) hblob
  obtain ⟨-, hlbb, hdef⟩ := Assembly.validate_expr_well_scoped_spec
    (cx := readCtx t (fun x => E₀.blobs.get? x)) (self := blockSelf t rb rs)
    hbd hlvls rty hext_ws htyP ev_ws hcl_ws
  -- 2. Rule raw well-scoping
  have hrules_scoped := check_rec_rules_wellscoped_raw_spec (t := t)
    (blob := fun x => E₀.blobs.get? x) (crb := crb) (rb := rb) (rs := rs)
    hbd hlvls hext_ws' hsub_rws hrulesTr ev_rws
  -- 3. `Annotates e.ty tyP` from `e.ty_loaded`
  have hann : Annotates e.ty tyP := by
    have hld := e.ty_loaded
    unfold loadedAt at hld
    rw [htyP] at hld
    exact canonAnn_annotates hld
  -- 4. Raw heap syntax `R'` and `RawShape tyP R'`
  have hrd : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) crb
      (Ix.Kernel.Reader.recParam (List.range rc.lvls.toNat))
      (blockSelf t rb rs)).read rc.typ = .ok tyP := by
    rw [Assembly.recParam_range]; exact htyP
  obtain ⟨R', E₂, -, hraw, -, htrace⟩ := rty.toRawTmCExactTrace (κ := Core.keyOf t)
    (ps := List.range rc.lvls.toNat) (by simp) (by simpa using hlvls)
    (LoadedReads.readCtx_keyAt_inv ht _) (fun i x m k hx => by simp at hx) hblob hrd hlbb hdef
  have hshape : Typing.RawShape tyP R' := Typing.rawShape_of_rawTrace tyP (htrace planT hplanT [])
  have hraw0 := hraw 0 (fun _ => .sort .zero)
  simp only [Decl.posOf_range] at hraw0
  have hrawHL := Decl.RawTm.mono hext_hl hraw0.toRawTm
  have hsum_lt : rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat <
      18446744069414584321 := by
    rw [e.params_eq, e.motives_eq, e.minors_eq]; omega
  obtain ⟨⟨rbs1, Rd, Rb, mR, hst1_R, hlf_Rd⟩, ⟨rbsAll, Rmaj, Rconcl, mMaj, hstAll_R, hhead_Rmaj⟩⟩ :=
    rec_header_lets_major_rawTm hrawHL (e.motives_eq ▸ hgt1) hsum_lt ev_hl
  -- 5. `familyKey rc tyP = some (Core.keyOf t (Core.iprjAddr B 0))`
  have hfamKey : familyKey rc tyP = some (Core.keyOf t (Core.iprjAddr B 0)) := by
    obtain ⟨e0, he0, he0_addr⟩ := hflat0
    obtain ⟨f0, hR_ev⟩ := e.Rty_ev
    obtain ⟨bs0, mt0, rest0, bm0, idxN, bsM, fam0, bmM, hR_st, hmt0_st, hfam0_fn⟩ :=
      recTypeAt_motive0_shape he0 (he0_addr ▸ hprim_strip) (hR_ev f0 (Nat.le_refl _))
    rw [he0_addr] at hfam0_fn
    have hW := hwrap.toWrapT (Typing.letFree_of_annotates hann)
    obtain ⟨bs1', body1', h1', hW1⟩ := Ix.Kernel.Semantics.WrapT.stripPis _ hW hR_st
    obtain ⟨a1, dC, bC, m2, rfl, hcs1, hWd, -⟩ := Typing.wrapT_forallE_inv hW1
    have ha1 := Ix.Kernel.Semantics.ConsumeStar.eq_of_none hcs1
      (Typing.consumeWrapper_of_isForall (Typing.isForall_of_stripPis _ hmt0_st))
    subst ha1
    obtain ⟨bs2', body2', h2', hW2⟩ := Ix.Kernel.Semantics.WrapT.stripPis _ hWd hmt0_st
    obtain ⟨a2, famC, sC, m3, rfl, hcs2, hWf, hWs⟩ := Typing.wrapT_forallE_inv hW2
    have hnone_fam0 : Ix.Kernel.Semantics.consumeWrapper env.find? fam0 = none := by
      unfold Ix.Kernel.Semantics.consumeWrapper
      rw [hfam0_fn]
      cases fam0.getAppArgs with
      | nil => rfl
      | cons a rest =>
        obtain ⟨cv0, caps0, hfc⟩ := hfind0
        simp [Ix.Kernel.Semantics.wrapperArity, hfc]
    have ha2 := Ix.Kernel.Semantics.ConsumeStar.eq_of_none hcs2 hnone_fam0
    subst ha2
    obtain ⟨vs, hheadC⟩ := Typing.wrapT_getAppFn_const hWf hfam0_fn
    obtain ⟨v, rfl⟩ := Typing.wrapT_sort_inv hWs
    have hbdC : binderDom rc.params.toNat e.ty = some dC := by
      unfold binderDom; rw [e.params_eq, h1']
    have hlastC : lastBinderDom dC = some famC :=
      Typing.lastBinderDom_of_stripPis (by rintro ⟨_, _, _, he⟩; cases he) _ h2'
    have hkC : headKey famC = some (Core.keyOf t (Core.iprjAddr B 0)) := by
      unfold headKey; rw [hheadC]
    rcases Typing.rawShape_stripPis rc.params.toNat hshape with
      ⟨-, h2⟩ | ⟨bsP, bodyP, bsR', bodyR', h1P, h2R, h3PR⟩
    · rw [hst1_R] at h2; cases h2
    · rw [hst1_R] at h2R; simp only [Option.some.injEq, Prod.mk.injEq] at h2R
      obtain ⟨-, rfl⟩ := h2R
      cases h3PR with
      | @forallE DP _ BP _ mP _ hDP _ =>
        have hlf_DP : letFree DP = true :=
          Typing.letFree_keyShape (Typing.KeyShape.of_rawShape hDP).symm hlf_Rd
        have hbdP : binderDom rc.params.toNat tyP = some DP := by
          unfold binderDom; rw [h1P]
        obtain ⟨d'', hbdC', hann''⟩ := Typing.binderDom_annotates hbdP hann
        have hdd : dC = d'' := Option.some.inj (hbdC.symm.trans hbdC')
        rw [← hdd] at hann''
        have hks := Typing.keyShape_of_annotates hann'' hlf_DP
        obtain ⟨XP, hXP, hXks⟩ := Typing.lastBinderDom_keyShape hks hlastC
        unfold familyKey
        rw [hbdP]
        show (lastBinderDom DP).bind headKey = some (Core.keyOf t (Core.iprjAddr B 0))
        rw [hXP]
        exact (Typing.headKey_eq_of_keyShape hXks).symm.trans hkC
  -- 6. `majorKey rc tyP = some (Core.keyOf t e.paddr)`
  have hmajKey : majorKey rc tyP = some (Core.keyOf t e.paddr) := by
    let N := rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat
    rcases Typing.rawShape_stripPis N hshape with
      ⟨-, h2⟩ | ⟨bsP, bodyP, bsR', bodyR', h1P, h2R, h3PR⟩
    · rw [hstAll_R] at h2; cases h2
    · rw [hstAll_R] at h2R; simp only [Option.some.injEq, Prod.mk.injEq] at h2R
      obtain ⟨-, rfl⟩ := h2R
      cases h3PR with
      | @forallE Dmaj _ Bmaj _ mM' _ hDmaj _ =>
        have hnolet_P : headHasNoLet Dmaj := headHasNoLet_of_rawShape hDmaj hhead_Rmaj
        have hbdP : binderDom N tyP = some Dmaj := by
          unfold binderDom; rw [h1P]
        obtain ⟨d', hbdE, hannD⟩ := Typing.binderDom_annotates hbdP hann
        have hbdE_eq : binderDom N e.ty = some e.maj_dom := by
          unfold binderDom
          have hN : N = np + rs.size + tot + e.pInfo.ni := by
            dsimp only [N]; rw [e.params_eq, e.motives_eq, e.minors_eq, e.indices_eq]
          rw [hN, e.maj_strip]
        have hd'_eq : d' = e.maj_dom := Option.some.inj (hbdE.symm.trans hbdE_eq)
        subst hd'_eq
        unfold majorKey
        change (binderDom N tyP).bind headKey = some (Core.keyOf t e.paddr)
        rw [hbdP, Option.bind_some, ← headKey_annotates_of_headHasNoLet hannD hnolet_P]
        unfold headKey; rw [e.maj_fn]
  exact ⟨tyP, htyP, hlbb, hdef, fun j ru hj => hrules_scoped j ru (by simpa [Array.getElem?_toList] using hj),
    hfamKey, hmajKey⟩

/-! ## Section 5: `RecCtorFieldsCheckedJ` transport across `ClassGenEqPW` -/

private theorem exprEqPW_fvarsBelow {m : Nat} :
    ∀ {a b : KExpr}, ExprEqPW a b → a.fvarsBelow m → b.fvarsBelow m
  | .bvar _, .bvar _, _, ha => ha
  | .fvar _ _, .fvar _ _, h, ha => h ▸ ha
  | .sort _, .sort _, _, _ => trivial
  | .const _ _, .const _ _, _, _ => trivial
  | .lit _, .lit _, _, _ => trivial
  | .app _ _, .app _ _, h, ha => ⟨exprEqPW_fvarsBelow h.1 ha.1, exprEqPW_fvarsBelow h.2 ha.2⟩
  | .lam _ _ _, .lam _ _ _, h, ha => ⟨exprEqPW_fvarsBelow h.1 ha.1, exprEqPW_fvarsBelow h.2.1 ha.2⟩
  | .forallE _ _ _, .forallE _ _ _, h, ha => ⟨exprEqPW_fvarsBelow h.1 ha.1, exprEqPW_fvarsBelow h.2.1 ha.2⟩
  | .letE _ _ _ _, .letE _ _ _ _, h, ha =>
    ⟨exprEqPW_fvarsBelow h.1 ha.1, exprEqPW_fvarsBelow h.2.1 ha.2.1, exprEqPW_fvarsBelow h.2.2 ha.2.2⟩
  | .proj _ _ _, .proj _ _ _, h, ha => by
    simp only [Expr.fvarsBelow] at ha ⊢
    exact exprEqPW_fvarsBelow h.2.2 ha
  | .bvar _, .fvar _ _, h, _ | .bvar _, .sort _, h, _ | .bvar _, .const _ _, h, _
  | .bvar _, .app _ _, h, _ | .bvar _, .lam _ _ _, h, _ | .bvar _, .forallE _ _ _, h, _
  | .bvar _, .letE _ _ _ _, h, _ | .bvar _, .lit _, h, _ | .bvar _, .proj _ _ _, h, _
  | .fvar _ _, .bvar _, h, _ | .fvar _ _, .sort _, h, _ | .fvar _ _, .const _ _, h, _
  | .fvar _ _, .app _ _, h, _ | .fvar _ _, .lam _ _ _, h, _ | .fvar _ _, .forallE _ _ _, h, _
  | .fvar _ _, .letE _ _ _ _, h, _ | .fvar _ _, .lit _, h, _ | .fvar _ _, .proj _ _ _, h, _
  | .sort _, .bvar _, h, _ | .sort _, .fvar _ _, h, _ | .sort _, .const _ _, h, _
  | .sort _, .app _ _, h, _ | .sort _, .lam _ _ _, h, _ | .sort _, .forallE _ _ _, h, _
  | .sort _, .letE _ _ _ _, h, _ | .sort _, .lit _, h, _ | .sort _, .proj _ _ _, h, _
  | .const _ _, .bvar _, h, _ | .const _ _, .fvar _ _, h, _ | .const _ _, .sort _, h, _
  | .const _ _, .app _ _, h, _ | .const _ _, .lam _ _ _, h, _ | .const _ _, .forallE _ _ _, h, _
  | .const _ _, .letE _ _ _ _, h, _ | .const _ _, .lit _, h, _ | .const _ _, .proj _ _ _, h, _
  | .app _ _, .bvar _, h, _ | .app _ _, .fvar _ _, h, _ | .app _ _, .sort _, h, _
  | .app _ _, .const _ _, h, _ | .app _ _, .lam _ _ _, h, _ | .app _ _, .forallE _ _ _, h, _
  | .app _ _, .letE _ _ _ _, h, _ | .app _ _, .lit _, h, _ | .app _ _, .proj _ _ _, h, _
  | .lam _ _ _, .bvar _, h, _ | .lam _ _ _, .fvar _ _, h, _ | .lam _ _ _, .sort _, h, _
  | .lam _ _ _, .const _ _, h, _ | .lam _ _ _, .app _ _, h, _ | .lam _ _ _, .forallE _ _ _, h, _
  | .lam _ _ _, .letE _ _ _ _, h, _ | .lam _ _ _, .lit _, h, _ | .lam _ _ _, .proj _ _ _, h, _
  | .forallE _ _ _, .bvar _, h, _ | .forallE _ _ _, .fvar _ _, h, _ | .forallE _ _ _, .sort _, h, _
  | .forallE _ _ _, .const _ _, h, _ | .forallE _ _ _, .app _ _, h, _ | .forallE _ _ _, .lam _ _ _, h, _
  | .forallE _ _ _, .letE _ _ _ _, h, _ | .forallE _ _ _, .lit _, h, _ | .forallE _ _ _, .proj _ _ _, h, _
  | .letE _ _ _ _, .bvar _, h, _ | .letE _ _ _ _, .fvar _ _, h, _ | .letE _ _ _ _, .sort _, h, _
  | .letE _ _ _ _, .const _ _, h, _ | .letE _ _ _ _, .app _ _, h, _ | .letE _ _ _ _, .lam _ _ _, h, _
  | .letE _ _ _ _, .forallE _ _ _, h, _ | .letE _ _ _ _, .lit _, h, _ | .letE _ _ _ _, .proj _ _ _, h, _
  | .lit _, .bvar _, h, _ | .lit _, .fvar _ _, h, _ | .lit _, .sort _, h, _
  | .lit _, .const _ _, h, _ | .lit _, .app _ _, h, _ | .lit _, .lam _ _ _, h, _
  | .lit _, .forallE _ _ _, h, _ | .lit _, .letE _ _ _ _, h, _ | .lit _, .proj _ _ _, h, _
  | .proj _ _ _, .bvar _, h, _ | .proj _ _ _, .fvar _ _, h, _ | .proj _ _ _, .sort _, h, _
  | .proj _ _ _, .const _ _, h, _ | .proj _ _ _, .app _ _, h, _ | .proj _ _ _, .lam _ _ _, h, _
  | .proj _ _ _, .forallE _ _ _, h, _ | .proj _ _ _, .letE _ _ _ _, h, _ | .proj _ _ _, .lit _, h, _ =>
    False.elim h

/-- Transport `RecCtorFieldsCheckedJ` from `g₁` (recon-based, produced by
`fieldsClassify_recCtorChecked`) to `g₂` (env-based) along `ClassGenEqPW g₁ g₂`, given the two
literal-equality facts for `g₂` (`dres₂.getAppFn = .const ci₂.ind ci₂.lvls` and root parameter
spine `dres₂.getAppArgs.take spec.nP = g₂.params`) and `link₂`. -/
theorem recCtorFieldsCheckedJ_of_classGenEqPW {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon}
    {memberSynTys₁ memberSynTys₂ : List KExpr}
    {link₁ link₂ : List KExpr → List KExpr → Prop}
    {c : Nat} {ci₁ ci₂ : TargetMajor .anon} {x₁ x₂ : ClassCtor .anon}
    (hEq : ClassGenEqPW g₁ g₂)
    (hg1_nP : g₁.nP = spec.nP)
    (hci1 : g₁.cls[c]? = some ci₁) (hci2 : g₂.cls[c]? = some ci₂)
    (hx_eq : x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN)
    (hinst2 : instPisWith ci₂.ds (targetCtorAt ci₂ x₂.cv) = some x₂.tyD)
    (h1 : RecCtorFieldsCheckedJ J env spec g₁ memberSynTys₁ link₁ c ci₁ x₁)
    (hfn2 : ∀ dfvs₂ dres₂, openPisAtFvars x₂.nF x₂.tyD spec.nP = some (dfvs₂, dres₂) →
      dres₂.getAppFn = .const ci₂.ind ci₂.lvls ∧
      (c < spec.members.length → dres₂.getAppArgs.take spec.nP = g₂.params))
    (hlink2 : ∀ dfvs₂ dres₂ ws₂,
      openPisAtFvars x₂.nF x₂.tyD spec.nP = some (dfvs₂, dres₂) →
      Ix.Kernel.targetPiDomsWith dfvs₂ x₂.tyN = some ws₂ →
      link₂ dfvs₂ ws₂)
    -- Only pure `ExprEqPW` arm is used by `fieldsClassify_recCtorChecked`:
    (hK53_eqPW : ∀ dfvs₁ dres₁ ws₁,
      openPisAtFvars x₁.nF x₁.tyD spec.nP = some (dfvs₁, dres₁) →
      Ix.Kernel.targetPiDomsWith dfvs₁ x₁.tyN = some ws₁ →
      ∀ i < x₁.nF,
        match x₁.kinds.getD i .ordinary with
        | .ordinary => True
        | .recursive t tele =>
          let ct₁ := g₁.cls.getD t default
          ∀ xs₁ leaf₁, openPisAtFvars tele (ws₁.getD i default) (spec.nP + i) = some (xs₁, leaf₁) →
            ∀ p < ct₁.nPc, ∃ d₁ d₂, ct₁.ds[p]? = some d₁ ∧ leaf₁.getAppArgs[p]? = some d₂ ∧
              ExprEqPW d₁ d₂) :
    RecCtorFieldsCheckedJ J env spec g₂ memberSynTys₂ link₂ c ci₂ x₂ := by
  obtain ⟨_, hnF_eq, hkinds_eq, htyD_eq, htyN_eq⟩ := hx_eq
  obtain ⟨hklen, _, ⟨bsN₁, resN₁, hstN₁, hbsN₁⟩, dfvs₁, dres₁, ws₁,
    hop₁, hws₁, hwslen₁, _, halen₁, hdropmf₁, _, _, hfields₁⟩ := h1
  obtain ⟨hInd_eq, hnPc_eq, hnIdx_eq, _, _, _⟩ := hEq.cls_eq c ci₁ ci₂ hci1 hci2
  -- 1. `x₂.tyN.stripPis x₂.nF`
  obtain ⟨bsN₂, resN₂, hstN₂, hbsN_len, hbsN_doms, _⟩ := exprEqPW_stripPis x₁.nF htyN_eq hstN₁
  -- 2. `openPisAtFvars` and `targetPiDomsWith` on `g₂`
  obtain ⟨dfvs₂, dres₂, hop₂, hdfvs_len, hdfvs_eq, hdres_eq⟩ := exprEqPW_openPisAtFvars htyD_eq hop₁
  have hdfvs_f2 : List.Forall₂ ExprEqPW dfvs₁ dfvs₂ := by
    refine forall₂_of_getElem_mr hdfvs_len fun i h1' h2' => ?_
    obtain ⟨ha, hb, _⟩ := hdfvs_eq i dfvs₁[i] dfvs₂[i]
      (List.getElem?_eq_getElem h1') (List.getElem?_eq_getElem h2')
    rw [ha, hb]; rfl
  obtain ⟨ws₂, hws₂, hws_f2⟩ := exprEqPW_targetPiDomsWith hdfvs_f2 htyN_eq hws₁
  obtain ⟨hfn2_eq, htake2_eq⟩ := hfn2 dfvs₂ dres₂ (hnF_eq ▸ hop₂)
  have hdres_args := exprEqPW_getAppArgs hdres_eq
  refine ⟨by rw [← hkinds_eq, ← hnF_eq]; exact hklen, hinst2,
    ⟨bsN₂, resN₂, hnF_eq ▸ hstN₂, fun i t tl hki => ?_⟩,
    dfvs₂, dres₂, ws₂, hnF_eq ▸ hop₂, hws₂, by rw [← hws_f2.length_eq, hwslen₁, hnF_eq],
    ⟨ci₂.lvls, hfn2_eq⟩, by rw [← hdres_args.length_eq, halen₁, hnPc_eq, hnIdx_eq], ?_, htake2_eq,
    hlink2 dfvs₂ dres₂ ws₂ (hnF_eq ▸ hop₂) hws₂, ?_⟩
  · -- `bsN₂` scoping
    have hki₁ : x₁.kinds[i]? = some (.recursive t tl) := hkinds_eq ▸ hki
    have hi_lt : i < x₁.nF := by
      have := (List.getElem?_eq_some_iff.mp hki₁).1; omega
    have hi_bs1 : i < bsN₁.length := by
      rw [Ix.Kernel.Expr.stripPis_length x₁.nF hstN₁]; exact hi_lt
    have hi_bs2 : i < bsN₂.length := hbsN_len ▸ hi_bs1
    obtain ⟨hdom_eq, _⟩ := hbsN_doms i hi_bs1
    obtain ⟨hfv1, hlb1⟩ := hbsN₁ i t tl hki₁
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_bs1,
      List.getElem?_eq_getElem hi_bs2, Option.getD_some] at hdom_eq hfv1 hlb1 ⊢
    refine ⟨exprEqPW_fvarsBelow hdom_eq hfv1,
      by rw [← exprEqPW_looseBVarsBounded hdom_eq]; exact hlb1⟩
  · -- `dres₂.getAppArgs.drop ci₂.nPc` memberFree
    intro a ha
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [List.getElem_drop] at *
    have hidx2 : ci₂.nPc + idx < dres₂.getAppArgs.length := by
      simp only [List.length_drop] at hidx; omega
    have hidx1 : ci₁.nPc + idx < dres₁.getAppArgs.length := by
      rw [hdres_args.length_eq, hnPc_eq]; exact hidx2
    have hrel := forall₂_getElem_mr hdres_args (ci₁.nPc + idx) hidx1 (hnPc_eq ▸ hidx2)
    have hmem1 : dres₁.getAppArgs[ci₁.nPc + idx]'hidx1 ∈ dres₁.getAppArgs.drop ci₁.nPc := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hdres_args.length_eq, hnPc_eq]; simp only [List.length_drop] at hidx; omega, by simp⟩
    have hmf1 := hdropmf₁ _ hmem1
    have hrel' : ExprEqPW (dres₁.getAppArgs[ci₁.nPc + idx]'hidx1) (dres₂.getAppArgs[ci₂.nPc + idx]'hidx2) := by
      have heq : dres₂.getAppArgs[ci₁.nPc + idx]'(hnPc_eq ▸ hidx2) = dres₂.getAppArgs[ci₂.nPc + idx]'hidx2 := by
        congr 1; exact congrArg (· + idx) hnPc_eq
      rwa [heq] at hrel
    rw [← exprEqPW_exprMemberFree spec.memberNames hrel']
    exact hmf1
  · -- Per-field recursive classification
    intro i hi
    have hi₁ : i < x₁.nF := hnF_eq ▸ hi
    have hfi₁ := hfields₁ i hi₁
    have hK53 := hK53_eqPW dfvs₁ dres₁ ws₁ hop₁ hws₁ i hi₁
    rw [← hkinds_eq]
    cases hk : x₁.kinds.getD i .ordinary with
    | ordinary => trivial
    | recursive t tele =>
      rw [hk] at hfi₁ hK53
      obtain ⟨ht_lt, xs₁, leaf₁, I₁, us₁, hop_w1, hfn_w1, hI₁, hus₁_len, hus₁_ev,
        halen_w1, hxs_mf1, hdrop_w1, _⟩ := hfi₁
      have hi_ws1 : i < ws₁.length := hwslen₁.symm ▸ hi₁
      have hi_ws2 : i < ws₂.length := hws_f2.length_eq ▸ hi_ws1
      have hwi_eq : ExprEqPW (ws₁.getD i default) (ws₂.getD i default) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ws1,
          List.getElem?_eq_getElem hi_ws2, Option.getD_some]
        exact forall₂_getElem_mr hws_f2 i hi_ws1 hi_ws2
      obtain ⟨xs₂, leaf₂, hop_w2, hxs_len, hxs_eq, hleaf_eq⟩ := exprEqPW_openPisAtFvars hwi_eq hop_w1
      obtain ⟨hct_ind, hct_nPc, hct_nIdx, hct_lvlen, hct_lvev, hct_ds⟩ := hEq.cls_getD t
      have hfn_eq := exprEqPW_getAppFn hleaf_eq
      rw [hfn_w1] at hfn_eq
      cases hfn_w2 : leaf₂.getAppFn with
      | const I₂ us₂ =>
        rw [hfn_w2] at hfn_eq
        obtain ⟨hI_eq, hus_len_eq, hus_ev_eq⟩ := hfn_eq
        have hleaf_args := exprEqPW_getAppArgs hleaf_eq
        refine ⟨hEq.cls_len ▸ ht_lt, xs₂, leaf₂, I₂, us₂, hop_w2, hfn_w2,
          hI_eq.symm.trans (hI₁.trans hct_ind),
          by rw [← hus_len_eq, hus₁_len, hct_lvlen],
          fun φ => by rw [← hus_ev_eq φ, hus₁_ev φ, hct_lvev φ],
          by rw [← hleaf_args.length_eq, halen_w1, hct_nPc, hct_nIdx], ?_, ?_, ?_⟩
        · intro xfv hxfv
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hxfv
          have hq1 : q < xs₁.length := hxs_len ▸ hq
          obtain ⟨_, _, hty_q⟩ := hxs_eq q xs₁[q] xs₂[q]
            (List.getElem?_eq_getElem hq1) (List.getElem?_eq_getElem hq)
          rw [← exprEqPW_exprMemberFree spec.memberNames hty_q]
          exact hxs_mf1 xs₁[q] (List.getElem_mem hq1)
        · intro a ha
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
          simp only [List.getElem_drop] at *
          have hq2 : (g₂.cls.getD t default).nPc + q < leaf₂.getAppArgs.length := by
            simp only [List.length_drop] at hq; omega
          have hq1 : (g₁.cls.getD t default).nPc + q < leaf₁.getAppArgs.length := by
            rw [hleaf_args.length_eq, hct_nPc]; exact hq2
          have hrel := forall₂_getElem_mr hleaf_args _ hq1 (hct_nPc ▸ hq2)
          have hmem1 : leaf₁.getAppArgs[(g₁.cls.getD t default).nPc + q]'hq1 ∈
              leaf₁.getAppArgs.drop (g₁.cls.getD t default).nPc := by
            rw [List.mem_iff_getElem]
            have hq_len : q < (leaf₁.getAppArgs.drop (g₁.cls.getD t default).nPc).length := by
              rw [List.length_drop, hleaf_args.length_eq, hct_nPc]
              simpa only [List.length_drop] using hq
            exact ⟨q, hq_len, by simp⟩
          have hrel' : ExprEqPW (leaf₁.getAppArgs[(g₁.cls.getD t default).nPc + q]'hq1)
              (leaf₂.getAppArgs[(g₂.cls.getD t default).nPc + q]'hq2) := by
            have heq : leaf₂.getAppArgs[(g₁.cls.getD t default).nPc + q]'(hct_nPc ▸ hq2) =
                leaf₂.getAppArgs[(g₂.cls.getD t default).nPc + q]'hq2 := by
              congr 1; exact congrArg (· + q) hct_nPc
            rwa [heq] at hrel
          rw [← exprEqPW_exprMemberFree spec.memberNames hrel']
          exact hdrop_w1 _ hmem1
        · intro p hp
          have hp1 : p < (g₁.cls.getD t default).nPc := hct_nPc ▸ hp
          obtain ⟨d₁, d₂, hd1, hd2, hpw12⟩ := hK53 xs₁ leaf₁ hop_w1 p hp1
          have hp_ds1 : p < (g₁.cls.getD t default).ds.length := (List.getElem?_eq_some_iff.mp hd1).1
          have hp_ds2 : p < (g₂.cls.getD t default).ds.length := hct_ds.length_eq ▸ hp_ds1
          have hp_la1 : p < leaf₁.getAppArgs.length := (List.getElem?_eq_some_iff.mp hd2).1
          have hp_la2 : p < leaf₂.getAppArgs.length := hleaf_args.length_eq ▸ hp_la1
          refine ⟨(g₂.cls.getD t default).ds[p]'hp_ds2, leaf₂.getAppArgs[p]'hp_la2,
            List.getElem?_eq_getElem hp_ds2, List.getElem?_eq_getElem hp_la2, Or.inl ?_⟩
          have hd1_eq : (g₁.cls.getD t default).ds[p]'hp_ds1 = d₁ :=
            Option.some.inj ((List.getElem?_eq_getElem hp_ds1).symm.trans hd1)
          have hd2_eq : leaf₁.getAppArgs[p]'hp_la1 = d₂ :=
            Option.some.inj ((List.getElem?_eq_getElem hp_la1).symm.trans hd2)
          have hds_rel := forall₂_getElem_mr hct_ds p hp_ds1 hp_ds2
          have hla_rel := forall₂_getElem_mr hleaf_args p hp_la1 hp_la2
          rw [hd1_eq] at hds_rel; rw [hd2_eq] at hla_rel
          exact exprEqPW_trans hds_rel.symm (exprEqPW_trans hpw12 hla_rel)
      | _ => rw [hfn_w2] at hfn_eq; exact hfn_eq.elim

end IxVM.Refinement.Assembly
