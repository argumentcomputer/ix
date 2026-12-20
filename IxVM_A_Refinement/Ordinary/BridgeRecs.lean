import IxVM_A_Refinement.Ordinary.ExtractRecsAndTables
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxVM_A_Refinement.Decl.Common
import IxVM_A_Refinement.Decl.LevelRenLift
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Callees.FireCompare
import IxVM_A_Refinement.Core.AllSteps

/-! # Bridging circuit-level recursor and projection-table traces at a store-consistent `ScopedCtx`

Connects the circuit-level trace extractors for `KernelModeled::check_generated_recs`
(`check_generated_header`, `check_generated_major`, `KernelCheck::canonical_rules_at_pos`) and
`KernelModeled::check_projection_fields`—along with `Declared.ReadsBlock` and
`DeclaredElimination`—at a store-consistent `Core.ScopedCtx` to:
1. `rulesJ` sort/inference judgements and `classStreamRecs` over `oracleOps T`,
2. `recRulePlain` / `auxMajorRead` / `tgtStoredRules` firing (`rl.fire ≠ .inert`) via
   `tgtStoredRules_fire_ne_inert_of_ordinary`,
3. `checkBlockRec` over `oracleOps T` via `checkBlockRec_of_ordinary`,
4. `checkStoredRecs` via `checkStoredRecs_of_ordinary`,
5. `fieldTypeAt` + `rulesJ` sort judgements and `checkBlockTables` via
   `checkBlockTables_of_ordinary`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 120000

/-! ## Section 1: Core `ScopedCtx` trace-to-`rulesJ`, `IH`, and `peel_field_loop` helpers -/

theorem scoped_ih {c : ScopedCtx} (hef : Core.CoreEnvFacts c.toCtx) (hlf : Core.ScopedLoadFacts c)
    (cs : List (Call F)) : Core.IH c cs :=
  fun f args h r h' cs' _ ev =>
    Core.Registry.induction c (Core.scoped_steps c ⟨hef, hlf⟩) f args h r h' cs' ev

theorem typesRep_of_cell_nil {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {d addr : Nat} (hcell : h[addr]? = some (.construct kexprListEnum "Nil" [])) :
    Core.TypesRep κ Γ h d (.ptr (.enum kexprListEnum) addr) :=
  .nil hcell

theorem tm_bvar0_of_cell {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F}
    {addr : Nat} (hd : 0 < d)
    (hcell : h[addr]? = some (.construct kexprEnum "BVar" [.field 0])) :
    Core.Tm κ d Γ h 0 (.fvar (d - 1) (Γ (d - 1))) (.ptr (.enum kexprEnum) addr) := by
  have hsmall : ZMod.val (0 : F) < 9223372036854775808 := by simp
  have hk : 0 ≤ ZMod.val (0 : F) := Nat.zero_le _
  have hd' : ZMod.val (0 : F) - 0 < d := by simpa using hd
  have h := Core.Tm.bvarFree (κ := κ) (d := d) (Γ := Γ) (k := 0) hcell hsmall hk hd'
  simp only [ZMod.val_zero, Core.fvIdx, Nat.sub_zero] at h
  exact h

theorem ensure_sort_rulesJ {c : ScopedCtx} {Γ : Nat → KExpr} {d : Nat}
    {rc types e r : SV} {h h' : Heap F} {cs : List (Call F)} {te : KExpr}
    (hrc : Core.RCRep c.t c.lim h rc)
    (hty : Core.TypesRep c.κ Γ h d types)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c cs)
    (ev : ObsFn Obs.W "KernelInfer::k_ensure_sort" [rc, e, types] h r h' cs)
    (hte : Core.Tm c.κ d Γ h 0 te e) :
    ∃ stype u ℓ,
      rulesJ.infer c.env d te stype ∧
      rulesJ.sort c.env d stype u ∧
      RepKLevel h' ℓ r ∧
      Core.LvEq u ℓ :=
  Decl.scoped_core_ensure_sort hrc hty hsc hef hlf hgood ev hte

theorem peel_field_loop_scoped {c : ScopedCtx} {Γ : Nat → KExpr} {d j : Nat}
    {ty sa val r : SV} {h h' : Heap F} {cs : List (Call F)}
    {T PE : KExpr} {a : ByteAddr}
    (hj : j < 18446744069414584321)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c cs)
    (hT : Core.Tm c.κ d Γ h 0 T ty)
    (ha : AddressRef h a sa)
    (hres : c.κ (ixAddr a) ≠ Core.unresolvedKey)
    (hperm : Core.ProjPermitted c.κ (ixAddr a))
    (hPE : Core.Tm c.κ d Γ h 0 PE val)
    (ev : ObsFn Obs.W "KernelInfer::peel_field_loop" [ty, .field (j : F), .field 0, sa, val] h r h' cs) :
    ∃ FT : KExpr,
      Core.Tm c.κ d Γ h' 0 FT r ∧
      Core.Specs.Infer.fieldTypeAt (c.κ (ixAddr a)) PE j 0 T = some FT := by
  have hjVal : ZMod.val (j : F) = j :=
    ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
  have hle : ZMod.val (0 : F) ≤ ZMod.val (j : F) := by simp
  obtain ⟨n, FT, hn, hFT, hfield⟩ :=
    Core.Registry.induction c (Core.scoped_steps c ⟨hef, hlf⟩) (.infer .peel_field_loop)
      [ty, .field (j : F), .field 0, sa, val] h r h' cs ev
      ty (.field (j : F)) (.field 0) sa val rfl hgood (j : F) 0 rfl rfl hle
      d Γ T a PE hT ha hres hperm hPE
  rw [ZMod.val_zero, Nat.zero_add, hjVal] at hn
  rw [ZMod.val_zero, hn] at hfield
  exact ⟨FT, hFT, hfield⟩

/-! ## Section 2: Call-tracked (`Scoped*`) extractors and forgetful maps -/

/-- Call-tracked per-recursor header checks observed in `KernelModeled::check_generated_header`. -/
def ScopedHeaderFacts (calls : List (Call F))
    (rc block recBlock originals family addr count np bnl off k ci : SV)
    (h h' : Heap F) : Prop :=
  ∃ nl ty ni nmin rules owner parent h₁ h₂ h₃,
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl, ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, k] ∧
    evalBinOp .add bnl off = .ok nl ∧
    Observed "Bytes::address_eq" [recBlock, owner] h (.field 1) h₁ ∧
    Observed "KernelModeled::rec_family_block" [addr] h₁ parent h₂ ∧
    Observed "Bytes::address_eq" [parent, block] h₂ (.field 1) h₃ ∧
    (∃ pre arity mIdx r m, Observed "KernelModeled::check_rec_motive" [ty, arity, mIdx] pre r m) ∧
    (∃ pre r m, Observed "KernelModeled::check_carriers" [ty, np, originals] pre r m) ∧
    (∃ pre r m cs,
      Heap.Extends h pre ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] pre r m cs) ∧
    (∃ pre m, Observed "KernelModeled::expr_mentions_addrs" [ty, family] pre (.field 0) m) ∧
    (∃ pre nilAddr r m cs,
      Heap.Extends h pre ∧
      pre[nilAddr]? = some (.construct kexprListEnum "Nil" []) ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn Obs.W "KernelInfer::k_ensure_sort"
        [rc, ty, .ptr (.enum kexprListEnum) nilAddr] pre r m cs) ∧
    (∃ pre r m, Observed "KernelCheck::assert_safety" [.field 0, ty] pre r m) ∧
    (∃ pre r m, Observed "KernelCheck::assert_safety_rules" [.field 0, rules] pre r m) ∧
    (∃ pre r cs,
      Heap.Extends h pre ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::check_rec_header_lets" [ty, np, count, nmin, ni] pre r h' cs)

theorem ScopedHeaderFacts.toGeneratedHeaderFacts
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F}
    (hs : ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h') :
    GeneratedHeaderFacts rc block recBlock originals family addr count np bnl off k ci h h' := by
  obtain ⟨nl, ty, ni, nmin, rules, owner, parent, h₁, h₂, h₃,
    hci, hadd, hown, hfam, hblk, hmot, hcar, ⟨preW, rW, mW, csW, _, _, evW⟩, hmen,
    ⟨preS, nilAddr, rS, mS, csS, _, hnil, _, evS⟩, hsaf, hsafR, ⟨preL, rL, csL, _, _, evL⟩⟩ := hs
  refine ⟨nl, ty, ni, nmin, rules, owner, parent, h₁, h₂, h₃,
    hci, hadd, hown, hfam, hblk, hmot, hcar, ⟨preW, rW, mW, csW, evW⟩, hmen, ?_, hsaf, hsafR,
    ⟨preL, rL, csL, evL⟩⟩
  exact ⟨preS, .ptr (.enum kexprListEnum) nilAddr, rS, mS, by simp [loadValue, hnil], csS, evS⟩

theorem extract_scoped_generated_header
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn Obs.W "KernelModeled::check_generated_header"
      [rc, block, recBlock, originals, family, addr, count, np, bnl, off, k, ci] h result h' cs) :
    ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h' := by
  match Obs.«KernelModeled::check_generated_header».obs seen with
  | .run (m_gqqqkxiy := preNil) (m_rujcayqw := postNil)
      (hv_zoyjsilb := shape) (ev_fwmeaddx := ownerEq) (heq_hbmgenvh := ownerOk)
      (heq_gmgreums := slotEq) (ev_szazyqwh := fromAddr) (ev_tafvrboq := targetEq)
      (heq_nesbcyjn := targetOk) (heq_fswrkfmv := safeEq) (heq_zrbpzpgf := noKEq)
      (op_agbueijd := addLvls) (heq_mhdiobfy := nlEq) (heq_zznrrnfa := rpEq)
      (heq_japapzov := nmotEq) (ev_iiwjbhsh := motiveCheck) (ev_fsttmrab := carriersCheck)
      (ev_wpzdvuuy := scopeCheck) (ev_nczzuuzf := mentionsCheck) (heq_pbkckosz := mentionsZero)
      (hm_jgvxkrwk := nilAlloc) (ev_owbkwxny := sortCheck) (ev_kwatxvze := safetyTy)
      (ev_qnppqlsj := safetyRules) (ev_udujwvdb := headerLets) (he_aosuzxec := finalHeap)
      (hc_sgljalbe := hcalls) .. =>
    rw [← slotEq, safeEq, noKEq, rpEq, nmotEq] at shape
    rw [ownerOk] at ownerEq
    rw [targetOk] at targetEq
    rw [mentionsZero] at mentionsCheck
    rw [← nlEq] at addLvls
    rw [nmotEq, ← finalHeap] at headerLets
    have hcellNil : postNil[preNil.length]? = some (.construct kexprListEnum "Nil" []) := by
      rw [nilAlloc]; simp
    have extScope : Heap.Extends h _ :=
      ownerEq.heap_extends.trans <| fromAddr.heap_extends.trans <| targetEq.heap_extends.trans <|
        motiveCheck.heap_extends.trans carriersCheck.heap_extends
    have extSort : Heap.Extends h postNil :=
      extScope.trans <| scopeCheck.heap_extends.trans <| mentionsCheck.heap_extends.trans <|
        (by rw [nilAlloc]; exact Heap.Extends.snoc _ _)
    have extLets : Heap.Extends h _ :=
      extSort.trans <| sortCheck.heap_extends.trans <| safetyTy.heap_extends.trans safetyRules.heap_extends
    exact ⟨_, _, _, _, _, _, _, _, _, _, shape, addLvls, ⟨_, ownerEq⟩, ⟨_, fromAddr⟩, ⟨_, targetEq⟩,
      ⟨_, _, _, _, _, _, motiveCheck⟩, ⟨_, _, _, _, carriersCheck⟩,
      ⟨_, _, _, _, extScope, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), scopeCheck⟩,
      ⟨_, _, _, mentionsCheck⟩,
      ⟨_, _, _, _, _, extSort, hcellNil, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), sortCheck⟩,
      ⟨_, _, _, _, safetyTy⟩, ⟨_, _, _, _, safetyRules⟩,
      ⟨_, _, _, extLets, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), headerLets⟩⟩

/-- Call-tracked major-premise pin, level, and parameter checks observed in
`KernelModeled::check_generated_major`. -/
def ScopedMajorFacts (calls : List (Call F))
    (ty np nmot nmin ni expected aux args levels : SV)
    (h h' : Heap F) : Prop :=
  ∃ s1 rP mm target actualLevels pins lowered h₁ h₂ h₃ h₄ csP csL csLo,
    evalBinOp .add np nmot = .ok s1 ∧
    evalBinOp .add s1 nmin = .ok rP ∧
    (∀ cl ∈ csP, cl ∈ calls) ∧
    ObsFn Obs.W "KernelModeled::rec_major_pins" [ty, rP, ni] h (.tuple [target, actualLevels, pins]) h₁ csP ∧
    Observed "Bytes::address_eq" [target, expected] h₁ (.field 1) h₂ ∧
    (∀ cl ∈ csL, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::level_list_struct_eq" [actualLevels, levels] h₂ (.field 1) h₃ csL ∧
    evalBinOp .add nmot nmin = .ok mm ∧
    (∀ cl ∈ csLo, cl ∈ calls) ∧
    ObsFn Obs.W "KernelModeled::lower_pins" [pins, mm] h₃ lowered h₄ csLo ∧
    ((aux = .field 0 ∧
        ∃ r csB, (∀ cl ∈ csB, cl ∈ calls) ∧
          ObsFn Obs.W "KernelCheck::assert_first_args_are_param_bvars"
            [lowered, np, .field 0, .field 0] h₄ r h' csB) ∨
      (aux ≠ .field 0 ∧
        ∃ csZ, (∀ cl ∈ csZ, cl ∈ calls) ∧
          ObsFn Obs.W "KernelCheck::spec_params_zeta_eq" [args, lowered] h₄ (.field 1) h' csZ))

theorem ScopedMajorFacts.toGeneratedMajorFacts
    {calls : List (Call F)} {ty np nmot nmin ni expected aux args levels : SV}
    {h h' : Heap F}
    (hs : ScopedMajorFacts calls ty np nmot nmin ni expected aux args levels h h') :
    GeneratedMajorFacts ty np nmot nmin ni expected aux args levels h h' := by
  obtain ⟨s1, rP, mm, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄, csP, csL, csLo,
    h1, h2, _, evP, heqT, _, evL, h3, _, evLo, hbranch⟩ := hs
  refine ⟨s1, rP, mm, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄,
    h1, h2, ⟨csP, evP⟩, heqT, ⟨csL, evL⟩, h3, ⟨csLo, evLo⟩, ?_⟩
  rcases hbranch with ⟨haux, r, csB, _, evB⟩ | ⟨haux, csZ, _, evZ⟩
  · exact Or.inl ⟨haux, r, csB, evB⟩
  · exact Or.inr ⟨haux, csZ, evZ⟩

theorem extract_scoped_generated_major
    {calls : List (Call F)} {ty np nmot nmin ni expected aux args levels result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn Obs.W "KernelModeled::check_generated_major"
      [ty, np, nmot, nmin, ni, expected, aux, args, levels] h result h' cs) :
    ScopedMajorFacts calls ty np nmot nmin ni expected aux args levels h h' := by
  match Obs.«KernelModeled::check_generated_major».obs seen with
  | .run (op_crowbjhf := add1) (op_nysfanhj := add2) (ev_qayclaln := pinsEv)
      (ev_lsutwlwt := targetEq) (heq_fqzdfvrt := targetOk)
      (ev_bbmushaf := lvlsEq) (heq_dtpjcgsn := lvlsOk)
      (op_awhicloe := addMM) (ev_fmalgkyh := lowerEv)
      (sg_qdvzcjsr := branch) (he_aosuzxec := finalHeap) (hc_sgljalbe := hcalls) .. =>
    rw [targetOk] at targetEq
    rw [lvlsOk] at lvlsEq
    rw [finalHeap]
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, add1, add2,
      fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), pinsEv, ⟨_, targetEq⟩,
      fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), lvlsEq, addMM,
      fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), lowerEv, ?_⟩
    match branch with
    | .n0 _ auxZero paramCheck hcsB =>
      exact Or.inl ⟨auxZero, _, _, fun cl hcl => hsub cl (by rw [hcalls, hcsB]; simp [hcl]), paramCheck⟩
    | .other _ _ _ auxNz zetaCheck zetaOk _ heapEq hcsZ =>
      rw [zetaOk] at zetaCheck
      rw [heapEq]
      exact Or.inr ⟨auxNz, _, fun cl hcl => hsub cl (by rw [hcalls, hcsZ]; simp [hcl]), zetaCheck⟩

/-- Call-tracked canonical minor-building, rule-population, and rule-comparison checks observed in
`KernelCheck::canonical_rules_at_pos`. -/
def ScopedCanonicalRulesFacts (calls : List (Call F))
    (rc flat nc block idx np nm nn lvls family own rules ty elim : SV)
    (h h' : Heap F) : Prop :=
  ∃ h₁ h₂ h₃ minors bodies,
    Heap.Extends h h₁ ∧
    (∃ motLen m csM,
      (∀ cl ∈ csM, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::build_all_minors" [rc, flat, own, np, motLen, np, elim] h₁ minors m csM ∧
      Heap.Extends m h₂) ∧
    (∃ moff occUs isAux specParams csP,
      (∀ cl ∈ csP, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::populate_rules"
        [rc, nc, moff, block, idx, np, nm, nn, occUs, lvls, flat, family, own, isAux, specParams,
          .field 0, elim]
        h₂ bodies h₃ csP) ∧
    (∃ moff r csC,
      (∀ cl ∈ csC, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::compare_rules"
        [rules, bodies, np, nm, nn, block, idx, nc, .field 0, elim, ty, moff] h₃ r h' csC) ∧
    Heap.Extends h₃ h'

theorem ScopedCanonicalRulesFacts.toCanonicalRulesFacts
    {calls : List (Call F)} {rc flat nc block idx np nm nn lvls family own rules ty elim : SV}
    {h h' : Heap F}
    (hs : ScopedCanonicalRulesFacts calls rc flat nc block idx np nm nn lvls family own rules ty elim h h') :
    CanonicalRulesFacts rc flat nc block idx np nm nn lvls family own rules ty elim h h' := by
  obtain ⟨h₁, h₂, h₃, minors, bodies, he1, ⟨motLen, m, csM, _, evM, he2⟩,
    ⟨moff, occUs, isAux, specParams, csP, _, evP⟩, ⟨moffC, rC, csC, _, evC⟩, he3⟩ := hs
  exact ⟨h₁, h₂, h₃, minors, bodies, he1, ⟨motLen, m, ⟨csM, evM⟩, he2⟩,
    ⟨moff, occUs, isAux, specParams, csP, evP⟩, ⟨moffC, rC, csC, evC⟩, he3⟩

theorem extract_scoped_canonical_rules_at_pos
    {calls : List (Call F)}
    {rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off form out : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn Obs.W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, slot, nc, block, idx, np, nm, nn, lvls, family, own, rules, ty, pty, pnl, pni,
        elim, off, form] h out h' cs) :
    ScopedCanonicalRulesFacts calls rc flat nc block idx np nm nn lvls family own rules ty elim h h' := by
  match Obs.«KernelCheck::canonical_rules_at_pos».obs seen with
  | .run (m60 := typed) (m_uszksxrg := formed) (ev15 := select) (ev72 := build)
      (sg_xtajopni := branch) (ev236 := length) (ev271 := minors) (ev258 := count)
      (ev397 := offset) (ev434 := populate) (ev_fswvniux := compare) (he_uupfqxod := stop)
      (hc671 := hcalls) .. =>
    have extra : Heap.Extends typed formed := by
      cases branch with
      | n1_n1 _ _ evk _ _ hh _ => rw [hh]; exact evk.heap_extends
      | n1_other_n1 _ _ _ _ evk _ evw _ hh _ => rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | n1_other_other _ _ _ _ _ evk _ evw _ _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | other _ _ _ _ _ _ _ _ _ _ _ _ _ evk _ evrg _ evw _ _ eviz _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans (evrg.heap_extends.trans (evw.heap_extends.trans eviz.heap_extends))
    have h₁Ext : Heap.Extends h _ :=
      select.heap_extends.trans <| build.heap_extends.trans <| extra.trans length.heap_extends
    have h₂Ext : Heap.Extends _ _ := count.heap_extends.trans offset.heap_extends
    subst stop
    exact ⟨_, _, _, _, _, h₁Ext,
      ⟨_, _, _, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), minors, h₂Ext⟩,
      ⟨_, _, _, _, _, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), populate⟩,
      ⟨_, _, _, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), compare⟩, compare.heap_extends⟩

/-- Call-tracked per-recursor slot extraction from `KernelModeled::check_generated_recs`. -/
def ScopedRecSlotFacts (calls : List (Call F))
    (rc block recBlock originals flat own family count np bnl off : SV)
    (slotIdx : Nat) (a : ByteAddr) (hStart hEnd : Heap F) : Prop :=
  ∃ ptr x h m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ ci nl ty ni nmin rules owner expected aux args levels
      target pnl pty pp pni nc safe pblk pidx lvls elim csCi,
    Heap.Extends hStart h ∧
    AddressRef h a ptr ∧
    (∀ cl ∈ csCi, cl ∈ calls) ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi ∧
    loadValue m₁ x = .ok ci ∧
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl, ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (slotIdx : F)] ∧
    ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
      (.field (slotIdx : F)) ci m₁ m₂ ∧
    Observed
      Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [flat, .field (slotIdx : F)] m₂ (.tuple [expected, aux, args, levels]) m₃ ∧
    ScopedMajorFacts calls ty np count nmin ni expected aux args levels m₃ m₄ ∧
    Observed "Ingress::get_ci" [expected] m₄ target m₅ ∧
    loadValue m₅ target = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [pnl, pty, pp, pni, nc, safe, pblk, pidx]) ∧
    Heap.Extends m₅ m₆ ∧
    Observed "KernelCheck::build_rec_lvls_list" [nl, .field 0] m₆ lvls m₇ ∧
    ScopedCanonicalRulesFacts calls rc flat nc pblk pidx np count nmin lvls family own rules ty elim m₇ m₈ ∧
    Heap.Extends m₈ hEnd

theorem ScopedRecSlotFacts.toGeneratedRecSlotFacts
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {slotIdx : Nat} {a : ByteAddr} {hStart hEnd : Heap F}
    (hs : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      slotIdx a hStart hEnd) :
    GeneratedRecSlotFacts rc block recBlock originals flat own family count np bnl off
      slotIdx a hEnd := by
  obtain ⟨ptr, x, h, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, ci, nl, ty, ni, nmin, rules, owner,
    expected, aux, args, levels, target, pnl, pty, pp, pni, nc, safe, pblk, pidx, lvls, elim,
    csCi, _, haddr, _, evCi, hld, hci, hhdr, hsel, hmaj, hpar, hparLd, hex6, hbuild, hcan, hexEnd⟩ := hs
  exact ⟨ptr, x, h, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, ci, nl, ty, ni, nmin, rules, owner,
    expected, aux, args, levels, target, pnl, pty, pp, pni, nc, safe, pblk, pidx, lvls, elim,
    haddr, ⟨csCi, evCi⟩, hld, hci, hhdr.toGeneratedHeaderFacts, hsel, hmaj.toGeneratedMajorFacts,
    hpar, hparLd, hex6, hbuild, hcan.toCanonicalRulesFacts, hexEnd⟩

theorem extract_scoped_generated_recs
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV} :
    ∀ (xs : List ByteAddr) (k : Nat) {todo form result : SV} {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_generated_recs"
        [rc, block, recBlock, originals, flat, own, family, todo, count, np, bnl, off,
          .field (k : F), form] h result h' cs →
      ∀ i a, xs[i]? = some a →
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          (k + i) a h₀ h'
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ hi => by cases hi
  | a :: rest, k, todo, form, result, h₀, h, h', cs, hExt₀, represented, hsub, seen => by
    match Obs.«KernelModeled::check_generated_recs».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap)
        (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
        (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
        (ev_fcjknpdw := parent) (ld_chfoqvnw := parentShape) (sg_oilrznoi := branch)
        (ev_ioyfqqok := build) (ev_gkizwbda := canonical) (op_oytmuboa := increment)
        (ev_edzjiadz := later) (hc_gtnunfxa := hcalls) .. =>
      obtain ⟨_, _, same, addr, tail⟩ := Lib.rep_cons_of_load represented cons
      injection same with he ht
      subst he ht
      have extra : Heap.Extends parentHeap levelHeap := by
        match branch with
        | .n1 (hm_nylvawtz := alloc) .. | .other (hm_gkuczwro := alloc) .. =>
          rw [alloc]; exact Heap.Extends.snoc _ _
      intro i b atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst b
        rw [Nat.add_zero]
        have hhdr := extract_scoped_generated_header (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) check
        have hmaj := extract_scoped_generated_major (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) major
        have hcan := extract_scoped_canonical_rules_at_pos (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) canonical
        obtain ⟨nl', ty', ni', nmin', rules', owner', _, _, _, _, hshape', _⟩ := hhdr
        have hfields := (Value.construct.inj hshape').2.2
        simp only [List.cons.injEq] at hfields
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hslot, _⟩ := hfields
        subst hslot
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hExt₀, addr, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), load, held, rfl,
          extract_scoped_generated_header (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) check,
          ⟨_, selected⟩, hmaj, ⟨_, parent⟩, parentShape, extra, ⟨_, build⟩, hcan, later.heap_extends⟩
      | succ i =>
        have ext := load.heap_extends.trans <| check.heap_extends.trans <|
          selected.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans <|
          extra.trans <| build.heap_extends.trans canonical.heap_extends
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact extract_scoped_generated_recs rest (k + 1) (hExt₀.trans ext)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext tail)
          (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) later i b (by simpa using atI)

/-- Call-tracked per-field projection check observed in `KernelModeled::check_projection_fields`. -/
def ScopedProjectionFieldCheck (calls : List (Call F))
    (rc block idx addr after ctx : SV) (j : Nat) (h h' : Heap F) : Prop :=
  ∃ h₁ h₂ h₃ h₄ selfAddr domain gOut sOut csPeel csGuard csSort,
    Heap.Extends h h₁ ∧
    h₁[selfAddr]? = some (.construct kexprEnum "BVar" [.field 0]) ∧
    (∀ cl ∈ csPeel, cl ∈ calls) ∧
    ObsFn Obs.W "KernelInfer::peel_field_loop"
      [after, .field (j : F), .field 0, addr, .ptr (.enum kexprEnum) selfAddr] h₁ domain h₂ csPeel ∧
    (∀ cl ∈ csGuard, cl ∈ calls) ∧
    ObsFn Obs.W "KernelInfer::proj_guard" [rc, block, idx, .field (j : F)] h₂ gOut h₃ csGuard ∧
    (∀ cl ∈ csSort, cl ∈ calls) ∧
    ObsFn Obs.W "KernelInfer::k_ensure_sort" [rc, domain, ctx] h₃ sOut h₄ csSort ∧
    Heap.Extends h₄ h'

theorem ScopedProjectionFieldCheck.toProjectionFieldCheck
    {calls : List (Call F)} {rc block idx addr after ctx : SV} {j : Nat} {h h' : Heap F}
    (hs : ScopedProjectionFieldCheck calls rc block idx addr after ctx j h h') :
    ProjectionFieldCheck rc block idx addr after ctx j h h' := by
  obtain ⟨h₁, h₂, h₃, h₄, selfAddr, domain, gOut, sOut, csPeel, csGuard, csSort,
    he1, hcell, _, evPeel, _, evGuard, _, evSort, he2⟩ := hs
  exact ⟨h₁, h₂, h₃, h₄, .ptr (.enum kexprEnum) selfAddr, domain, gOut, sOut, he1,
    by simp [loadValue, hcell], ⟨csPeel, evPeel⟩, ⟨csGuard, evGuard⟩, ⟨csSort, evSort⟩, he2⟩

theorem extract_scoped_projection_fields {calls : List (Call F)} {rc block idx addr after ctx : SV}
    {fields : Nat} (small : fields < 72057594037927936) :
    ∀ (rem i : Nat), i + rem = fields →
      ∀ {r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        ObsFn Obs.W "KernelModeled::check_projection_fields"
          [rc, block, idx, addr, after, ctx, .field (fields : F), .field (i : F)] h r h' cs →
        ∀ j, i ≤ j → j < fields → ScopedProjectionFieldCheck calls rc block idx addr after ctx j h h'
  | 0, i, hsum, _, _, _, _, _, _, j, hle, hlt => by omega
  | rem + 1, i, hsum, r, h, h', cs, hsub, seen, j, hle, hlt => by
    match Obs.«KernelModeled::check_projection_fields».obs seen with
    | .n0 op _ _ _ =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other _ h1 _ _ _ _ _ _ _ _ _ _ _ _ _ alloc peel guard sortEv inc tail hcalls =>
      obtain rfl := binop_add_one_nat inc
      have hExt1 : Heap.Extends h h1 := by rw [alloc]; exact Heap.Extends.snoc _ _
      by_cases hEq : j = i
      · subst j
        have hself : h1[h.length]? = some (.construct kexprEnum "BVar" [.field 0]) := by
          rw [alloc]; simp
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, hExt1, hself,
          fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), peel,
          fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), guard,
          fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), sortEv, tail.heap_extends⟩
      · have hj : i + 1 ≤ j := by omega
        have hStep := hExt1.trans <| peel.heap_extends.trans <|
          guard.heap_extends.trans sortEv.heap_extends
        obtain ⟨h₁, h₂, h₃, h₄, sa, dom, go, so, cp, cg, cs0, he1, hsv, sp, hp, sg, hg, ss, hs, he2⟩ :=
          extract_scoped_projection_fields small rem (i + 1) (by omega)
            (fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl])) tail j hj hlt
        exact ⟨h₁, h₂, h₃, h₄, sa, dom, go, so, cp, cg, cs0, hStep.trans he1, hsv, sp, hp,
          sg, hg, ss, hs, he2⟩

/-! ## Section 3: Header checks → well-scopedness, `rulesJ`, and `classStreamRecs` -/

theorem generatedHeader_wellScoped {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F} {nl : Nat} {tyA : KExpr} {ty : SV}
    (hnl : nl < 4294967296)
    (hhdr : GeneratedHeaderFacts rc block recBlock originals family addr count np bnl off k ci h h')
    (hty : ∀ nl' ty' ni nmin rules owner,
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty', np, ni, count, nmin, rules, .field 0, .field 0, owner, k] →
      nl' = .field (nl : F) ∧ ty' = ty)
    (hrep : ∀ pre, Heap.Extends h pre → Decl.TmExact κ 0 Γ pre 0 tyA ty)
    (hext : ∀ pre r m, Observed "KernelCheck::validate_expr_well_scoped" [ty, .field 0, .field (nl : F)] pre r m →
      Heap.Extends h pre) :
    tyA.allLevelParamsDefined (List.range nl) = true := by
  obtain ⟨nl', ty', ni, nmin, rules, owner, _, _, _, _, hci, _, _, _, _, _, _,
    ⟨pre, r, m, cs, ev⟩, _⟩ := hhdr
  obtain ⟨rfl, rfl⟩ := hty nl' ty' ni nmin rules owner hci
  exact Decl.validate_expr_well_scoped_spec hnl (hrep pre (hext pre r m ⟨cs, ev⟩)) ev

theorem scopedHeader_sort_rulesJ {c : ScopedCtx} {Γ : Nat → KExpr}
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F} {nl : Nat} {tyA : KExpr} {ty : SV}
    (hnl : nl < 4294967296)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hhdr : ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h')
    (hty : ∀ nl' ty' ni nmin rules owner,
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty', np, ni, count, nmin, rules, .field 0, .field 0, owner, k] →
      nl' = .field (nl : F) ∧ ty' = ty)
    (hrep : Decl.TmExact c.κ 0 Γ h 0 tyA ty) :
    tyA.allLevelParamsDefined (List.range nl) = true ∧
    ∃ stype u, rulesJ.infer c.env 0 tyA stype ∧ rulesJ.sort c.env 0 stype u := by
  obtain ⟨nl', ty', ni, nmin, rules, owner, _, _, _, _, hci, _, _, _, _, _, _,
    ⟨preW, rW, mW, csW, extW, _, evW⟩, _,
    ⟨preS, nilAddr, rS, mS, csS, extS, hnil, hsubS, evS⟩, _⟩ := hhdr
  obtain ⟨rfl, rfl⟩ := hty nl' ty' ni nmin rules owner hci
  have hdef : tyA.allLevelParamsDefined (List.range nl) = true :=
    Decl.validate_expr_well_scoped_spec hnl (hrep.mono extW) evW
  have htyNil : Core.TypesRep c.κ Γ preS 0 (.ptr (.enum kexprListEnum) nilAddr) :=
    typesRep_of_cell_nil hnil
  have hsc : Core.GhostScoped Γ 0 := fun _ hj => nomatch hj
  obtain ⟨stype, u, _, hinf, hred, _, _⟩ :=
    ensure_sort_rulesJ (hrc.mono extS) htyNil hsc hef hlf (hgood.sub hsubS) evS
      (hrep.mono extS).toTm
  exact ⟨hdef, stype, u, hinf, hred⟩

theorem recLps_perm_range_br (large : Bool) (nl : Nat) :
    (Ix.Kernel.Reader.recLps large (List.range nl)).Perm
      (List.range (Ix.Kernel.Reader.recLps large (List.range nl)).length) := by
  cases large with
  | false => simp [Ix.Kernel.Reader.recLps]
  | true =>
    simp only [Ix.Kernel.Reader.recLps, ite_true, List.length_cons, List.length_range, List.range_succ]
    exact (List.perm_append_singleton nl (List.range nl)).symm

private theorem levelParam_nodup_of_nodup :
    ∀ {l : List LevelParam}, l.Nodup → LevelParam.nodup l = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp [LevelParam.nodup, hx, levelParam_nodup_of_nodup hxs]

private theorem wscoped_zero_iff_hasFvar_false :
    ∀ (e : Expr .anon), Expr.WScoped 0 e ↔ e.hasFvar = false
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [Expr.WScoped, Expr.hasFvar]
  | .fvar _ _ => by simp [Expr.WScoped, Expr.hasFvar]
  | .app f a => by simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false f, wscoped_zero_iff_hasFvar_false a]
  | .lam t b _ => by simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false t, wscoped_zero_iff_hasFvar_false b]
  | .forallE t b _ => by simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false t, wscoped_zero_iff_hasFvar_false b]
  | .letE t v b _ => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false t,
      wscoped_zero_iff_hasFvar_false v, wscoped_zero_iff_hasFvar_false b, and_assoc]
  | .proj _ _ e => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false e]

private theorem hasFvar_false_of_annot_zero {e e' : Expr .anon}
    (h : Ix.Kernel.Rules.Annot 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  (wscoped_zero_iff_hasFvar_false e').mp (annot_wscoped h ((wscoped_zero_iff_hasFvar_false e).mpr hfv))

/-- Generalization of `scopedHeader_sort_rulesJ` to any level-parameter list `ps` that is a
permutation of `List.range nl` (such as `recLps true (List.range nl₀) = nl₀ :: List.range nl₀`
for large eliminators): lifts positional `validate_expr_well_scoped` + `ensure_sort` on
`Core.posOf ps tyA` back to `tyA` at `ps` via `Decl.PosSortLift.of_perm`. -/
theorem scopedHeader_sort_rulesJ_perm {c : ScopedCtx} {Γ : Nat → KExpr}
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F} {ps : List LevelParam} {nl : Nat} {tyA : KExpr} {ty : SV}
    (hnl : nl < 4294967296)
    (hperm : ps.Perm (List.range nl))
    (hfv : tyA.hasFvar = false)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hhdr : ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h')
    (hty : ∀ nl' ty' ni nmin rules owner,
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty', np, ni, count, nmin, rules, .field 0, .field 0, owner, k] →
      nl' = .field (nl : F) ∧ ty' = ty)
    (hrep : Decl.TmExact c.κ 0 Γ h 0 (Core.posOf ps tyA) ty) :
    tyA.allLevelParamsDefined ps = true ∧
    ∃ stype u, rulesJ.infer c.env 0 tyA stype ∧ rulesJ.sort c.env 0 stype u := by
  have hlen : ps.length = nl := by simpa using hperm.length_eq
  have hpermLen : ps.Perm (List.range ps.length) := hlen.symm ▸ hperm
  obtain ⟨hdefPos, stype₀, u₀, hinf₀, hred₀⟩ :=
    scopedHeader_sort_rulesJ hnl hrc hef hlf hgood hhdr hty hrep
  have hdef : tyA.allLevelParamsDefined ps = true :=
    Decl.allLevelParamsDefined_of_posOf_perm hpermLen (hlen.symm ▸ hdefPos)
  let cvTmp : ConstantVal .anon := { name := .aux (.role .eq) .model, levelParams := ps, type := tyA }
  obtain ⟨stype, u, hinf, hred⟩ :=
    Decl.PosSortLift.of_perm (cv' := cvTmp) hstore hthm har hfv hpermLen stype₀ u₀ hinf₀ hred₀
  exact ⟨hdef, stype, u, hinf, hred⟩

theorem classStreamRecs_of_scopedRecSlots {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {rcs : List (RecShape .anon)} {tyAs : List (Expr .anon)}
    (hlen : rcs.length = tyAs.length)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hslots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      rcs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (a : ByteAddr) (nl : Nat),
        nl < 4294967296 ∧
        rcS.cvR.levelParams.Perm (List.range nl) ∧
        c.env.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann c.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve c.env = true ∧
        (∀ s, rulesJ.infer c.env 0 tyA s → ∃ u, rulesJ.sort c.env 0 s u) ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
            j a hStart hEnd ∧
          ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
            Heap.Extends hStart h →
            ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
            loadValue m₁ x = .ok ci →
            ci = .construct "KernelTypes::KConstantInfo" "Rec"
              [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
            ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
              (.field (j : F)) ci m₁ m₂ →
            nl' = .field (nl : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) :
    classStreamRecs (oracleOps T) (mkFEnv c.env) rcs =
      .ok ((rcs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) := by
  refine classStreamRecs_oracle_ok hT hlen fun j rcS tyA hrcS htyA => ?_
  obtain ⟨a, nl, hnl, hperm, hfresh, hres, hnproj, hlb, hnfv, hlpsDef, hann, hresA, hsortAll,
    hslot, hslotRep⟩ := hslots j rcS tyA hrcS htyA
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nl', ty, ni, nmin, rules, owner,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, hExt₀, _, _, evCi, hld, hci, hhdr, _⟩ := hslot
  obtain ⟨rfl, Γ, hrep⟩ := hslotRep ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi
    hExt₀ evCi hld hci hhdr
  have hrcM₁ : Core.RCRep c.t c.lim m₁ rc := hrc.mono (hExt₀.trans evCi.heap_extends)
  have htyShape : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (nl : F) ∧ ty'' = ty := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Value.construct.inj (hci.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  have hnfvA : tyA.hasFvar = false :=
    hasFvar_false_of_annot_zero (hT.ann _ _ _ _ hann) hnfv
  obtain ⟨hdefA, stype, _, hinf, _⟩ :=
    scopedHeader_sort_rulesJ_perm hnl hperm hnfvA hstore hthm har hrcM₁ hef hlf hgood hhdr htyShape hrep
  have hlpsNd : LevelParam.nodup rcS.cvR.levelParams = true :=
    levelParam_nodup_of_nodup (hperm.nodup_iff.mpr List.nodup_range)
  exact ⟨hfresh, hres, hnproj, hlpsNd, hlb, hnfv, hlpsDef, hann, hdefA, hresA,
    ⟨stype, hinf⟩, hsortAll⟩

/-! ## Section 4: Major checks → `recRulePlain`, `auxMajorRead`, and `tgtStoredRules` firing -/

private theorem allLevelParamsDefined_lowerBVars (n : Nat) (lps : List LevelParam) :
    ∀ (e : KExpr) (k : Nat),
      (e.lowerBVars n k).allLevelParamsDefined lps = e.allLevelParamsDefined lps
  | .bvar i, k => by simp [Expr.lowerBVars, Expr.allLevelParamsDefined]; split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars n lps f k, allLevelParamsDefined_lowerBVars n lps a k]
  | .lam t b _, k => by
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars n lps t k, allLevelParamsDefined_lowerBVars n lps b (k + 1)]
  | .forallE t b _, k => by
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars n lps t k, allLevelParamsDefined_lowerBVars n lps b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      allLevelParamsDefined_lowerBVars n lps t k, allLevelParamsDefined_lowerBVars n lps v k,
      allLevelParamsDefined_lowerBVars n lps b (k + 1)]
  | .proj _ _ e, k => by
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined, allLevelParamsDefined_lowerBVars n lps e k]

private theorem constsResolve_lowerBVars (env : Env .anon) (n : Nat) :
    ∀ (e : KExpr) (k : Nat),
      (e.lowerBVars n k).constsResolve env = e.constsResolve env
  | .bvar i, k => by simp [Expr.lowerBVars, Expr.constsResolve]; split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars env n f k, constsResolve_lowerBVars env n a k]
  | .lam t b _, k => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars env n t k, constsResolve_lowerBVars env n b (k + 1)]
  | .forallE t b _, k => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars env n t k, constsResolve_lowerBVars env n b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.lowerBVars, Expr.constsResolve,
      constsResolve_lowerBVars env n t k, constsResolve_lowerBVars env n v k,
      constsResolve_lowerBVars env n b (k + 1)]
  | .proj _ _ e, k => by
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars env n e k]

private theorem stripPis_wf_body {env : Env .anon} {lps : List LevelParam} :
    ∀ (m : Nat) {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.constsResolve env = true →
      e.allLevelParamsDefined lps = true →
      e.stripPis m = some (bs, body) →
      body.constsResolve env = true ∧ body.allLevelParamsDefined lps = true
  | 0, _, _, _, hcr, hlps, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    exact ⟨hcr, hlps⟩
  | m + 1, .forallE _ bo _, _, _, hcr, hlps, hst => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body'⟩, hst', heq⟩ := hst
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, rfl⟩ := heq
    simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hcr hlps
    exact stripPis_wf_body m hcr.2 hlps.1.2 hst'
  | _ + 1, .bvar _, _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, _, hst | _ + 1, .const _ _, _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, _, hst | _ + 1, .lit _, _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem getAppFn_allLevelParamsDefined {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps = true →
      e.getAppFn.allLevelParamsDefined lps = true
  | .app f _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppFn]
    exact getAppFn_allLevelParamsDefined h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem getAppArgs_wf {env : Env .anon} {lps : List LevelParam} :
    ∀ {e : KExpr}, e.constsResolve env = true → e.allLevelParamsDefined lps = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true ∧ a.allLevelParamsDefined lps = true
  | .app f a, hcr, hlps => by
    simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hcr hlps
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact getAppArgs_wf hcr.1 hlps.1 x hf
    · exact ⟨hcr.2, hlps.2⟩
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lam _ _ _, _, _
  | .forallE _ _ _, _, _ | .letE _ _ _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ =>
    fun _ hx => by simp [Expr.getAppArgs] at hx

/-- Pure kernel lemma: `Ix.Kernel.Tier.nestedPins` together with `constsResolve` and
`allLevelParamsDefined` yields `auxMajorRead = some (lvls, pins)` and `constsResolve` on every pin. -/
theorem auxMajorRead_of_nestedPins {env : Env .anon} {p : BlockShape .anon} {j cnP : Nat}
    {lps : List LevelParam} {tyA : KExpr} {lvls : List KLevel} {pins : List KExpr}
    (hnp : Ix.Kernel.Tier.nestedPins tyA (p.majorIdxAt j) (p.rulePrefixAt j) cnP = some (lvls, pins))
    (hty_cr : tyA.constsResolve env = true)
    (hty_lps : tyA.allLevelParamsDefined lps = true) :
    auxMajorRead p j cnP lps tyA = some (lvls, pins) ∧
    ∀ q ∈ pins, q.constsResolve env = true := by
  set mI := p.majorIdxAt j
  set rP := p.rulePrefixAt j
  unfold Ix.Kernel.Tier.nestedPins at hnp
  split at hnp
  · next hle =>
    cases hst : tyA.stripPis mI with
    | none => rw [hst] at hnp; exact nomatch hnp
    | some pair =>
      rcases pair with ⟨bs, body⟩
      rw [hst] at hnp
      cases hbo : body with
      | forallE dom cod bm =>
        rw [hbo] at hnp
        dsimp only at hnp
        cases hfn : dom.getAppFn with
        | const D ls =>
          rw [hfn] at hnp
          dsimp only at hnp
          split at hnp
          · next hcond =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnp)
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨⟨hlen, hlift⟩, hdrop⟩, hall⟩ := hcond
            obtain ⟨hrem_cr, hrem_lps⟩ := stripPis_wf_body mI hty_cr hty_lps (by rw [hst, hbo])
            simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hrem_cr hrem_lps
            have hfn_lps : ls.all (Level.allParamsDefined lps) = true := by
              have h := getAppFn_allLevelParamsDefined hrem_lps.1.1
              rw [hfn] at h
              exact h
            have hargs := getAppArgs_wf hrem_cr.1 hrem_lps.1.1
            have hpins_res : ∀ q ∈ (dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0),
                q.constsResolve env = true := by
              intro q hq
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
              exact (constsResolve_lowerBVars env (mI - rP) a 0).trans
                (hargs a (List.mem_of_mem_take ha)).1
            have hpins_all :
                ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                  (fun q => !q.hasFvar && q.looseBVarsBounded rP && true &&
                    q.allLevelParamsDefined lps) = true := by
              rw [List.all_eq_true] at hall ⊢
              intro q hq
              have hq0 := hall q hq
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
              have hql := (allLevelParamsDefined_lowerBVars (mI - rP) lps a 0).trans
                (hargs a (List.mem_of_mem_take ha)).2
              simp only [Bool.and_eq_true] at hq0 ⊢
              exact ⟨⟨hq0, trivial⟩, hql⟩
            refine ⟨?_, hpins_res⟩
            unfold auxMajorRead Expr.nestedRuleSyn
            rw [ite_eq_left hle, hst, hbo]
            dsimp only
            rw [hfn]
            exact ite_eq_left ⟨hlen, beq_iff_eq.mpr hlift, beq_iff_eq.mpr hdrop, hpins_all, hfn_lps⟩
          · exact nomatch hnp
        | _ => rw [hfn] at hnp; exact nomatch hnp
      | _ => rw [hbo] at hnp; exact nomatch hnp
  · exact nomatch hnp

private theorem evalBinOp_add_nat_val {a b : Nat} {v : SV}
    (ha : a + b < 18446744069414584321)
    (hop : evalBinOp .add (.field (a : F)) (.field (b : F)) = .ok v) :
    v = .field ((a + b : Nat) : F) ∧ ZMod.val ((a + b : Nat) : F) = a + b := by
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop, Nat.cast_add]
  exact ⟨rfl, by rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)]⟩

private theorem assert_first_args_are_param_bvars_tm {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {nP nF k_loc : Nat} (hlt : nP + nF < 18446744069414584321) :
    ∀ (rem i : Nat) {args : List KExpr} {pargs r : SV} {h h' : Heap F} {cs : List (Call F)},
      rem = nP - i →
      i ≤ nP →
      RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ 0 Γ h₀ k_loc X p₀) h args pargs →
      ObsFn Obs.W "KernelCheck::assert_first_args_are_param_bvars"
        [pargs, .field (nP : F), .field (nF : F), .field (i : F)] h r h' cs →
      h' = h ∧ args.take rem = (List.range rem).map (fun m => Expr.bvar (nF + nP - 1 - (i + m)))
  | 0, i, _, _, _, _, _, _, hrem, hle, _, ev => by
    have hi_eq : i = nP := by omega
    cases hi_eq.symm
    match Obs.«KernelCheck::assert_first_args_are_param_bvars».obs ev with
    | .n0 (he27 := hh) .. => exact ⟨hh, rfl⟩
    | .other (op17 := op) (hne29 := hne) .. =>
      rw [Decl.evalBinOp_sub_nat (Nat.le_refl nP) op, Nat.sub_self] at hne
      exact absurd rfl hne
  | rem + 1, i, _, _, _, _, _, _, hrem, hle, hargs, ev => by
    have hi_lt : i < nP := by omega
    match Obs.«KernelCheck::assert_first_args_are_param_bvars».obs ev with
    | .n0 (op17 := op) .. =>
      have hsub := Decl.evalBinOp_sub_nat hle op
      have h0 : (.field (((nP - i : Nat) : F)) : SV) = .field ((0 : Nat) : F) := hsub.symm
      have heq := Decl.nat_eq_of_field_eq_bounded (by omega) (by decide) h0
      omega
    | .other (ld44 := ld_cons) (ld73 := ld_bv)
        (op135 := op_add) (op127 := op_sub1) (op119 := op_sub2) (heq139 := heq_j)
        (op192 := op_inc) (ev153 := ev_rec) (he197 := hh) .. =>
      obtain ⟨arg, rest, rfl, harg, hrest⟩ := Lib.rep_cons_of_load hargs ld_cons
      obtain ⟨jf, rfl, hsmall, hbv⟩ := harg.bvar_of_load ld_bv
      rcases hbv with ⟨_, rfl⟩ | ⟨_, hd, _⟩
      · rw [Decl.evalBinOp_add_nat nF nP op_add] at op_sub1
        rw [Decl.evalBinOp_sub_nat (by omega : 1 ≤ nF + nP) op_sub1] at op_sub2
        rw [Decl.evalBinOp_sub_nat (by omega : i ≤ nF + nP - 1) op_sub2] at heq_j
        injection heq_j with hjf
        have hj_val : ZMod.val jf = nF + nP - 1 - i := by
          have hcast : (((ZMod.val jf : Nat) : F) : F) = (((nF + nP - 1 - i : Nat) : F) : F) := by
            simpa using hjf
          have h1 : ZMod.val jf < 18446744069414584321 := Nat.lt_trans hsmall (by decide)
          have h2 : nF + nP - 1 - i < 18446744069414584321 := by omega
          have hz1 : ZMod.val ((ZMod.val jf : Nat) : F) = ZMod.val jf := ZMod.val_natCast_of_lt h1
          have hz2 : ZMod.val ((nF + nP - 1 - i : Nat) : F) = nF + nP - 1 - i :=
            ZMod.val_natCast_of_lt h2
          rw [← hz1, hcast, hz2]
        rw [Decl.evalBinOp_add_one i op_inc] at ev_rec
        obtain ⟨hh_rec, htake⟩ := assert_first_args_are_param_bvars_tm hlt rem (i + 1)
          (by omega) (by omega) hrest ev_rec
        refine ⟨hh.trans hh_rec, ?_⟩
        rw [List.take_succ_cons, hj_val, htake, List.range_succ_eq_map]
        simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro m _
        congr 1
        omega
      · omega

private theorem getAppFn_mkAppN (h : KExpr) :
    ∀ (As : List KExpr), (Expr.mkAppN h As).getAppFn = h.getAppFn
  | [] => rfl
  | a :: rest => getAppFn_mkAppN (.app h a) rest

private theorem rec_major_pins_exact_lvls {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {tyA : KExpr} {rP ni : Nat} {ty target actualLevels pins : SV} {h h₁ : Heap F}
    {cs : List (Call F)}
    (hrP_ni : rP + ni < 549755813888)
    (hrep : Decl.TmExact κ 0 Γ h 0 tyA ty)
    (ev : ObsFn Obs.W "KernelModeled::rec_major_pins"
      [ty, .field (rP : F), .field (ni : F)] h (.tuple [target, actualLevels, pins]) h₁ cs) :
    ∃ bs dom body bm D lvls,
      tyA.stripPis (rP + ni) = some (bs, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      RepKLevelList h₁ lvls actualLevels := by
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (op37 := op_mi) (ev14 := ev_peel) (ld51 := ld_fa) (ev89 := ev_sp) (ld122 := ld_c)
      (ev157 := ev_ci) (ev270 := ev_len) (ev324 := ev_drop) (ev309 := ev_idx)
      (he359 := hr) (ev399 := ev_take) (ev385 := ev_low) (he423 := hh) .. =>
    subst hh
    injection hr with htl
    simp only [List.cons.injEq, and_true] at htl
    obtain ⟨rfl, rfl, rfl⟩ := htl
    obtain ⟨hv_mi, _⟩ := evalBinOp_add_nat_val (by omega) op_mi
    rw [hv_mi] at ev_peel
    obtain ⟨hEqPeel, bs, rem, hstrip, _, hrem⟩ :=
      Decl.peel_n_foralls_exact_spec (rP + ni) hrP_ni hrep ev_peel
    subst hEqPeel
    rw [Nat.zero_add] at hrem
    obtain ⟨dom, body, ℓ_maj, rfl, hdom, _, _⟩ := hrem.forallE_of_load ld_fa
    obtain ⟨hd, sp, H, As, htup, hH, _, hdom_eq⟩ := Decl.collect_spine_exact_spec hdom ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨a_ind, lvls, rfl, _, rlvls⟩ := hH.const_of_load ld_c
    have hfn : dom.getAppFn = .const (κ (ixAddr a_ind)) lvls := by
      rw [hdom_eq, getAppFn_mkAppN]
      rfl
    have ext : Heap.Extends _ h₁ :=
      ev_ci.heap_extends.trans <| ev_len.heap_extends.trans <| ev_drop.heap_extends.trans <|
        ev_idx.heap_extends.trans <| ev_take.heap_extends.trans ev_low.heap_extends
    exact ⟨bs, dom, body, Core.bmeta ℓ_maj, κ (ixAddr a_ind), lvls, hstrip, hfn, rlvls.mono ext⟩

private theorem stripPis_instLP (ps : List LevelParam) (us : List Level) :
    ∀ (n : Nat) (e : Expr .anon) (bs : List (Expr .anon × BinderMeta)) (rem : Expr .anon),
      e.stripPis n = some (bs, rem) →
      (e.instantiateLevelParams ps us).stripPis n =
        some (bs.map (fun b => (b.1.instantiateLevelParams ps us,
          { b.2 with pw := Level.substPW ps us b.2.pw })),
          rem.instantiateLevelParams ps us)
  | 0, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n + 1, .forallE t b bm, bs, rem, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', rem'⟩, hsp, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [Expr.instantiateLevelParams, Expr.stripPis, stripPis_instLP ps us n b bs' rem' hsp,
      Option.map_some, List.map_cons]
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar .., _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const .., _, _, h | _ + 1, .app .., _, _, h | _ + 1, .lam .., _, _, h
  | _ + 1, .letE .., _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj .., _, _, h => by
    simp [Expr.stripPis] at h

private theorem getAppFn_instLP (ps : List LevelParam) (us : List Level) :
    ∀ (e : Expr .anon),
      (e.instantiateLevelParams ps us).getAppFn = (e.getAppFn).instantiateLevelParams ps us
  | .app f _ => getAppFn_instLP ps us f
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _
  | .proj .. => rfl

/-- Member-branch major check from `ScopedMajorFacts` (`aux = .field 0`): extracts `stripPis`,
head constant with expected levels (mapped back from positional circuit levels via `hperm`),
and parameter bvar prefix `(mI - 1 - k)` for `recRulePlain_of_major`. -/
theorem memberMajor_of_scopedMajor {c : ScopedCtx}
    {calls : List (Call F)} {ty expected args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat} {ps : List LevelParam} {tyA : KExpr} {expLvls : List KLevel}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hperm : ps.Perm (List.range ps.length))
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf ps tyA) ty)
    (hrepEx : Decl.TmExact c.κ 0 Core.FireAux.Γ₀ h 0 (Core.posOf ps tyA) ty)
    (hlvls : RepKLevelList h expLvls levels)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected (.field 0) args levels h h') :
    let rP := np + nmot + nmin
    let mI := rP + ni
    np ≤ rP ∧ rP ≤ mI ∧
    ∃ bs dom body bm D,
      tyA.stripPis mI = some (bs, .forallE dom body bm) ∧
      dom.getAppFn =
        .const D (expLvls.map (Level.subst (List.range ps.length) (ps.map .param))) ∧
      dom.getAppArgs.take np = (List.range np).map (fun k => Expr.bvar (mI - 1 - k)) := by
  obtain ⟨s1, rP_sv, mm_sv, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄, csP, csL, csLo,
    op1, op2, hsubP, evP, heqT, _, evL, opMM, hsubLo, evLo, hbranch⟩ := hmaj
  obtain ⟨rfl, _⟩ := evalBinOp_add_nat_val (a := np) (b := nmot) (by omega) op1
  obtain ⟨rfl, _⟩ := evalBinOp_add_nat_val (a := np + nmot) (b := nmin) (by omega) op2
  obtain ⟨rfl, _⟩ := evalBinOp_add_nat_val (a := nmot) (b := nmin) (by omega) opMM
  set rP := np + nmot + nmin
  set mI := rP + ni
  have hmI_F : (mI : F) = (rP : F) + (ni : F) := by simp [mI, Nat.cast_add]
  obtain ⟨x_iaddr, x_ilvls, v358, lvlsNP, pinsList, htup, _, hnp, _, hpinsRep⟩ :=
    Core.FireCompareAux.rec_major_pins_spec c evP (hgood.sub hsubP) (scoped_ih hef hlf csP)
      hrepPos hmI_F (by omega) (by omega)
  injection htup with htl
  simp only [List.cons.injEq, and_true] at htl
  obtain ⟨rfl, rfl, rfl⟩ := htl
  obtain ⟨bs', dom', body', bm', D, lvlsEx, hstripEx', hfnEx', rlvlsEx⟩ :=
    rec_major_pins_exact_lvls (by omega) hrepEx evP
  have ext12 : Heap.Extends h₁ h₂ := heqT.choose_spec.heap_extends
  have extH2 : Heap.Extends h h₂ := evP.heap_extends.trans ext12
  obtain ⟨hlvls_eq, rfl⟩ := Decl.level_list_struct_eq_one (rlvlsEx.mono ext12) (hlvls.mono extH2) evL
  subst hlvls_eq
  set bs := bs'.map (fun b => (b.1.instantiateLevelParams (List.range ps.length) (ps.map .param),
    { b.2 with pw := Level.substPW (List.range ps.length) (ps.map .param) b.2.pw }))
  set dom := dom'.instantiateLevelParams (List.range ps.length) (ps.map .param)
  set body := body'.instantiateLevelParams (List.range ps.length) (ps.map .param)
  set bm : BinderMeta := { bm' with pw := Level.substPW (List.range ps.length) (ps.map .param) bm'.pw }
  have hstripEx : tyA.stripPis mI = some (bs, .forallE dom body bm) := by
    have h1 := stripPis_instLP (List.range ps.length) (ps.map .param) mI (Core.posOf ps tyA)
      bs' (.forallE dom' body' bm') hstripEx'
    rw [Decl.posOf_perm_inv hperm tyA] at h1
    simpa [bs, dom, body, bm, Expr.instantiateLevelParams] using h1
  have hfnEx : dom.getAppFn =
      .const D (lvlsEx.map (Level.subst (List.range ps.length) (ps.map .param))) := by
    simp only [dom, getAppFn_instLP, hfnEx', Expr.instantiateLevelParams]
  have hpins2 : c.tmlk 0 Core.FireAux.Γ₀ (np + (nmot + nmin)) h₃
      (pinsList.map (Core.posOf ps)) pins := by
    have hdepth : rP = np + (nmot + nmin) := by omega
    rw [← hdepth]
    exact Core.FireCompareAux.tmlk_mono c ext12 hpinsRep
  obtain ⟨hlow_props, hlow_rep⟩ :=
    Core.FireCompareAux.lower_pins_spec c (ps := ps) (rP := np) (nI := nmot + nmin) (by omega)
      pinsList (hgood.sub hsubLo) (scoped_ih hef hlf csLo) hpins2 evLo
  rcases hbranch with ⟨_, rB, csB, _, evB⟩ | ⟨hne, _⟩
  · obtain ⟨_, htake_low⟩ :=
      assert_first_args_are_param_bvars_tm (nP := np) (nF := 0) (by omega)
        np 0 (by omega) (Nat.zero_le _) hlow_rep evB
    simp only [Nat.zero_add] at htake_low
    have hlow_pos_eq :
        ((pinsList.map (Expr.lowerBVars (nmot + nmin) 0)).take np).map (Core.posOf ps) =
        (List.range np).map (fun m => Expr.bvar (np - 1 - m)) := by
      simpa only [List.map_take] using htake_low
    have hlow_eq :
        (pinsList.map (Expr.lowerBVars (nmot + nmin) 0)).take np =
        (List.range np).map (fun m => Expr.bvar (np - 1 - m)) := by
      apply List.ext_getElem
      · have h1 := congrArg List.length hlow_pos_eq
        simpa [List.length_map] using h1
      · intro k hlt1 hlt2
        have hget := congrArg (fun l => l[k]?) hlow_pos_eq
        rw [List.getElem?_eq_getElem (by simpa using hlt1),
            List.getElem?_eq_getElem (by simpa using hlt2)] at hget
        simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hget
        simpa [List.getElem_map, List.getElem_range] using Core.FireAux.bvar_of_posOf hget
    -- Unpack `nestedPins` to relate `pinsList` to `dom.getAppArgs`
    unfold Ix.Kernel.Tier.nestedPins at hnp
    rw [ite_eq_left (by omega : rP ≤ mI), hstripEx] at hnp
    dsimp only at hnp
    rw [hfnEx] at hnp
    dsimp only at hnp
    split at hnp
    · next hcond =>
      obtain ⟨_, hpins_eq⟩ := Prod.mk.inj (Option.some.inj hnp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨hlen_args, hlift_args⟩, _⟩, _⟩ := hcond
      have hlen_pins : np ≤ pinsList.length := by
        have h1 := congrArg List.length hlow_eq
        simp only [List.length_take, List.length_map, List.length_range] at h1
        omega
      have hdiff_ni : mI - rP = ni := by omega
      have htake_as : dom.getAppArgs.take np =
          (List.range np).map (fun k => Expr.bvar (mI - 1 - k)) := by
        have hnp_le_args : np ≤ dom.getAppArgs.length := by omega
        apply List.ext_getElem
        · simp only [List.length_take, List.length_map, List.length_range]; omega
        · intro k hlt1 hlt2
          simp only [List.length_map, List.length_range] at hlt2
          simp only [List.getElem_take, List.getElem_map, List.getElem_range]
          have hk_pins : k < pinsList.length := by omega
          have hpin_k_mem : pinsList[k] ∈ pinsList := List.getElem_mem hk_pins
          have hget_low := congrArg (fun l => l[k]?) hlow_eq
          rw [List.getElem?_eq_getElem (by simp [List.length_take, List.length_map]; omega),
              List.getElem?_eq_getElem (by simp; omega)] at hget_low
          simp only [List.getElem_take, List.getElem_map, List.getElem_range, Option.some.injEq] at hget_low
          have hpin_k : pinsList[k] = Expr.bvar (rP - 1 - k) := by
            have h1 := (hlow_props pinsList[k] hpin_k_mem).1
            rw [hget_low] at h1
            simp only [Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte] at h1
            rw [← h1]; congr 1; omega
          have hget_lift := congrArg (fun l => l[k]?) hlift_args
          have hk_take_p : k < (dom.getAppArgs.take pinsList.length).length := by
            rw [List.length_take]; omega
          rw [List.getElem?_eq_getElem hk_take_p,
              List.getElem?_eq_getElem (by rw [List.length_map, List.length_map, List.length_take]; omega)] at hget_lift
          simp only [List.getElem_take, List.getElem_map, Option.some.injEq] at hget_lift
          have hpin_eq_k : ((dom.getAppArgs.take pinsList.length).map (Expr.lowerBVars (mI - rP) 0))[k]'(by
              rw [List.length_map, List.length_take]; omega) = pinsList[k] := by
            have hg := congrArg (fun l => l[k]?) hpins_eq
            rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_take]; omega),
                List.getElem?_eq_getElem hk_pins] at hg
            exact Option.some.inj hg
          simp only [List.getElem_map, List.getElem_take] at hpin_eq_k
          rw [hpin_eq_k, hpin_k] at hget_lift
          simp only [Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte] at hget_lift
          rw [hget_lift]; congr 1; omega
      exact ⟨by omega, by omega, bs, dom, body, bm, D, hstripEx, hfnEx, htake_as⟩
    · exact nomatch hnp
  · exact absurd rfl hne

/-- Auxiliary-branch major check from `ScopedMajorFacts`: extracts
`auxMajorRead p j cnP lps tyA = some (lvls, pins)` and `constsResolve` on every lowered pin. -/
theorem auxMajor_of_scopedMajor {c : ScopedCtx}
    {calls : List (Call F)} {p : BlockShape .anon} {j cnP : Nat}
    {ty expected aux args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat} {ps : List LevelParam} {tyA : KExpr}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hrP_eq : p.rulePrefixAt j = np + nmot + nmin)
    (hmI_eq : p.majorIdxAt j = np + nmot + nmin + ni)
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf ps tyA) ty)
    (hty_cr : tyA.constsResolve c.env = true)
    (hty_lps : tyA.allLevelParamsDefined ps = true)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected aux args levels h h')
    (hcnP : ∀ lvls pins,
      Ix.Kernel.Tier.nestedPins tyA (p.majorIdxAt j) (p.rulePrefixAt j) pins.length = some (lvls, pins) →
      pins.length = cnP) :
    ∃ lvls pins,
      auxMajorRead p j cnP ps tyA = some (lvls, pins) ∧
      ∀ q ∈ pins, q.constsResolve c.env = true := by
  obtain ⟨s1, rP_sv, mm_sv, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄, csP, _, _,
    op1, op2, hsubP, evP, _⟩ := hmaj
  obtain ⟨rfl, _⟩ := evalBinOp_add_nat_val (a := np) (b := nmot) (by omega) op1
  obtain ⟨rfl, _⟩ := evalBinOp_add_nat_val (a := np + nmot) (b := nmin) (by omega) op2
  have hmI_F : ((p.majorIdxAt j : Nat) : F) = ((p.rulePrefixAt j : Nat) : F) + (ni : F) := by
    rw [hmI_eq, hrP_eq, Nat.cast_add]
  rw [← hrP_eq] at evP
  obtain ⟨_, _, _, lvls, pinsList, _, _, hnp, _, _⟩ :=
    Core.FireCompareAux.rec_major_pins_spec c evP (hgood.sub hsubP) (scoped_ih hef hlf csP)
      hrepPos hmI_F (by omega) (by omega)
  have hlen : pinsList.length = cnP := hcnP lvls pinsList hnp
  rw [hlen] at hnp
  obtain ⟨hread, hres⟩ := auxMajorRead_of_nestedPins hnp hty_cr hty_lps
  exact ⟨lvls, pinsList, hread, hres⟩

/-- Firing (`rl.fire ≠ .inert`) for all `tgtStoredRules` at slot `j` from `ScopedMajorFacts`. -/
theorem tgtStoredRules_fire_ne_inert_of_scopedMajor {c : ScopedCtx}
    {calls : List (Call F)} {p : BlockShape .anon} {j : Nat}
    {cv : ConstantVal .anon} {M : TargetMajor .anon} {rhss : List (Expr .anon)}
    {ty expected aux args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hperm : cv.levelParams.Perm (List.range cv.levelParams.length))
    (hrP_eq : p.rulePrefixAt j = np + nmot + nmin)
    (hmI_eq : p.majorIdxAt j = np + nmot + nmin + ni)
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf cv.levelParams cv.type) ty)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected aux args levels h h')
    (hmemBranch : ∀ m, M.member = some m →
      aux = .field 0 ∧ M.nPc = np ∧
      Decl.TmExact c.κ 0 Core.FireAux.Γ₀ h 0 (Core.posOf cv.levelParams cv.type) ty ∧
      ∃ expLvls, RepKLevelList h expLvls levels ∧
        ∀ ct ∈ M.ctors, ct.1.levelParams.map Level.param =
          expLvls.map (Level.subst (List.range cv.levelParams.length)
            (cv.levelParams.map Level.param)))
    (hauxBranch : M.member = none →
      cv.type.constsResolve c.env = true ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      ∀ lvls pins,
        Ix.Kernel.Tier.nestedPins cv.type (p.majorIdxAt j) (p.rulePrefixAt j) pins.length = some (lvls, pins) →
        pins.length = M.nPc) :
    ∀ rl ∈ tgtStoredRules c.env.find? (·.constsResolve c.env) cv (p.majorIdxAt j) (p.rulePrefixAt j) M rhss,
      rl.fire ≠ .inert := by
  refine tgtStoredRules_fire_ne_inert_of_ordinary ?_ ?_
  · intro m hm
    obtain ⟨rfl, hnPc, hrepEx, expLvls, hlvls, hctLvls⟩ := hmemBranch m hm
    obtain ⟨h1, h2, bs, dom, body, bm, D, hstrip, hfn, hargs⟩ :=
      memberMajor_of_scopedMajor hef hlf hgood hbound hperm hrepPos hrepEx hlvls hmaj
    refine ⟨by omega, by omega, bs, dom, body, bm, D, by rwa [hmI_eq], ?_, ?_⟩
    · intro ct hct
      rw [hfn, hctLvls ct hct]
    · rw [hnPc, hmI_eq]
      exact hargs
  · intro hm
    obtain ⟨hcr, hlps, hcnP⟩ := hauxBranch hm
    obtain ⟨lvls, pins, hread, hres⟩ :=
      auxMajor_of_scopedMajor hef hlf hgood hbound hrP_eq hmI_eq hrepPos hcr hlps hmaj hcnP
    exact ⟨cv.type, lvls, pins, rfl, hread, hres⟩

/-! ## Section 5: `checkBlockRec` and `checkStoredRecs` from `ScopedRecSlotFacts`, `ReadsBlock`, and `DeclaredElimination` -/

theorem checkBlockRec_of_scopedRecSlots {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {p : BlockParts .anon} {nested : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {data : List Member} {es : List Eliminator} {nl delta : Nat}
    {cvTas cvGs : List (ConstantVal .anon)} {tyAs : List (Expr .anon)}
    {ctors : List (List (ClassCtor .anon))} {formerTysC : List (Expr .anon)}
    {pre : List (Expr .anon × BinderMeta)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmembers : p.toBlockShape.members = data.map Member.shape)
    (hrecsLen : p.toBlockShape.recs.length = es.length)
    (htyAsLen : p.toBlockShape.recs.length = tyAs.length)
    (hlps : p.toBlockShape.lps = List.range nl)
    (hlarge : p.toBlockShape.large = (delta == 1))
    (helimParam : delta = 1 → p.toBlockShape.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rcS ∈ p.toBlockShape.recs,
      rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hunres : ∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false)
    (hown : (p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
      List.range p.toBlockShape.k)
    (hnd : (p.toBlockShape.recs.map (·.cvR.name)).Nodup)
    (hlargeRes : ∀ m u d, data[0]? = some m → EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hstreamSlots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
      p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
      ∃ (slotAddr : ByteAddr),
        rcS.cvR.levelParams.length < 4294967296 ∧
        c.env.find? rcS.cvR.name = none ∧
        reservedBasisNames.contains rcS.cvR.name = false ∧
        rcS.cvR.name.isProjFnShape = false ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.hasFvar = false ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        T.ann c.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve c.env = true ∧
        (∀ s, rulesJ.infer c.env 0 tyA s → ∃ u, rulesJ.sort c.env 0 s u) ∧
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
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty)
    (hnfs : classesNfs (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hctors : classesCtors (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors)
    (hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum)
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv c.env) cvTas) = .ok formerTysC)
    (hpre : (⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
      some pre)
    (hrecTys : classRecTysOk (oracleOps T) (mkFEnv c.env)
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      p.toBlockShape.k p.toBlockShape.recs
      ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
      rd.recCls = .ok cvGs)
    (hrules : classRecsRulesOk (oracleOps T) .plain (mkFEnv c.env)
      (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv c.env))
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      (classRecOf rd.recCls cvGs)
      (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
      cvGs rd.recCls = .ok out)
    (hmajorSlots : ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some entry →
      ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
        (np_n nmot_n nmin_n ni_n : Nat),
        np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
        p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
        p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
        c.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
        ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
          (.field (ni_n : F)) expected aux args levels hm hm' ∧
        (∀ m, entry.2.1.member = some m →
          aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
          Decl.TmExact c.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
          ∃ expLvls, RepKLevelList hm expLvls levels ∧
            ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
              expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                (entry.1.levelParams.map Level.param))) ∧
        (entry.2.1.member = none →
          entry.1.type.constsResolve c.env = true ∧
          entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
          ∀ lvls pins,
            Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
              (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
            pins.length = entry.2.1.nPc)) :
    checkBlockRec (oracleOps T) c.env p nested params tbl rd Ms (Declared.block data es) cvTas = .ok out := by
  have _ := readsBlock_recParams hread
  have hstream := classStreamRecs_of_scopedRecSlots hT htyAsLen hstore hthm har hrc hef hlf hgood
    (fun j rcS tyA hrcS htyA => by
      obtain ⟨slotAddr, hnl, rest⟩ := hstreamSlots j rcS tyA hrcS htyA
      have hrcPerm : rcS.cvR.levelParams.Perm (List.range rcS.cvR.levelParams.length) := by
        rw [hrecParams rcS (List.mem_of_getElem? hrcS)]
        exact recLps_perm_range_br (delta == 1) nl
      exact ⟨slotAddr, rcS.cvR.levelParams.length, hnl, hrcPerm, rest⟩)
  have hdata0 : ∃ m0, data[0]? = some m0 := by
    obtain ⟨m, _, _, hm0, _⟩ := helim
    exact ⟨m, hm0⟩
  have hk : 0 < p.toBlockShape.k := by
    obtain ⟨m0, hm0⟩ := hdata0
    unfold BlockShape.k
    rw [hmembers, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hm0).1 |> Nat.zero_lt_of_lt
  have hpins := targetRecPins_of_ordinary hdata0 hmembers hrecsLen hlps hlarge helimParam hdelta
    hrecParams hunres hown hnd
  have helimOk := blockLargeElimAllowed_of_declaredElim
    (nested := nested || Ms.any (·.member.isNone)) helim hlargeRes
  have hgen := genRecCheck_oracle_ok hpins hstream hk helimOk hnfs hctors hminors hformers
    hpre hrecTys hrules
  have hrecTysRun := classRecTysOk_run hrecTys
  have hrulesRun := classRecsRulesOk_run hrules
  refine checkBlockRec_oracle_ok hgen fun j entry hentry => ?_
  obtain ⟨ty, expected, aux, args, levels, hm, hm', np_n, nmot_n, nmin_n, ni_n,
    hbound, hrP_eq, hmI_eq, hrepPos, hmaj, hmemB, hauxB⟩ := hmajorSlots j entry hentry
  have hEntryPerm : entry.1.levelParams.Perm (List.range entry.1.levelParams.length) := by
    have hjOut : j < out.length := (List.getElem?_eq_some_iff.mp hentry).1
    have hjR : j < p.toBlockShape.recs.length := by
      have h1 := hrulesRun.1
      have h2 := hrecTysRun.1
      omega
    obtain ⟨c0, cvG, hc0, hG0, ⟨T0⟩⟩ := hrecTysRun.2 j _ (List.getElem?_eq_getElem hjR)
    obtain ⟨rhss0, ho0, _⟩ := hrulesRun.2 j cvG c0 hG0 hc0
    obtain rfl : entry = (cvG, _, rhss0) := Option.some.inj (hentry.symm.trans ho0)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcvEq⟩ := classConstOk_inv T0.hcv
    have hlpEq : cvG.levelParams = p.toBlockShape.recs[j].cvR.levelParams := by
      simpa using congrArg ConstantVal.levelParams hcvEq
    rw [hlpEq, hrecParams _ (List.getElem_mem hjR)]
    exact recLps_perm_range_br (delta == 1) nl
  exact tgtStoredRules_fire_ne_inert_of_scopedMajor hef hlf hgood hbound hEntryPerm hrP_eq hmI_eq
    hrepPos hmaj hmemB hauxB

theorem checkStoredRecs_of_scopedRecSlots {c : ScopedCtx}
    {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (h1 : es.length = out.length)
    (h2 : out.length = out'.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ ct ∈ g.2.1.ctors, ∀ TKey cv caps, c.env.find? TKey = some (.indInfo cv caps) → caps.ruleK = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g → out'[j]? = some g' →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.2.length ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
      ∃ sh ty rhss,
        g' = ({ g.1 with type := ty }, g.2.1, rhss) ∧
        storedRecShape p rd j g.2.1 = some sh ∧
        leanRecEq c.env.find? g.1.levelParams { sh with lets := blockHasLet p } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (ty, rhss) ∧
        (g.2.1.member.isNone = true →
          auxMajorRead p j g.2.1.nPc g.1.levelParams ty =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) ∧
        (blockHasLet p = true →
          g.2.1.member.isSome = true ∧
          checkStoredLets c.env.find? p rd g.2.1.ctors e.type (e.rules.map (·.rhs)) = true)) :
    checkStoredRecs (m := CheckM .anon) c.env.find? p rd (Declared.block data es) out = .ok out' := by
  have _ := readsBlock_recParams hread
  have _ := helim
  exact checkStoredRecs_of_ordinary h1 h2 hnoK hslots

/-! ## Section 6: `ScopedProjectionFieldCheck` → `fieldTypeAt` + `rulesJ` + `checkBlockTables` -/

/-- From a call-tracked `ScopedProjectionFieldCheck` at a store-consistent `ScopedCtx`, extracts
the `j`-th projected field domain `FT` via `fieldTypeAt` together with its `rulesJ.infer` and
`rulesJ.sort` certificates. -/
theorem projectionField_sort_rulesJ {c : ScopedCtx} {Γ : Nat → KExpr} {d j : Nat}
    {calls : List (Call F)} {rc block idx addr after ctx : SV} {h h' : Heap F}
    {T : KExpr} {a : ByteAddr}
    (hd : 0 < d)
    (hj : j < 18446744069414584321)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hty : Core.TypesRep c.κ Γ h d ctx)
    (hsc : Core.GhostScoped Γ d)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hT : Core.Tm c.κ d Γ h 0 T after)
    (ha : AddressRef h a addr)
    (hres : c.κ (ixAddr a) ≠ Core.unresolvedKey)
    (hperm : Core.ProjPermitted c.κ (ixAddr a))
    (hproj : ScopedProjectionFieldCheck calls rc block idx addr after ctx j h h') :
    ∃ FT stype u ℓ sOut,
      Core.Specs.Infer.fieldTypeAt (c.κ (ixAddr a)) (.fvar (d - 1) (Γ (d - 1))) j 0 T = some FT ∧
      rulesJ.infer c.env d FT stype ∧
      rulesJ.sort c.env d stype u ∧
      RepKLevel h' ℓ sOut ∧
      Core.LvEq u ℓ := by
  obtain ⟨h₁, h₂, h₃, h₄, selfAddr, domain, gOut, sOut, csPeel, csGuard, csSort,
    he1, hcell, hsubPeel, evPeel, _, evGuard, hsubSort, evSort, he4⟩ := hproj
  have hself : Core.Tm c.κ d Γ h₁ 0 (.fvar (d - 1) (Γ (d - 1))) (.ptr (.enum kexprEnum) selfAddr) :=
    tm_bvar0_of_cell hd hcell
  obtain ⟨FT, hFT, hfield⟩ :=
    peel_field_loop_scoped hj hef hlf (hgood.sub hsubPeel) (hT.mono he1)
      (Bytes.repAddressRef_heapMono₂ addrTy he1 ha) hres hperm hself evPeel
  have ext13 : Heap.Extends h h₃ := he1.trans (evPeel.heap_extends.trans evGuard.heap_extends)
  have ext23 : Heap.Extends h₂ h₃ := evGuard.heap_extends
  obtain ⟨stype, u, ℓ, hinf, hred, hrepL, hlvEq⟩ :=
    ensure_sort_rulesJ (hrc.mono ext13) (hty.mono ext13) hsc hef hlf (hgood.sub hsubSort)
      evSort (hFT.mono ext23)
  exact ⟨FT, stype, u, ℓ, sOut, hfield, hinf, hred, hrepL.mono he4, hlvEq⟩

/-- Structure projection-table installation `checkBlockTables` at a store-consistent `ScopedCtx`,
combining `Declared.Returns`, `NonAuxKey` (no pre-existing `.aux` keys), and per-field
`ScopedProjectionFieldCheck` verification. -/
theorem checkBlockTables_of_scopedProj {c : ScopedCtx} {calls : List (Call F)}
    {p : BlockShape .anon}
    {entries : List (MemberShape .anon × List (ConstantVal .anon × Nat) ×
      List (List Level) × Level)}
    (hnd : (entries.map (·.1.cvT.name)).Nodup)
    (hfreshAux : ∀ e ∈ entries,
      (∀ j, c.env.find? (projFnName e.1.cvT.name j) = none) ∧
      c.env.find? (projTableName e.1.cvT.name) = none)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hstruct : ∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
      (sorts : List Level) (s : Level),
      (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
      (∃ nl, Declared.Returns (p.nP + cA.2) cA.1.type ms.cvT.name nl) ∧
      cA.1.type.hasFvar = false ∧
      cA.1.type.allLevelParamsDefined p.lps = true ∧
      cA.1.type.constsResolve c.env = true ∧
      cA.1.type.looseBVarsBounded 0 = true ∧
      (c.env.find? ms.cvT.name).isSome = true ∧
      (∀ j < cA.2,
        ∃ (Γ : Nat → KExpr) (d : Nat) (rc block idx addr after ctx : SV)
          (h h' : Heap F) (T : KExpr) (a : ByteAddr),
          0 < d ∧
          j < 18446744069414584321 ∧
          Core.RCRep c.t c.lim h rc ∧
          Core.TypesRep c.κ Γ h d ctx ∧
          Core.GhostScoped Γ d ∧
          Core.Tm c.κ d Γ h 0 T after ∧
          AddressRef h a addr ∧
          c.κ (ixAddr a) ≠ Core.unresolvedKey ∧
          Core.ProjPermitted c.κ (ixAddr a) ∧
          ScopedProjectionFieldCheck calls rc block idx addr after ctx j h h')) :
    (∃ env₂, checkBlockTables (m := CheckM .anon) p entries c.env = .ok env₂) ∧
    (∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
      (sorts : List Level) (s : Level),
      (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
      ∀ j < cA.2,
        ∃ (d : Nat) (Γ : Nat → KExpr) (a : ByteAddr) (T FT stype : KExpr) (u : KLevel),
          Core.Specs.Infer.fieldTypeAt (c.κ (ixAddr a)) (.fvar (d - 1) (Γ (d - 1))) j 0 T = some FT ∧
          rulesJ.infer c.env d FT stype ∧
          rulesJ.sort c.env d stype u) := by
  constructor
  · refine checkBlockTables_of_ordinary hnd hfreshAux fun ms cA sorts s hmem hz => ?_
    obtain ⟨⟨nl, hret⟩, hnfv, hlps, hres, hlb, hfind, _⟩ := hstruct ms cA sorts s hmem hz
    exact ⟨stripPis_isSome_of_returns hret, hnfv, hlps, hres, hlb, hfind⟩
  · intro ms cA sorts s hmem hz j hj
    obtain ⟨_, _, _, _, _, _, hfields⟩ := hstruct ms cA sorts s hmem hz
    obtain ⟨Γ, d, rc, block, idx, addr, after, ctx, h, h', T, a,
      hd, hjLt, hrc, hty, hsc, hT, ha, hres, hperm, hproj⟩ := hfields j hj
    obtain ⟨FT, stype, u, _, _, hfield, hinf, hred, _, _⟩ :=
      projectionField_sort_rulesJ hd hjLt hrc hty hsc hef hlf hgood hT ha hres hperm hproj
    exact ⟨d, Γ, a, T, FT, stype, u, hfield, hinf, hred⟩

#guard_kernel_axioms IxVM_A.Ordinary.scoped_ih [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.typesRep_of_cell_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tm_bvar0_of_cell [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ensure_sort_rulesJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peel_field_loop_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedHeaderFacts.toGeneratedHeaderFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_generated_header [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedMajorFacts.toGeneratedMajorFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_generated_major [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedCanonicalRulesFacts.toCanonicalRulesFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_canonical_rules_at_pos [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedRecSlotFacts.toGeneratedRecSlotFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_generated_recs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedProjectionFieldCheck.toProjectionFieldCheck [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_projection_fields [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.generatedHeader_wellScoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedHeader_sort_rulesJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classStreamRecs_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxMajorRead_of_nestedPins [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memberMajor_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxMajor_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tgtStoredRules_fire_ne_inert_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockRec_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.projectionField_sort_rulesJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTables_of_scopedProj [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
