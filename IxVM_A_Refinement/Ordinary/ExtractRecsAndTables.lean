import IxVM_A_Refinement.Ordinary.RecsAndTablesRun
import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxVM_A_Refinement.Ordinary.WireBlock
import IxVM_A_Refinement.Ordinary.ElimDeclared
import IxVM_A_Refinement.Ordinary.SlotRules
import IxVM_A_Refinement.Ordinary.CanonicalMinor
import IxVM_A_Refinement.Ordinary.OriginalVisits

/-! # Extracting recursor, stored-recursor, rule-firing, and projection-table hypotheses

Connects observed `KernelModeled::check_generated_recs` (`check_generated_header`,
`check_generated_major`, `KernelCheck::canonical_rules_at_pos`) and
`KernelModeled::check_projection_fields` calls—together with `Declared.ReadsBlock`
and `DeclaredElimination`—to the tail-stage theorems in `RecsAndTablesRun.lean`:
1. `targetRecPins_ok` and `blockLargeElimAllowed_of_eq`,
2. `genRecCheck_oracle_ok` and `checkBlockRec_oracle_ok`,
3. `tgtStoredRules_fire_ne_inert`,
4. `checkStoredRecs_ok`,
5. `checkBlockTables_ok`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy addrListEnum)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 120000

/-! ## Section 1: Extracting observed circuit calls -/

/-- Full per-recursor header checks observed in `KernelModeled::check_generated_header`. -/
def GeneratedHeaderFacts (rc block recBlock originals family addr count np bnl off k ci : SV)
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
    (∃ pre r m, Observed "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] pre r m) ∧
    (∃ pre m, Observed "KernelModeled::expr_mentions_addrs" [ty, family] pre (.field 0) m) ∧
    (∃ pre nilCtx r m,
      loadValue pre nilCtx = .ok (.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []) ∧
      Observed "KernelInfer::k_ensure_sort" [rc, ty, nilCtx] pre r m) ∧
    (∃ pre r m, Observed "KernelCheck::assert_safety" [.field 0, ty] pre r m) ∧
    (∃ pre r m, Observed "KernelCheck::assert_safety_rules" [.field 0, rules] pre r m) ∧
    (∃ pre r, Observed "KernelCheck::check_rec_header_lets" [ty, np, count, nmin, ni] pre r h')

theorem extract_check_generated_header
    {rc block recBlock originals family addr count np bnl off k ci result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn Obs.W "KernelModeled::check_generated_header"
      [rc, block, recBlock, originals, family, addr, count, np, bnl, off, k, ci] h result h' cs) :
    GeneratedHeaderFacts rc block recBlock originals family addr count np bnl off k ci h h' := by
  match Obs.«KernelModeled::check_generated_header».obs seen with
  | .run (m_gqqqkxiy := preNil) (m_rujcayqw := postNil)
      (hv_zoyjsilb := shape) (ev_fwmeaddx := ownerEq) (heq_hbmgenvh := ownerOk)
      (heq_gmgreums := slotEq) (ev_szazyqwh := fromAddr) (ev_tafvrboq := targetEq)
      (heq_nesbcyjn := targetOk) (heq_fswrkfmv := safeEq) (heq_zrbpzpgf := noKEq)
      (op_agbueijd := addLvls) (heq_mhdiobfy := nlEq) (heq_zznrrnfa := rpEq)
      (heq_japapzov := nmotEq) (ev_iiwjbhsh := motiveCheck) (ev_fsttmrab := carriersCheck)
      (ev_wpzdvuuy := scopeCheck) (ev_nczzuuzf := mentionsCheck) (heq_pbkckosz := mentionsZero)
      (hm_jgvxkrwk := nilAlloc) (ev_owbkwxny := sortCheck) (ev_kwatxvze := safetyTy)
      (ev_qnppqlsj := safetyRules) (ev_udujwvdb := headerLets) (he_aosuzxec := finalHeap) .. =>
    rw [← slotEq, safeEq, noKEq, rpEq, nmotEq] at shape
    rw [ownerOk] at ownerEq
    rw [targetOk] at targetEq
    rw [mentionsZero] at mentionsCheck
    rw [← nlEq] at addLvls
    rw [nmotEq, ← finalHeap] at headerLets
    have hnil : loadValue postNil
        (Value.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») preNil.length) =
        .ok (.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []) := by
      rw [nilAlloc]
      simp [loadValue]
    exact ⟨_, _, _, _, _, _, _, _, _, _, shape, addLvls, ⟨_, ownerEq⟩, ⟨_, fromAddr⟩, ⟨_, targetEq⟩,
      ⟨_, _, _, _, _, _, motiveCheck⟩, ⟨_, _, _, _, carriersCheck⟩, ⟨_, _, _, _, scopeCheck⟩,
      ⟨_, _, _, mentionsCheck⟩, ⟨_, _, _, _, hnil, _, sortCheck⟩, ⟨_, _, _, _, safetyTy⟩,
      ⟨_, _, _, _, safetyRules⟩, ⟨_, _, _, headerLets⟩⟩

/-- Major-premise pin, level, and parameter checks observed in `KernelModeled::check_generated_major`. -/
def GeneratedMajorFacts (ty np nmot nmin ni expected aux args levels : SV)
    (h h' : Heap F) : Prop :=
  ∃ s1 rP mm target actualLevels pins lowered h₁ h₂ h₃ h₄,
    evalBinOp .add np nmot = .ok s1 ∧
    evalBinOp .add s1 nmin = .ok rP ∧
    Observed "KernelModeled::rec_major_pins" [ty, rP, ni] h (.tuple [target, actualLevels, pins]) h₁ ∧
    Observed "Bytes::address_eq" [target, expected] h₁ (.field 1) h₂ ∧
    Observed "KernelCheck::level_list_struct_eq" [actualLevels, levels] h₂ (.field 1) h₃ ∧
    evalBinOp .add nmot nmin = .ok mm ∧
    Observed "KernelModeled::lower_pins" [pins, mm] h₃ lowered h₄ ∧
    ((aux = .field 0 ∧
        ∃ r, Observed "KernelCheck::assert_first_args_are_param_bvars"
          [lowered, np, .field 0, .field 0] h₄ r h') ∨
      (aux ≠ .field 0 ∧
        Observed "KernelCheck::spec_params_zeta_eq" [args, lowered] h₄ (.field 1) h'))

theorem extract_check_generated_major
    {ty np nmot nmin ni expected aux args levels result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn Obs.W "KernelModeled::check_generated_major"
      [ty, np, nmot, nmin, ni, expected, aux, args, levels] h result h' cs) :
    GeneratedMajorFacts ty np nmot nmin ni expected aux args levels h h' := by
  match Obs.«KernelModeled::check_generated_major».obs seen with
  | .run (op_crowbjhf := add1) (op_nysfanhj := add2) (ev_qayclaln := pinsEv)
      (ev_lsutwlwt := targetEq) (heq_fqzdfvrt := targetOk)
      (ev_bbmushaf := lvlsEq) (heq_dtpjcgsn := lvlsOk)
      (op_awhicloe := addMM) (ev_fmalgkyh := lowerEv)
      (sg_qdvzcjsr := branch) (he_aosuzxec := finalHeap) .. =>
    rw [targetOk] at targetEq
    rw [lvlsOk] at lvlsEq
    rw [finalHeap]
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, add1, add2, ⟨_, pinsEv⟩, ⟨_, targetEq⟩,
      ⟨_, lvlsEq⟩, addMM, ⟨_, lowerEv⟩, ?_⟩
    match branch with
    | .n0 _ auxZero paramCheck _ =>
      exact Or.inl ⟨auxZero, _, _, paramCheck⟩
    | .other _ _ _ auxNz zetaCheck zetaOk _ heapEq _ =>
      rw [zetaOk] at zetaCheck
      rw [heapEq]
      exact Or.inr ⟨auxNz, _, zetaCheck⟩

/-- Canonical minor-building, rule-population, and rule-comparison checks observed in
`KernelCheck::canonical_rules_at_pos`. -/
def CanonicalRulesFacts (rc flat nc block idx np nm nn lvls family own rules ty elim : SV)
    (h h' : Heap F) : Prop :=
  ∃ h₁ h₂ h₃ minors bodies,
    Heap.Extends h h₁ ∧
    (∃ motLen m,
      Observed "KernelCheck::build_all_minors" [rc, flat, own, np, motLen, np, elim] h₁ minors m ∧
      Heap.Extends m h₂) ∧
    (∃ moff occUs isAux specParams,
      Observed "KernelCheck::populate_rules"
        [rc, nc, moff, block, idx, np, nm, nn, occUs, lvls, flat, family, own, isAux, specParams,
          .field 0, elim]
        h₂ bodies h₃) ∧
    (∃ moff r,
      Observed "KernelCheck::compare_rules"
        [rules, bodies, np, nm, nn, block, idx, nc, .field 0, elim, ty, moff] h₃ r h') ∧
    Heap.Extends h₃ h'

theorem extract_canonical_rules_at_pos
    {rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off form out : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn Obs.W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, slot, nc, block, idx, np, nm, nn, lvls, family, own, rules, ty, pty, pnl, pni,
        elim, off, form] h out h' cs) :
    CanonicalRulesFacts rc flat nc block idx np nm nn lvls family own rules ty elim h h' := by
  match Obs.«KernelCheck::canonical_rules_at_pos».obs seen with
  | .run (m60 := typed) (m_uszksxrg := formed) (ev15 := select) (ev72 := build)
      (sg_xtajopni := branch) (ev236 := length) (ev271 := minors) (ev258 := count)
      (ev397 := offset) (ev434 := populate) (ev_fswvniux := compare) (he_uupfqxod := stop) .. =>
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
    exact ⟨_, _, _, _, _, h₁Ext, ⟨_, _, ⟨_, minors⟩, h₂Ext⟩,
      ⟨_, _, _, _, _, populate⟩, ⟨_, _, _, compare⟩, compare.heap_extends⟩

/-- Per-recursor slot extraction from `KernelModeled::check_generated_recs`. -/
def GeneratedRecSlotFacts (rc block recBlock originals flat own family count np bnl off : SV)
    (slotIdx : Nat) (a : ByteAddr) (hEnd : Heap F) : Prop :=
  ∃ ptr x h m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ ci nl ty ni nmin rules owner expected aux args levels
      target pnl pty pp pni nc safe pblk pidx lvls elim,
    AddressRef h a ptr ∧
    Observed "Ingress::get_ci" [ptr] h x m₁ ∧
    loadValue m₁ x = .ok ci ∧
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl, ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (slotIdx : F)] ∧
    GeneratedHeaderFacts rc block recBlock originals family ptr count np bnl off
      (.field (slotIdx : F)) ci m₁ m₂ ∧
    Observed
      Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [flat, .field (slotIdx : F)] m₂ (.tuple [expected, aux, args, levels]) m₃ ∧
    GeneratedMajorFacts ty np count nmin ni expected aux args levels m₃ m₄ ∧
    Observed "Ingress::get_ci" [expected] m₄ target m₅ ∧
    loadValue m₅ target = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [pnl, pty, pp, pni, nc, safe, pblk, pidx]) ∧
    Heap.Extends m₅ m₆ ∧
    Observed "KernelCheck::build_rec_lvls_list" [nl, .field 0] m₆ lvls m₇ ∧
    CanonicalRulesFacts rc flat nc pblk pidx np count nmin lvls family own rules ty elim m₇ m₈ ∧
    Heap.Extends m₈ hEnd

theorem extract_check_generated_recs
    {rc block recBlock originals flat own family count np bnl off : SV} :
    ∀ (xs : List ByteAddr) (k : Nat) {todo form result : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum AddressRef h xs todo →
      ObsFn Obs.W "KernelModeled::check_generated_recs"
        [rc, block, recBlock, originals, flat, own, family, todo, count, np, bnl, off,
          .field (k : F), form] h result h' cs →
      ∀ i a, xs[i]? = some a →
        GeneratedRecSlotFacts rc block recBlock originals flat own family count np bnl off
          (k + i) a h'
  | [], _, _, _, _, _, _, _, _, _ => fun _ _ hi => by cases hi
  | a :: rest, k, todo, form, result, h, h', cs, represented, seen => by
    match Obs.«KernelModeled::check_generated_recs».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap)
        (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
        (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
        (ev_fcjknpdw := parent) (ld_chfoqvnw := parentShape) (sg_oilrznoi := branch)
        (ev_ioyfqqok := build) (ev_gkizwbda := canonical) (op_oytmuboa := increment)
        (ev_edzjiadz := later) .. =>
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
        have hhdr := extract_check_generated_header check
        have hmaj := extract_check_generated_major major
        have hcan := extract_canonical_rules_at_pos canonical
        obtain ⟨nl', ty', ni', nmin', rules', owner', _, _, _, _, hshape', _⟩ := hhdr
        have hfields := (Value.construct.inj hshape').2.2
        simp only [List.cons.injEq] at hfields
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hslot, _⟩ := hfields
        subst hslot
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, addr, ⟨_, load⟩, held, rfl, extract_check_generated_header check, ⟨_, selected⟩,
          hmaj, ⟨_, parent⟩, parentShape, extra, ⟨_, build⟩, hcan, later.heap_extends⟩
      | succ i =>
        have ext := load.heap_extends.trans <| check.heap_extends.trans <|
          selected.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans <|
          extra.trans <| build.heap_extends.trans canonical.heap_extends
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact extract_check_generated_recs rest (k + 1)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext tail)
          later i b (by simpa using atI)

/-- Per-field projection check observed in `KernelModeled::check_projection_fields`. -/
def ProjectionFieldCheck (rc block idx addr after ctx : SV) (j : Nat) (h h' : Heap F) : Prop :=
  ∃ h₁ h₂ h₃ h₄ selfVar domain gOut sOut,
    Heap.Extends h h₁ ∧
    loadValue h₁ selfVar = .ok (.construct "KernelTypes::KExprNode" "BVar" [.field 0]) ∧
    Observed "KernelInfer::peel_field_loop" [after, .field (j : F), .field 0, addr, selfVar] h₁ domain h₂ ∧
    Observed "KernelInfer::proj_guard" [rc, block, idx, .field (j : F)] h₂ gOut h₃ ∧
    Observed "KernelInfer::k_ensure_sort" [rc, domain, ctx] h₃ sOut h₄ ∧
    Heap.Extends h₄ h'

theorem extract_check_projection_fields {rc block idx addr after ctx : SV} {fields : Nat}
    (small : fields < 72057594037927936) :
    ∀ (rem i : Nat), i + rem = fields →
      ∀ {r : SV} {h h' : Heap F} {cs : List (Call F)},
        ObsFn Obs.W "KernelModeled::check_projection_fields"
          [rc, block, idx, addr, after, ctx, .field (fields : F), .field (i : F)] h r h' cs →
        ∀ j, i ≤ j → j < fields → ProjectionFieldCheck rc block idx addr after ctx j h h'
  | 0, i, hsum, _, _, _, _, _, j, hle, hlt => by omega
  | rem + 1, i, hsum, r, h, h', cs, seen, j, hle, hlt => by
    match Obs.«KernelModeled::check_projection_fields».obs seen with
    | .n0 op _ _ _ =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other _ h1 _ _ _ _ _ _ _ _ _ _ _ _ _ alloc peel guard sortEv inc tail _ =>
      obtain rfl := binop_add_one_nat inc
      have hExt1 : Heap.Extends h h1 := by rw [alloc]; exact Heap.Extends.snoc _ _
      by_cases hEq : j = i
      · subst j
        have hself : loadValue h1 (Value.ptr (.enum "KernelTypes::KExprNode") h.length) =
            .ok (.construct "KernelTypes::KExprNode" "BVar" [.field 0]) := by
          rw [alloc]
          simp [loadValue]
        exact ⟨_, _, _, _, _, _, _, _, hExt1, hself, ⟨_, peel⟩, ⟨_, guard⟩, ⟨_, sortEv⟩,
          tail.heap_extends⟩
      · have hj : i + 1 ≤ j := by omega
        have hStep := hExt1.trans <| peel.heap_extends.trans <|
          guard.heap_extends.trans sortEv.heap_extends
        obtain ⟨h₁, h₂, h₃, h₄, sv, dom, go, so, he1, hsv, hp, hg, hs, he2⟩ :=
          extract_check_projection_fields small rem (i + 1) (by omega) tail j hj hlt
        exact ⟨h₁, h₂, h₃, h₄, sv, dom, go, so, hStep.trans he1, hsv, hp, hg, hs, he2⟩

/-! ## Section 2: `targetRecPins_ok` and `blockLargeElimAllowed_of_eq` from `ReadsBlock` & `DeclaredElimination` -/

theorem blockRecLpsOk_of_params {p : BlockShape .anon} {nl delta : Nat}
    (hlps : p.lps = List.range nl)
    (hlarge : p.large = (delta == 1))
    (helim : delta = 1 → p.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rc ∈ p.recs, rc.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl)) :
    blockRecLpsOk p = true := by
  unfold blockRecLpsOk
  rw [List.all_eq_true]
  intro rc hrc
  have hrcP := hrecParams rc hrc
  have hbin : delta = 0 ∨ delta = 1 := by omega
  rcases hbin with rfl | rfl
  · simp [hlarge, hlps, hrcP, Ix.Kernel.Reader.recLps]
  · simp [hlarge, hlps, helim rfl, hrcP, Ix.Kernel.Reader.recLps]

theorem readsBlock_recParams {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t env a b ptr data es) :
    ∃ (first : Ixon.Inductive) (delta : Nat),
      delta ≤ 1 ∧
      (∀ m0, data[0]? = some m0 → m0.raw.lvls = first.lvls.toNat) ∧
      ∀ e ∈ es, e.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range first.lvls.toNat) := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, entries, last, rows,
    _, _, hfirst, horder, _, _, _, honly, hdelta, _, _, _, _, _, hdecl, hslots, _⟩ := hread
  refine ⟨first, delta, hdelta, ?_, ?_⟩
  · intro m0 hm0
    have hfirstInd : inds[0]? = some first := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map] at hfirst
      obtain ⟨i, hi, heq⟩ := Option.map_eq_some_iff.mp hfirst
      rw [Ixon.MutConst.indc.inj heq] at hi
      exact hi
    obtain ⟨_, _, hm0', _, _⟩ := hdecl.atMember hfirstInd
    have heq := Option.some.inj (hm0.symm.trans hm0')
    subst heq
    rfl
  · intro e he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hlen : es.length = rs.toList.length := by
      have h1 := congrArg List.length hslots.1
      rw [List.length_map] at h1
      have h2 : (recordRows rs.toList).length = rs.toList.length := by
        have hrecLen : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
            (recordRows xs).length = xs.length := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hxs
            obtain ⟨r, rfl⟩ := hxs x List.mem_cons_self
            exact congrArg Nat.succ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
        exact hrecLen rs.toList honly
      exact h1.trans h2
    have hlt : j < rs.toList.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    have hmemRs : rs.toList[j] ∈ rs.toList := List.getElem_mem hlt
    obtain ⟨r, hr⟩ := honly rs.toList[j] hmemRs
    have hatJ : rs.toList[j]? = some (.recr r) := by
      rw [List.getElem?_eq_getElem hlt, hr]
    obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hatJ
    have heq : e = e' := Option.some.inj (hj.symm.trans he')
    subst heq
    exact hrecIn.2.2.1

theorem allCtors_names_of_members_shape (data : List Member) :
    ((data.map Member.shape).flatMap (·.ctors)).map (·.1.name) =
      (Declared.ctors data).map (·.1.name) := by
  induction data with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, Declared.ctors,
      Member.shape, FieldRow.split, List.map_map, Function.comp_def] at ih ⊢
    rw [ih]

theorem targetRecPins_of_ordinary {p : BlockShape .anon}
    {data : List Member} {es : List Eliminator} {nl delta : Nat}
    (hdata0 : ∃ m0, data[0]? = some m0)
    (hmembers : p.members = data.map Member.shape)
    (hrecsLen : p.recs.length = es.length)
    (hlps : p.lps = List.range nl)
    (hlarge : p.large = (delta == 1))
    (helim : delta = 1 → p.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rc ∈ p.recs, rc.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hunres : ∀ rc ∈ p.recs, reservedRecName rc.cvR.name = false)
    (hown : (p.recs.filter (fun rc => decide (rc.tgt < p.k))).map (·.tgt) = List.range p.k)
    (hnd : (p.recs.map (·.cvR.name)).Nodup) :
    targetRecPins (m := CheckM .anon) p (Declared.block data es) = .ok () := by
  obtain ⟨m0, hm0⟩ := hdata0
  have hk : 0 < p.k := by
    unfold BlockShape.k
    rw [hmembers, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hm0).1 |> Nat.zero_lt_of_lt
  have hrecLps : blockRecLpsOk p = true :=
    blockRecLpsOk_of_params hlps hlarge helim hdelta hrecParams
  have hrecUnres : blockRecNamesUnreserved p = true := by
    unfold blockRecNamesUnreserved
    rw [List.all_eq_true]
    intro rc hrc
    simp [hunres rc hrc]
  refine targetRecPins_ok hk hrecLps hrecUnres hown hnd ?_
  refine ⟨data.map Member.cv, Declared.ctors data, es.map Eliminator.split,
    Declared.split data es, ?_, ?_, ?_⟩
  · simp [BlockShape.k, hmembers]
  · simp [hrecsLen]
  · unfold BlockShape.allCtors
    rw [hmembers]
    exact allCtors_names_of_members_shape data

theorem blockLargeElimAllowed_of_declaredElim {p : BlockShape .anon} {nested : Bool}
    {data : List Member} {es : List Eliminator}
    (helim : DeclaredElimination data es)
    (hlarge : ∀ m u delta, data[0]? = some m → EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero → p.large = (delta == 1) ∧ p.resSort.isNeverZero = u.isNeverZero) :
    (p.large && !blockLargeElimAllowed p nested) = false := by
  obtain ⟨m, u, delta, hm0, _, _, hends, hchoice, _⟩ := helim
  obtain ⟨hl, hr⟩ := hlarge m u delta hm0 hends hchoice
  exact blockLargeElimAllowed_of_eq (hl.trans (hchoice.trans hr.symm))

/-! ## Section 3: `tgtStoredRules_fire_ne_inert` and `checkBlockRec_oracle_ok` -/

theorem recRulePlain_of_major {recTy : Expr .anon} {mI rP cnP : Nat}
    {cjLps : List LevelParam} {bs : List (Expr .anon × BinderMeta)}
    {dom body : Expr .anon} {bm : BinderMeta} {D : Key .anon}
    (h1 : cnP ≤ rP) (h2 : rP ≤ mI)
    (hstrip : recTy.stripPis mI = some (bs, .forallE dom body bm))
    (hfn : dom.getAppFn = .const D (cjLps.map Level.param))
    (hargs : dom.getAppArgs.take cnP = (List.range cnP).map (fun k => Expr.bvar (mI - 1 - k))) :
    Expr.recRulePlain recTy mI rP cnP cjLps = true := by
  unfold Expr.recRulePlain
  simp [h1, h2, hstrip, hfn, hargs]

theorem tgtStoredRules_fire_ne_inert_of_ordinary
    {find? : Key .anon → Option (ConstantInfo .anon)} {resolves : Expr .anon → Bool}
    {p : BlockShape .anon} {i : Nat} {cv : ConstantVal .anon} {M : TargetMajor .anon}
    {rhss : List (Expr .anon)}
    (hmember : ∀ m, M.member = some m →
      M.nPc ≤ p.rulePrefixAt i ∧ p.rulePrefixAt i ≤ p.majorIdxAt i ∧
      ∃ bs dom body bm D,
        cv.type.stripPis (p.majorIdxAt i) = some (bs, .forallE dom body bm) ∧
        (∀ c ∈ M.ctors, dom.getAppFn = .const D (c.1.levelParams.map Level.param)) ∧
        dom.getAppArgs.take M.nPc =
          (List.range M.nPc).map (fun k => Expr.bvar (p.majorIdxAt i - 1 - k)))
    (haux : M.member = none →
      ∃ tyG lvls pins,
        auxMajorRead p i M.nPc cv.levelParams cv.type = auxMajorRead p i M.nPc cv.levelParams tyG ∧
        auxMajorRead p i M.nPc cv.levelParams tyG = some (lvls, pins) ∧
        ∀ q ∈ pins, resolves q = true) :
    ∀ rl ∈ tgtStoredRules find? resolves cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss,
      rl.fire ≠ .inert := by
  refine tgtStoredRules_fire_ne_inert ?_
  cases hm : M.member with
  | some m =>
    obtain ⟨h1, h2, bs, dom, body, bm, D, hstrip, hfn, hargs⟩ := hmember m hm
    intro c hc
    exact recRulePlain_of_major h1 h2 hstrip (hfn c hc) hargs
  | none =>
    obtain ⟨tyG, lvls, pins, heq, hgen, hres⟩ := haux hm
    rw [auxRuleFireR_of_auxMajorRead heq hgen hres]
    rfl

theorem checkBlockRec_of_ordinary {T : OracleTables}
    {env : Env .anon} {p : BlockParts .anon} {nested : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {data : List Member} {es : List Eliminator} {nl delta : Nat}
    {cvTas cvRis cvGs : List (ConstantVal .anon)}
    {ctors : List (List (ClassCtor .anon))} {formerTysC : List (Expr .anon)}
    {pre : List (Expr .anon × BinderMeta)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (helim : DeclaredElimination data es)
    (hmembers : p.toBlockShape.members = data.map Member.shape)
    (hrecsLen : p.toBlockShape.recs.length = es.length)
    (hlps : p.toBlockShape.lps = List.range nl)
    (hlarge : p.toBlockShape.large = (delta == 1))
    (helimParam : delta = 1 → p.toBlockShape.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rc ∈ p.toBlockShape.recs,
      rc.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hunres : ∀ rc ∈ p.toBlockShape.recs, reservedRecName rc.cvR.name = false)
    (hown : (p.toBlockShape.recs.filter (fun rc => decide (rc.tgt < p.toBlockShape.k))).map (·.tgt) =
      List.range p.toBlockShape.k)
    (hnd : (p.toBlockShape.recs.map (·.cvR.name)).Nodup)
    (hlargeRes : ∀ m u d, data[0]? = some m → EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero)
    (hstream : classStreamRecs (oracleOps T) (mkFEnv env) p.toBlockShape.recs = .ok cvRis)
    (hnfs : classesNfs (oracleOps T) env p.toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hctors : classesCtors (oracleOps T) env p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors)
    (hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum)
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env) cvTas) = .ok formerTysC)
    (hpre : (⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
      some pre)
    (hrecTys : classRecTysOk (oracleOps T) (mkFEnv env)
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      p.toBlockShape.k p.toBlockShape.recs cvRis rd.recCls = .ok cvGs)
    (hrules : classRecsRulesOk (oracleOps T) .plain (mkFEnv env)
      (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env))
      ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
      (classRecOf rd.recCls cvGs)
      (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
      cvGs rd.recCls = .ok out)
    (hfire : ∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some t →
      (∀ m, t.2.1.member = some m →
        t.2.1.nPc ≤ p.toBlockShape.rulePrefixAt j ∧
        p.toBlockShape.rulePrefixAt j ≤ p.toBlockShape.majorIdxAt j ∧
        ∃ bs dom body bm D,
          t.1.type.stripPis (p.toBlockShape.majorIdxAt j) = some (bs, .forallE dom body bm) ∧
          (∀ c ∈ t.2.1.ctors, dom.getAppFn = .const D (c.1.levelParams.map Level.param)) ∧
          dom.getAppArgs.take t.2.1.nPc =
            (List.range t.2.1.nPc).map (fun k => Expr.bvar (p.toBlockShape.majorIdxAt j - 1 - k))) ∧
      (t.2.1.member = none →
        ∃ tyG lvls pins,
          auxMajorRead p.toBlockShape j t.2.1.nPc t.1.levelParams t.1.type =
            auxMajorRead p.toBlockShape j t.2.1.nPc t.1.levelParams tyG ∧
          auxMajorRead p.toBlockShape j t.2.1.nPc t.1.levelParams tyG = some (lvls, pins) ∧
          ∀ q ∈ pins, q.constsResolve env = true)) :
    checkBlockRec (oracleOps T) env p nested params tbl rd Ms (Declared.block data es) cvTas = .ok out := by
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
  refine checkBlockRec_oracle_ok hgen fun j t ht => ?_
  obtain ⟨hmem, haux⟩ := hfire j t ht
  exact tgtStoredRules_fire_ne_inert_of_ordinary hmem haux

/-! ## Section 4: `checkStoredRecs_ok` from `Declared.ReadsBlock` & `DeclaredElimination` -/

theorem recRuleKOf_false_of_no_ruleK {find? : Key .anon → Option (ConstantInfo .anon)}
    (hnoK : ∀ T cv caps, find? T = some (.indInfo cv caps) → caps.ruleK = false)
    (ctor : Key .anon) :
    recRuleKOf find? ctor = false := by
  unfold recRuleKOf
  cases hfind : find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj nP cnF =>
      dsimp only
      cases hfn : (cvj.type.piResult).getAppFn with
      | const T ls =>
        dsimp only
        cases hT : find? T with
        | none => rfl
        | some ciT =>
          cases ciT with
          | indInfo cvT caps =>
            simp [hnoK T cvT caps hT]
          | _ => rfl
      | _ => rfl
    | _ => rfl

theorem kShapeOk_of_ordinary {find? : Key .anon → Option (ConstantInfo .anon)}
    {rP : Nat} {M : TargetMajor .anon}
    (hnoK : M.member.isSome = true →
      ∀ c ∈ M.ctors, ∀ T cv caps, find? T = some (.indInfo cv caps) → caps.ruleK = false) :
    kShapeOk find? rP M = true := by
  cases hm : M.member with
  | none => exact kShapeOk_of_aux hm
  | some _ =>
    refine kShapeOk_of_no_k fun c hc => ?_
    exact recRuleKOf_false_of_no_ruleK (hnoK (by simp [hm]) c hc) c.1.name

theorem checkStoredRecs_of_ordinary {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (h1 : es.length = out.length)
    (h2 : out.length = out'.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ c ∈ g.2.1.ctors, ∀ T cv caps, find? T = some (.indInfo cv caps) → caps.ruleK = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g → out'[j]? = some g' →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.2.length ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (c : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some c → r.ctor = c.1.name ∧ r.nfields = c.2) ∧
      ∃ sh ty rhss,
        g' = ({ g.1 with type := ty }, g.2.1, rhss) ∧
        storedRecShape p rd j g.2.1 = some sh ∧
        leanRecEq find? g.1.levelParams { sh with lets := blockHasLet p } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (ty, rhss) ∧
        (g.2.1.member.isNone = true →
          auxMajorRead p j g.2.1.nPc g.1.levelParams ty =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) ∧
        (blockHasLet p = true →
          g.2.1.member.isSome = true ∧
          checkStoredLets find? p rd g.2.1.ctors e.type (e.rules.map (·.rhs)) = true)) :
    checkStoredRecs (m := CheckM .anon) find? p rd (Declared.block data es) out = .ok out' := by
  refine checkStoredRecs_ok (Declared.split data es) (by simpa using h1) h2 ?_
  intro j s g g' hs hg hg'
  rw [List.getElem?_map] at hs
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hname, hlps, hlenG, hlenC, hzip, sh, ty, rhss, rfl, hsh, heq, haux, hlets⟩ :=
    hslots j e g g' he hg hg'
  have hk := kShapeOk_of_ordinary (find? := find?) (rP := p.rulePrefixAt j) (M := g.2.1)
    (hnoK j g hg)
  exact checkStoredRec_ok hname hlps hlenG hlenC hzip hk hsh heq haux hlets

/-! ## Section 5: `checkBlockTables_ok` from `Returns`, `NonAuxKey`, and `checkBlockTables_ok` -/

theorem find?_aux_none_of_nonAux {env : Env .anon}
    (hnonAux : ∀ ci ∈ env.consts, ∀ (k : Key .anon) (d : Derived), ci.name ≠ .aux k d)
    (k : Key .anon) (d : Derived) :
    env.find? (.aux k d) = none := by
  cases env with
  | mk consts =>
    induction consts with
    | nil => rfl
    | cons ci rest ih =>
      rw [Env.find?_cons]
      simp [hnonAux ci List.mem_cons_self k d]
      exact ih (fun c hc => hnonAux c (List.mem_cons_of_mem _ hc))

theorem find?_projFnName_none_of_nonAux {env : Env .anon}
    (hnonAux : ∀ ci ∈ env.consts, ∀ (k : Key .anon) (d : Derived), ci.name ≠ .aux k d)
    (T : Key .anon) (j : Nat) :
    env.find? (projFnName T j) = none :=
  find?_aux_none_of_nonAux hnonAux T (.projFn j)

theorem find?_projTableName_none_of_nonAux {env : Env .anon}
    (hnonAux : ∀ ci ∈ env.consts, ∀ (k : Key .anon) (d : Derived), ci.name ≠ .aux k d)
    (T : Key .anon) :
    env.find? (projTableName T) = none :=
  find?_aux_none_of_nonAux hnonAux T .projTable

theorem stripPis_isSome_of_returns {n nl : Nat} {ty : Expr .anon} {key : Key .anon}
    (hret : Declared.Returns n ty key nl) :
    (ty.stripPis n).isSome = true := by
  obtain ⟨bs, body, hst, _⟩ := hret
  rw [hst]
  rfl

theorem checkBlockTables_of_ordinary {p : BlockShape .anon} {env : Env .anon}
    {entries : List (MemberShape .anon × List (ConstantVal .anon × Nat) ×
      List (List Level) × Level)}
    (hnd : (entries.map (·.1.cvT.name)).Nodup)
    (hfreshAux : ∀ e ∈ entries,
      (∀ j, env.find? (projFnName e.1.cvT.name j) = none) ∧
      env.find? (projTableName e.1.cvT.name) = none)
    (hstruct : ∀ (ms : MemberShape .anon) (cA : ConstantVal .anon × Nat)
      (sorts : List Level) (s : Level),
      (ms, [cA], [sorts], s) ∈ entries → ms.nIdx = 0 →
      (cA.1.type.stripPis (p.nP + cA.2)).isSome = true ∧
      cA.1.type.hasFvar = false ∧
      cA.1.type.allLevelParamsDefined p.lps = true ∧
      cA.1.type.constsResolve env = true ∧
      cA.1.type.looseBVarsBounded 0 = true ∧
      (env.find? ms.cvT.name).isSome = true) :
    ∃ env₂, checkBlockTables (m := CheckM .anon) p entries env = .ok env₂ := by
  refine checkBlockTables_ok entries env hnd fun ms cA sorts s hmem hz => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstruct ms cA sorts s hmem hz
  obtain ⟨hpf, hpt⟩ := hfreshAux _ hmem
  exact ⟨h1, h2, h3, h4, h5, h6, fun j _ => hpf j, hpt⟩

#guard_kernel_axioms IxVM_A.Ordinary.extract_check_generated_header [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_generated_major [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_canonical_rules_at_pos [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_generated_recs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_projection_fields [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockRecLpsOk_of_params [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_recParams [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.allCtors_names_of_members_shape [propext]
#guard_kernel_axioms IxVM_A.Ordinary.targetRecPins_of_ordinary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockLargeElimAllowed_of_declaredElim [propext]
#guard_kernel_axioms IxVM_A.Ordinary.recRulePlain_of_major [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tgtStoredRules_fire_ne_inert_of_ordinary [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockRec_of_ordinary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recRuleKOf_false_of_no_ruleK [propext]
#guard_kernel_axioms IxVM_A.Ordinary.kShapeOk_of_ordinary [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_of_ordinary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.find?_aux_none_of_nonAux [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.find?_projFnName_none_of_nonAux [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.find?_projTableName_none_of_nonAux [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_isSome_of_returns [propext]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockTables_of_ordinary [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
